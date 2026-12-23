import Mathlib
import Target

private def weight (i : Fin 3) : ℤ := if i = 2 then -2 else 1

private def bondValue (i : Fin 3) (b c : Bool) : ℂ :=
  if b = c then (weight i : ℂ) else -(weight i : ℂ)

-- The three terms are the sign operators on the oriented neighboring bonds.
private def hamiltonianTerm (i : Fin 3) : ASOperator 3 :=
  Matrix.diagonal fun bits => bondValue i (bits i) (bits (asPeriodicNext i))

private def allFalse : ASQubitBasis 3 := fun _ => false

private def allTrue : ASQubitBasis 3 := fun _ => true

private theorem basis_ne : allFalse ≠ allTrue := by
  intro h
  have he := congrFun h (0 : Fin 3)
  simp [allFalse, allTrue] at he

private noncomputable def amplitude : ℂ := (Real.sqrt (1 / 2) : ℝ)

private noncomputable def ghz (bits : ASQubitBasis 3) : ℂ :=
  if bits = allFalse then amplitude else if bits = allTrue then amplitude else 0

private theorem amplitude_ne : amplitude ≠ 0 := by
  unfold amplitude
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 2)).ne'

private theorem ghz_false : ghz allFalse = amplitude := by simp [ghz]

private theorem ghz_true : ghz allTrue = amplitude := by simp [ghz, basis_ne.symm]

private theorem ghz_norm : ∑ bits, Complex.normSq (ghz bits) = 1 := by
  have ha : Complex.normSq amplitude = 1 / 2 := by
    simp only [amplitude, Complex.normSq_ofReal]
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  have he (b : ASQubitBasis 3) : Complex.normSq (ghz b) =
      (if b = allFalse then 1 / 2 else 0) + (if b = allTrue then 1 / 2 else 0) := by
    by_cases h₀ : b = allFalse
    · subst b
      simp [ghz, basis_ne, ha]
    · by_cases h₁ : b = allTrue <;> simp [ghz, h₀, h₁, ha, basis_ne.symm]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  norm_num

private theorem term_hermitian (i : Fin 3) : (hamiltonianTerm i).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro bits
  change star (bondValue i (bits i) (bits (asPeriodicNext i))) =
    bondValue i (bits i) (bits (asPeriodicNext i))
  unfold bondValue
  split <;> simp

private theorem term_genuine (i : Fin 3) : ASGenuineBond (hamiltonianTerm i) := by
  let K : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    Matrix.diagonal fun pair => bondValue i pair.1 pair.2
  have hw : (weight i : ℂ) ≠ 0 := by fin_cases i <;> norm_num [weight]
  refine ⟨i, K, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> decide
  · intro hz
    have he := congrFun (congrFun hz (false, false)) (false, false)
    exact hw (by simpa [K, bondValue] using he)
  · intro r c
    fin_cases r <;> fin_cases c <;> simp [K, bondValue]
  · intro r c
    fin_cases r <;> fin_cases c <;> simp [K, bondValue]
  · intro row col
    by_cases he : row = col
    · subst col
      simp [hamiltonianTerm, K]
    · have hz : hamiltonianTerm i row col = 0 := by simp [hamiltonianTerm, he]
      rw [hz]
      by_cases hp : (row i, row (asPeriodicNext i)) = (col i, col (asPeriodicNext i))
      · obtain ⟨j, hj⟩ : ∃ j, col j ≠ row j := by
          by_contra! ha
          exact he ((funext ha).symm)
        have hmem : j ∈ (Finset.univ.erase i).erase (asPeriodicNext i) := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro rfl
            exact hj (congrArg Prod.snd hp).symm
          · rintro rfl
            exact hj (congrArg Prod.fst hp).symm
        have hprod : (∏ k ∈ (Finset.univ.erase i).erase (asPeriodicNext i),
            if col k = row k then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero hmem (by simp [hj])
        rw [hprod, mul_zero]
      · simp [K, hp]

private theorem term_action (i : Fin 3) (bits : ASQubitBasis 3) :
    ((hamiltonianTerm i).mulVec ghz) bits = (weight i : ℂ) * ghz bits := by
  rw [hamiltonianTerm, Matrix.mulVec_diagonal]
  by_cases hf : bits = allFalse
  · subst bits
    simp [allFalse, bondValue]
  · by_cases ht : bits = allTrue
    · subst bits
      simp [allTrue, bondValue]
    · simp [ghz, hf, ht]

private theorem weight_total : ∑ i : Fin 3, weight i = 0 := by decide

private theorem weight_partial (terms : Finset (Fin 3)) (hne : terms.Nonempty)
    (hproper : terms ≠ Finset.univ) : ∑ i ∈ terms, weight i ≠ 0 := by
  revert terms
  decide

private theorem sum_action (terms : Finset (Fin 3)) (bits : ASQubitBasis 3) :
    (∑ i ∈ terms, (hamiltonianTerm i).mulVec ghz) bits =
    ((∑ i ∈ terms, weight i : ℤ) : ℂ) * ghz bits := by
  simp [Finset.sum_apply, term_action, Int.cast_sum, Finset.sum_mul]

private theorem total_nonzero : ∑ i : Fin 3, hamiltonianTerm i ≠ 0 := by
  let b : ASQubitBasis 3 := fun i => decide (i = 2)
  intro hz
  have he := congrFun (congrFun hz b) b
  change (∑ i : Fin 3, hamiltonianTerm i) b b = 0 at he
  rw [Matrix.sum_apply, Fin.sum_univ_three] at he
  norm_num [hamiltonianTerm, b, weight, bondValue, asPeriodicNext] at he

private theorem ghz_no_product : ASNoProductCuts ghz := by
  intro left hne hproper
  rintro ⟨f, g, h⟩
  obtain ⟨i, hi⟩ := hne
  obtain ⟨j, hj⟩ : ∃ j, j ∉ left := by
    by_contra! ha
    exact hproper (Finset.eq_univ_of_forall ha)
  -- Combining the two nonzero factor values would force a mixed configuration.
  let b : ASQubitBasis 3 := fun k => if k ∈ left then false else true
  have hf : b ≠ allFalse := by
    intro he
    have hb := congrFun he j
    simp [b, allFalse, hj] at hb
  have ht : b ≠ allTrue := by
    intro he
    have hb := congrFun he i
    simp [b, allTrue, hi] at hb
  have hb₀ : (fun k : ↥left => b k.val) = (fun k : ↥left => allFalse k.val) := by
    funext k
    simp [b, allFalse, k.property]
  have hb₁ : (fun k : ↥((Finset.univ : Finset (Fin 3)) \ left) => b k.val) =
      (fun k : ↥((Finset.univ : Finset (Fin 3)) \ left) => allTrue k.val) := by
    funext k
    simp [b, allTrue, (Finset.mem_sdiff.mp k.property).2]
  have hF : f (fun k => allFalse k.val) ≠ 0 := by
    intro hz
    exact amplitude_ne (by simpa [ghz_false, hz] using h allFalse)
  have hG : g (fun k => allTrue k.val) ≠ 0 := by
    intro hz
    exact amplitude_ne (by simpa [ghz_true, hz] using h allTrue)
  have hb := h b
  rw [hb₀, hb₁] at hb
  exact (mul_ne_zero hF hG) (by simpa [ghz, hf, ht] using hb.symm)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨3, 3, hamiltonianTerm, ghz, le_rfl, le_rfl,
    fun i => ⟨term_hermitian i, term_genuine i⟩, ghz_norm, total_nonzero,
    ?_, ?_, ?_, ghz_no_product⟩
  · funext bits
    rw [sum_action, weight_total, Int.cast_zero, zero_mul]
    rfl
  · intro i hz
    have he := congrFun hz allFalse
    change ((hamiltonianTerm i).mulVec ghz) allFalse = 0 at he
    rw [term_action, ghz_false] at he
    have hi : (weight i : ℂ) ≠ 0 := by fin_cases i <;> norm_num [weight]
    exact (mul_ne_zero hi amplitude_ne) he
  · intro terms hne hproper hz
    have he := congrFun hz allFalse
    change (∑ i ∈ terms, (hamiltonianTerm i).mulVec ghz) allFalse = 0 at he
    rw [sum_action, ghz_false] at he
    exact (mul_ne_zero (by exact_mod_cast weight_partial terms hne hproper) amplitude_ne) he
