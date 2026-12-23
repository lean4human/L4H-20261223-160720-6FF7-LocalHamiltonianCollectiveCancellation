import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Hermitian

open scoped BigOperators Matrix

abbrev ASQubitBasis (N : ℕ) := Fin N → Bool
abbrev ASOperator (N : ℕ) := Matrix (ASQubitBasis N) (ASQubitBasis N) ℂ

def asPeriodicNext {N : ℕ} (j : Fin N) : Fin N :=
  ⟨(j.val + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

/-- A nonzero two-site block with both partial traces zero, embedded
on its oriented nearest-neighbor bond by the spectator identity. -/
def ASGenuineBond {N : ℕ} (H : ASOperator N) : Prop :=
  ∃ (j : Fin N) (K : Matrix (Bool × Bool) (Bool × Bool) ℂ),
    j ≠ asPeriodicNext j ∧ K ≠ 0 ∧
    (∀ r c : Bool, (∑ b : Bool, K (b, r) (b, c)) = 0) ∧
    (∀ r c : Bool, (∑ b : Bool, K (r, b) (c, b)) = 0) ∧
    (∀ row col : ASQubitBasis N,
      H row col =
        K (row j, row (asPeriodicNext j)) (col j, col (asPeriodicNext j)) *
          ∏ k ∈ (Finset.univ.erase j).erase (asPeriodicNext j),
            if col k = row k then (1 : ℂ) else 0)

/-- No factorization across any nontrivial bipartition of the sites. -/
def ASNoProductCuts {N : ℕ} (ψ : ASQubitBasis N → ℂ) : Prop :=
  ∀ left : Finset (Fin N), left.Nonempty → left ≠ Finset.univ →
    ¬ (∃ (f : (↥left → Bool) → ℂ)
         (g : (↥((Finset.univ : Finset (Fin N)) \ left) → Bool) → ℂ),
      ∀ bits : ASQubitBasis N,
        ψ bits = f (fun j => bits j.val) * g (fun j => bits j.val))

/-- A strengthened collective-cancellation existential for the local
decomposition question in Antipin and Sengupta, arXiv:2610.20846v1, p. 14. -/
def wishpool_target_prop : Prop :=
  ∃ (N m : ℕ) (H : Fin m → ASOperator N) (ψ : ASQubitBasis N → ℂ),
    3 ≤ N ∧ 3 ≤ m ∧
    (∀ i, (H i).IsHermitian ∧ ASGenuineBond (H i)) ∧
    (∑ b, Complex.normSq (ψ b)) = 1 ∧
    (∑ i : Fin m, H i) ≠ 0 ∧
    (∑ i : Fin m, H i *ᵥ ψ) = 0 ∧
    (∀ i, H i *ᵥ ψ ≠ 0) ∧
    (∀ terms : Finset (Fin m), terms.Nonempty → terms ≠ Finset.univ →
      (∑ i ∈ terms, H i *ᵥ ψ) ≠ 0) ∧
    ASNoProductCuts ψ
