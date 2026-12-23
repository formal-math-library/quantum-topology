import Canon.Cluster.DonaldsonThomas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for cluster Donaldson–Thomas transformations

The tropical mutation is that of an extended exchange matrix; types `A₁` and `A₂` have cluster
Donaldson–Thomas transformations; the quiver of the once punctured torus has none.
-/

namespace Cluster.DonaldsonThomasSanity

/-- The tropical mutation is an involution for a matrix without loops. -/
theorem tropicalXMutation_twice {I : Type*} [DecidableEq I] (ε : Matrix I I ℤ) (k : I)
    (x : I → ℤ) :
    tropicalXMutation (matrixMutation id ε k) k (tropicalXMutation ε k x) = x := by
  funext i
  by_cases hi : i = k
  · simp [tropicalXMutation, hi]
  · have h : matrixMutation id ε k i k = -ε i k := by simp [matrixMutation]
    simp only [tropicalXMutation, hi, if_false, if_true, h, Int.sign_neg]
    rcases lt_trichotomy (ε i k) 0 with hs | hs | hs
    · rw [Int.sign_eq_neg_one_of_neg hs]
      ring_nf
    · simp [hs]
    · rw [Int.sign_eq_one_of_pos hs]
      ring_nf

/-- The mutation in the form with the maximum: `x i + ε i k * [sgn (ε i k) x k]₊`. -/
theorem tropicalXMutation_eq_max {I : Type*} [DecidableEq I] (ε : Matrix I I ℤ) (k i : I)
    (x : I → ℤ) (hi : i ≠ k) :
    tropicalXMutation ε k x i = x i + ε i k * max 0 (Int.sign (ε i k) * x k) := by
  simp only [tropicalXMutation, hi, if_false, neg_mul]
  rw [show ∀ a : ℤ, min 0 (-a) = -max 0 a from fun a => by omega]
  ring

/-- The mutation of a column of a `C`-matrix: `x i + [sgn (x k) ε i k]₊ * x k`. -/
theorem tropicalXMutation_eq_cMatrix {I : Type*} [DecidableEq I] (ε : Matrix I I ℤ) (k i : I)
    (x : I → ℤ) (hi : i ≠ k) :
    tropicalXMutation ε k x i = x i + max 0 (Int.sign (x k) * ε i k) * x k := by
  rw [tropicalXMutation_eq_max ε k i x hi]
  rcases lt_trichotomy (ε i k) 0 with he | he | he <;>
    rcases lt_trichotomy (x k) 0 with hx | hx | hx <;>
    simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, he, hx, le_of_lt,
      mul_comm]

/-- A tropical point is the column of one more vertex: it changes as the matrix does. -/
theorem tropicalXMutation_eq_column :
    ∀ a b c : Fin 5,
      let v : Fin 5 → ℤ := ![-2, -1, 0, 1, 2]
      let ε : Matrix (Fin 3) (Fin 3) ℤ := !![0, v a, v b; -v a, 0, v c; -v b, -v c, 0]
      ∀ k i : Fin 3, k ≠ 2 → i ≠ 2 →
        matrixMutation id ε k i 2 = tropicalXMutation ε k (fun l => ε l 2) i := by
  decide +kernel

/-- One mutation is a cluster Donaldson–Thomas transformation of `A₁`. -/
theorem hasClusterDT_A1 : HasClusterDTTransformation (0 : Matrix (Fin 1) (Fin 1) ℤ) :=
  ⟨[0], Equiv.refl _, fun i j => by fin_cases i; fin_cases j; decide +kernel,
    fun l i => by fin_cases i; fin_cases l; decide +kernel⟩

/-- For no vertex and one vertex, nothing is not a cluster Donaldson–Thomas transformation. -/
theorem not_isClusterDTSequence_nil :
    ¬ IsClusterDTSequence (0 : Matrix (Fin 1) (Fin 1) ℤ) [] (Equiv.refl _) := fun h => by
  simpa [tropicalXRun] using h.2 0 0

/-- The quiver of type `A₂`. -/
def a2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -1, 0]

/-- For `A₂` two mutations form a cluster Donaldson–Thomas transformation, and so do the three
of the other maximal green sequence with the exchange of the vertices. -/
theorem isClusterDTSequence_A2 :
    IsClusterDTSequence a2 [0, 1] (Equiv.refl _) ∧
      IsClusterDTSequence a2 [1, 0, 1] (Equiv.swap 0 1) ∧
      ¬ IsClusterDTSequence a2 [1, 0, 1] (Equiv.refl _) := by
  refine ⟨⟨fun i j => ?_, fun l i => ?_⟩, ⟨fun i j => ?_, fun l i => ?_⟩, fun h => ?_⟩
  · fin_cases i <;> fin_cases j <;> decide +kernel
  · fin_cases i <;> fin_cases l <;> decide +kernel
  · fin_cases i <;> fin_cases j <;> decide +kernel
  · fin_cases i <;> fin_cases l <;> decide +kernel
  · exact absurd (h.1 0 1) (by decide +kernel)

/-- The quiver of the once punctured torus. -/
def torus : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 2, -2; -2, 0, 2; 2, -2, 0]

/-- A mutation of the quiver of the once punctured torus gives it or its opposite, and keeps the
sum of the coordinates of a tropical point. -/
theorem torus_step (ε : Matrix (Fin 3) (Fin 3) ℤ) (hε : ε = torus ∨ ε = -torus) (k : Fin 3)
    (x : Fin 3 → ℤ) :
    (matrixMutation id ε k = torus ∨ matrixMutation id ε k = -torus) ∧
      ∑ i, tropicalXMutation ε k x i = ∑ i, x i := by
  refine ⟨?_, ?_⟩
  · rcases hε with rfl | rfl <;> fin_cases k <;> first | (left; decide +kernel) |
      (right; decide +kernel)
  · rcases hε with rfl | rfl <;> fin_cases k <;>
      simp [torus, tropicalXMutation, Fin.sum_univ_three] <;> norm_num [Int.sign] <;> omega

/-- The sum of the coordinates of a tropical point of the once punctured torus does not change. -/
theorem torus_run (ks : List (Fin 3)) :
    ∀ (ε : Matrix (Fin 3) (Fin 3) ℤ), (ε = torus ∨ ε = -torus) → ∀ x : Fin 3 → ℤ,
      ∑ i, tropicalXRun ε ks x i = ∑ i, x i := by
  induction ks with
  | nil => intros; rfl
  | cons k ks ih =>
    intro ε hε x
    rw [tropicalXRun, ih _ (torus_step ε hε k x).1, (torus_step ε hε k x).2]

/-- The once punctured torus has no cluster Donaldson–Thomas transformation. -/
theorem not_hasClusterDT_torus : ¬ HasClusterDTTransformation torus := by
  rintro ⟨ks, π, -, h⟩
  have h1 := torus_run ks torus (Or.inl rfl) (Pi.single 0 1)
  rw [← Equiv.sum_comp π] at h1
  simp [h] at h1

end Cluster.DonaldsonThomasSanity
