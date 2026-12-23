/-
The labels of the orthogonal and symplectic groups and the forms that define these groups.
-/
import Canon.BMW.RootOfUnity
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The forms of the classical groups

The orthogonal group `O(m)` consists of the isometries of a nondegenerate symmetric bilinear form on
`ℂ ^ m`, the symplectic group `Sp(m)` of those of a nondegenerate alternating one.  The labels of
these groups are the pairs of a series and a dimension for which there is such a form.

## Main result

* `BWMAlgebra.ClassicalGroup.existsUnique_iff_exists_form`
-/

namespace BWMAlgebra.ClassicalGroup

open Matrix
open LinearMap (BilinForm)

/-- **The classical groups of types B, C and D.**  The symplectic series has exactly one label of
dimension `m` if `ℂ ^ m` has a nondegenerate alternating form, and none otherwise; likewise the
orthogonal series for symmetric forms. -/
theorem existsUnique_iff_exists_form (b : Bool) (m : ℕ) :
    (∃! t : ClassicalGroup, t.isSymplectic = b ∧ t.dim = m) ↔
      ∃ B : BilinForm ℂ (Fin m → ℂ), B.Nondegenerate ∧ if b then B.IsAlt else B.IsSymm := by
  have hu : (∃! t : ClassicalGroup, t.isSymplectic = b ∧ t.dim = m) ↔ (b = true → Even m) :=
    ⟨fun ⟨t, ⟨h1, h2⟩, _⟩ h => h2 ▸ t.even_dim (h1.trans h), fun h =>
      ⟨⟨b, m, h⟩, ⟨rfl, rfl⟩, fun ⟨_, _, _⟩ ⟨h1, h2⟩ => by simp_all⟩⟩
  rw [hu]
  cases b with
  | false =>
    refine ⟨fun _ => ⟨toBilin' 1, BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp), ?_⟩,
      fun _ h => by simp at h⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨fun x y => by simp [toBilin'_apply', dotProduct_comm]⟩
  | true =>
    simp only [forall_true_left, if_true]
    refine ⟨?_, fun ⟨B, hB, h⟩ => ?_⟩
    · rintro ⟨k, rfl⟩
      let M := reindex finSumFinEquiv finSumFinEquiv (J (Fin k) ℂ)
      have hM : Mᵀ = -M := by
        rw [transpose_reindex, J_transpose]
        rfl
      refine ⟨toBilin' M, BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ ?_,
        fun x => ?_⟩
      · simpa [M] using (isUnit_det_J (Fin k) ℂ).ne_zero
      · have h1 : x ⬝ᵥ M *ᵥ x = -(x ⬝ᵥ M *ᵥ x) := by
          conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hM, neg_mulVec, neg_dotProduct,
            dotProduct_comm]
        rw [toBilin'_apply']
        exact self_eq_neg.1 h1
    · have h1 : (BilinForm.toMatrix' B)ᵀ = -BilinForm.toMatrix' B := by
        ext i j
        simp [BilinForm.toMatrix'_apply, h.neg_eq]
      have h2 := congrArg det h1
      rw [det_transpose, det_neg, Fintype.card_fin] at h2
      by_contra hm
      rw [(Nat.not_even_iff_odd.1 hm).neg_one_pow, neg_one_mul] at h2
      exact nondegenerate_iff_det_ne_zero.1 (BilinForm.nondegenerate_toMatrix'_iff.2 hB)
        (self_eq_neg.1 h2)

end BWMAlgebra.ClassicalGroup
