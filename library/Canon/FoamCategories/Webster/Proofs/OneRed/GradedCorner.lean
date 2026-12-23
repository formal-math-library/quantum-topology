/-
The grading of the corner of a graded algebra at an idempotent of degree zero.
-/
import Canon.Other.Proofs.Lemmas.Algebra.CornerAlgebra
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Corners of graded algebras

For an idempotent `e` of degree `0` of a graded algebra `A` the corner `e A e` is a graded
algebra, its pieces being its intersections with those of `A`.

## Main definitions

* `FloerLinks.Webster.OneRed.cornerPiece`: the pieces of the corner.
-/

noncomputable section

open DirectSum

attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.OneRed

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
  [GradedAlgebra 𝒜] {e : A} (he : IsIdempotentElem e) (h0 : e ∈ 𝒜 0)

/-- The elements of degree `n` of the corner. -/

def cornerPiece (_h0 : e ∈ 𝒜 0) (n : ℤ) : Submodule k he.Corner :=
  (𝒜 n).comap (IsIdempotentElem.Corner.inclusion k he : he.Corner →ₗ[k] A)

omit [GradedAlgebra 𝒜] in
/-- An element of the corner is homogeneous when it is so in the algebra. -/
theorem mem_cornerPiece {n : ℤ} {r : he.Corner} :
    r ∈ cornerPiece 𝒜 he h0 n ↔ r.val ∈ 𝒜 n :=
  Iff.rfl

instance : SetLike.GradedMonoid (cornerPiece 𝒜 he h0) where
  one_mem := by rw [mem_cornerPiece, IsIdempotentElem.Corner.val_one]; exact h0
  mul_mem i j a b ha hb := by
    rw [mem_cornerPiece, IsIdempotentElem.Corner.val_mul]
    exact SetLike.mul_mem_graded ha hb

/-- The corner is the direct sum of its pieces. -/
theorem isInternal_cornerPiece : DirectSum.IsInternal (cornerPiece 𝒜 he h0) := by
  classical
  have hmul : ∀ (n : ℤ) (x : A), x ∈ 𝒜 n → e * x * e ∈ 𝒜 n := fun n x hx => by
    have := SetLike.mul_mem_graded (SetLike.mul_mem_graded h0 hx) h0
    rwa [zero_add, add_zero] at this
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨?_, eq_top_iff.2 fun r _ => ?_⟩
  · exact fun n => by
        refine Submodule.disjoint_def.2 fun r hr hr' => ?_
        apply IsIdempotentElem.Corner.val_injective (he := he)
        have h2 : r.val ∈ ⨆ (m) (_ : m ≠ n), 𝒜 m := by
          have := Submodule.mem_map_of_mem
            (f := (IsIdempotentElem.Corner.inclusion k he : he.Corner →ₗ[k] A)) hr'
          simp only [Submodule.map_iSup] at this
          exact (iSup₂_mono fun m _ => Submodule.map_comap_le _ _) this
        exact Submodule.disjoint_def.1
          ((Decomposition.isInternal 𝒜).submodule_iSupIndep n) _ hr h2
  · have hr : r = ∑ n ∈ (DirectSum.decompose 𝒜 r.val).support,
        IsIdempotentElem.Corner.mk' he (DirectSum.decompose 𝒜 r.val n : A) := by
      apply IsIdempotentElem.Corner.val_injective (he := he)
      rw [IsIdempotentElem.Corner.val_sum]
      simp only [IsIdempotentElem.Corner.val_mk', ← Finset.mul_sum, ← Finset.sum_mul,
        DirectSum.sum_support_decompose 𝒜 r.val, IsIdempotentElem.Corner.mul_val,
        IsIdempotentElem.Corner.val_mul_self]
    rw [hr]
    exact Submodule.sum_mem _ fun n _ => Submodule.mem_iSup_of_mem n
      (hmul n _ (DirectSum.decompose 𝒜 r.val n).2)

instance : GradedAlgebra (cornerPiece 𝒜 he h0) :=
  { (isInternal_cornerPiece 𝒜 he h0).chooseDecomposition,
    (inferInstance : SetLike.GradedMonoid (cornerPiece 𝒜 he h0)) with }

end FloerLinks.Webster.OneRed

end
