/-
The grading of the quotient of a graded algebra by a homogeneous ideal.
-/
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotients of graded algebras

The images of the pieces of a commutative graded algebra grade its quotient by a homogeneous ideal.

## Main definitions

* `ComplementaryLemmas.ProjectiveScheme.quotientGrading`.
-/

open DirectSum

noncomputable section

namespace ComplementaryLemmas.ProjectiveScheme

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [GradedAlgebra 𝒜] (I : HomogeneousIdeal 𝒜)

/-- The image in the quotient of the piece of degree `n`. -/
def quotientGrading (n : ℕ) : Submodule R (A ⧸ I.toIdeal) :=
  (𝒜 n).map (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap

/-- The class of a homogeneous element is homogeneous of the same degree. -/
theorem mk_mem_quotientGrading {n : ℕ} {a : A} (ha : a ∈ 𝒜 n) :
    Ideal.Quotient.mk I.toIdeal a ∈ quotientGrading I n :=
  ⟨a, ha, rfl⟩

instance : SetLike.GradedMonoid (quotientGrading I) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one (Ideal.Quotient.mkₐ R I.toIdeal)⟩
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.mul_mem_graded ha hb, map_mul (Ideal.Quotient.mkₐ R I.toIdeal) a b⟩

/-- The quotient is the internal sum of the images of the pieces. -/
theorem isInternal_quotientGrading : DirectSum.IsInternal (quotientGrading I) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · choose a ha hx' using fun n => (x n).2
    have h0 : ∑ n ∈ x.support, a n ∈ I.toIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hx, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
      exact Finset.sum_congr rfl fun n _ => hx' n
    refine DFinsupp.ext fun n => Subtype.ext ?_
    by_contra hn
    have hn' : n ∈ x.support := DFinsupp.mem_support_iff.2 fun h => hn (by rw [h]; rfl)
    have h1 := I.isHomogeneous n h0
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_eq_single n (fun m _ hm => DirectSum.decompose_of_mem_ne 𝒜 (ha m) hm)
        (fun h => absurd hn' h), DirectSum.decompose_of_mem_same 𝒜 (ha n)] at h1
    exact hn ((hx' n).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h1))
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨∑ n ∈ (decompose 𝒜 a).support, DirectSum.of (fun n => quotientGrading I n) n
      ⟨_, mk_mem_quotientGrading I (decompose 𝒜 a n).2⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [← map_sum, DirectSum.sum_support_decompose]

instance : GradedAlgebra (quotientGrading I) :=
  { (inferInstance : SetLike.GradedMonoid (quotientGrading I)),
    (isInternal_quotientGrading I).chooseDecomposition with }

end ComplementaryLemmas.ProjectiveScheme
