import Canon.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.FurtherTheory.DirectSumGrading

/-!
# The grading of the cohomology ring

The cohomology ring of a space is graded by degree: it is the direct sum of the classes of each
degree, the unit has degree zero, and a cup product has the sum of the degrees.

## Main definitions

* `AlgebraicTopology.singularCohomologyRing.grading R X d`: the classes of degree `d` in
  `H^*(X; R)`.
-/

universe u w

open DirectSum

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]

/-- The family of the images of the groups `H^n(X; R)` in the cohomology ring, together with the
proofs that it makes that ring a graded ring: the ring is its direct sum, the unit lies in the
degree zero part, and the product of parts of degrees `p` and `q` lies in that of degree `p + q`. -/
noncomputable def singularCohomologyRing.degreeParts :
    { 𝒜 : ℕ → Submodule R (singularCohomologyRing R X) //
      DirectSum.IsInternal 𝒜 ∧ SetLike.GradedMonoid 𝒜 } :=
  ⟨fun n => LinearMap.range (DirectSum.lof R ℕ (fun k => singularCohomologyB R X R k) n),
    FurtherTheory.isInternal_range_lof _, FurtherTheory.gradedMonoid_range_lof _⟩

/-- The **grading** of the cohomology ring `H^*(X; R)` by degree.  The part of degree `d` is the
image of `H^d(X; R)`, that is, the elements all of whose components in degrees other than `d`
vanish.  The ring is the internal direct sum of these parts, the unit has degree zero, and
products add degrees.

See more: standard textbooks
Convention: the cohomology ring is the notion `singularCohomologyRing`, whose carrier is the direct sum over `ℕ` of the groups `H^n(X; R)`. -/
noncomputable def singularCohomologyRing.grading (d : ℕ) :
    Submodule R (singularCohomologyRing R X) :=
  (singularCohomologyRing.degreeParts R X).1 d

end AlgebraicTopology
