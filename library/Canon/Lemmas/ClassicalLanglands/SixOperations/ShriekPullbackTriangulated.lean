import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.CategoryTheory.Triangulated.ShiftAndProduct
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated

/-!
# The componentwise shift and the extraordinary inverse image are triangulated

The componentwise shift is a finite product of shifts of exact functors, hence triangulated; so is
`f^! = Lf^*[dim X - dim Y]`.
-/

noncomputable section

universe w w' u t

open CategoryTheory Limits TopologicalSpace

namespace ClassicalLanglands

section

variable {T : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u})
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- A shifted part commutes with shifts, with the sign of the shift. -/
abbrev shiftedPartCommShift {V : Opens T} (hV : IsClosed (V : Set T)) (n : ℤ) :
    (shiftedPart R hV n).CommShift ℤ :=
  haveI := preservesHomology_extendFromOpen R hV
  haveI : PreservesFiniteLimits (extendFromOpen V R) :=
    (extendFromOpen V R).preservesFiniteLimits_of_preservesHomology
  haveI : PreservesFiniteColimits (extendFromOpen V R) :=
    (extendFromOpen V R).preservesFiniteColimits_of_preservesHomology
  letI := Pretriangulated.shiftFunctorCommShift (DerivedCategory (SheafOfModules.{u} R)) n
  Functor.CommShift.comp (extendFromOpen V R).mapDerivedCategory (shiftFunctor _ n)

theorem isTriangulated_shiftedPart {V : Opens T} (hV : IsClosed (V : Set T)) (n : ℤ) :
    letI := shiftedPartCommShift R hV n
    (shiftedPart R hV n).IsTriangulated :=
  haveI := preservesHomology_extendFromOpen R hV
  haveI : PreservesFiniteLimits (extendFromOpen V R) :=
    (extendFromOpen V R).preservesFiniteLimits_of_preservesHomology
  haveI : PreservesFiniteColimits (extendFromOpen V R) :=
    (extendFromOpen V R).preservesFiniteColimits_of_preservesHomology
  letI := Pretriangulated.shiftFunctorCommShift (DerivedCategory (SheafOfModules.{u} R)) n
  haveI := Pretriangulated.isTriangulated_shiftFunctor
    (C := DerivedCategory (SheafOfModules.{u} R)) n
  Functor.IsTriangulated.instComp (extendFromOpen V R).mapDerivedCategory (shiftFunctor _ n)

variable {ι : Type t} {W : ι → Opens T} [CompactSpace T]
  (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤) (d : ι → ℤ)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- The componentwise shift is the product of the shifted parts. -/
def componentShiftIsProduct (A : DerivedCategory (SheafOfModules.{u} R)) :
    IsLimit (Fan.mk ((componentShift R hdisj hcov d).obj A)
      fun i => (componentShiftπ (R := R) hdisj hcov d i).app A) :=
  haveI := finite_nonempty_of_cover hdisj hcov
  (biproduct.isLimit fun i : {i // W i ≠ ⊥} =>
    (shiftedPart R (isClosed_of_cover hdisj hcov i.1) (d i.1)).obj A).ofIsoLimit
    (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)

instance : (componentShift R hdisj hcov d).CommShift ℤ :=
  letI (i : {i // W i ≠ ⊥}) := shiftedPartCommShift R (isClosed_of_cover hdisj hcov i.1) (d i.1)
  Functor.commShiftOfIsLimitFan _ (componentShiftπ (R := R) hdisj hcov d)
    (componentShiftIsProduct R hdisj hcov d)

instance : (componentShift R hdisj hcov d).IsTriangulated :=
  haveI := finite_nonempty_of_cover hdisj hcov
  letI (i : {i // W i ≠ ⊥}) := shiftedPartCommShift R (isClosed_of_cover hdisj hcov i.1) (d i.1)
  haveI (i : {i // W i ≠ ⊥}) :=
    isTriangulated_shiftedPart R (isClosed_of_cover hdisj hcov i.1) (d i.1)
  Functor.isTriangulated_of_isLimit_fan _ (componentShiftπ (R := R) hdisj hcov d)
    (componentShiftIsProduct R hdisj hcov d)

end

section

open AlgebraicGeometry DerivedGeometry

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

instance : (shriekPullback f).CommShift ℤ :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  inferInstanceAs ((derivedInverseImage f ⋙ componentShift (differentialOperatorSheaf X)
    (pairwise_disjoint_dimensionPairLocus f) (iSup_dimensionPairLocus f)
      fun p => (p.1 : ℤ) - p.2).CommShift ℤ)

instance : (shriekPullback f).IsTriangulated :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  inferInstanceAs ((derivedInverseImage f ⋙ componentShift (differentialOperatorSheaf X)
    (pairwise_disjoint_dimensionPairLocus f) (iSup_dimensionPairLocus f)
      fun p => (p.1 : ℤ) - p.2).IsTriangulated)

end

end ClassicalLanglands
