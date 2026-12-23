import Canon.ClassicalLanglands.DModule.HolonomicComplexes
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionHolonomic

/-!
# Componentwise shifts keep holonomic cohomology

The part of a bounded complex with holonomic cohomology on an open and closed subset has holonomic
cohomology, hence so has every componentwise shift, a finite sum of shifted parts.

## Main results

* `ClassicalLanglands.holonomicComplexes_componentShift`
-/

universe w u t

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits TopologicalSpace

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}

omit [CharZero k] [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The inclusion of an open and closed subscheme is quasi-compact. -/
lemma quasiCompact_ι_of_isClosed {V : X.left.Opens} (hV : IsClosed (V : Set X.left)) :
    QuasiCompact V.ι :=
  have : IsClosedImmersion V.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact hV)
  inferInstance

/-- A shifted part of a complex with holonomic cohomology has holonomic cohomology. -/
theorem homologyIn_shiftedPart {V : X.left.Opens} (hV : IsClosed (V : Set X.left)) (n : ℤ)
    (hA : DerivedCategory.homologyIn IsHolonomicDModule A) :
    DerivedCategory.homologyIn IsHolonomicDModule
      ((shiftedPart (differentialOperatorSheaf X) hV n).obj A) := by
  have := quasiCompact_ι_of_isClosed hV
  have := preservesHomology_extendFromOpen (differentialOperatorSheaf X) hV
  have : PreservesFiniteLimits (extendFromOpen V (differentialOperatorSheaf X)) :=
    Functor.preservesFiniteLimits_of_preservesHomology _
  have : PreservesFiniteColimits (extendFromOpen V (differentialOperatorSheaf X)) :=
    Functor.preservesFiniteColimits_of_preservesHomology _
  have h : DerivedCategory.homologyIn (IsHolonomicDModule (X := X))
      ((extendFromOpen V (differentialOperatorSheaf X)).mapDerivedCategory.obj A) := fun i =>
    (IsHolonomicDModule (X := X)).prop_of_iso
      (((extendFromOpen V (differentialOperatorSheaf X)).mapDerivedHomologyIso i).app A).symm
      (isHolonomicDModule_extendFromOpen V (hA i))
  exact ObjectProperty.le_shift (DerivedCategory.homologyIn (IsHolonomicDModule (X := X))) n _ h

/-- Componentwise shifts keep bounded complexes with holonomic cohomology. -/
theorem holonomicComplexes_componentShift [CompactSpace X.left] {ι : Type t}
    {W : ι → X.left.Opens} (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤)
    (d : ι → ℤ) (hA : holonomicComplexes X A) :
    holonomicComplexes X
      ((componentShift (differentialOperatorSheaf X) hdisj hcov d).obj A) := by
  have := finite_nonempty_of_cover hdisj hcov
  let : ∀ i, HasDerivedCategory
      (SheafOfModules.{u} (restrictSheafRing (W i) (differentialOperatorSheaf X))) :=
    fun _ => HasDerivedCategory.standard _
  refine ⟨bounded_componentShift hdisj hcov d hA.1, ?_⟩
  let F : {i // W i ≠ ⊥} → DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    fun i => (shiftedPart (differentialOperatorSheaf X) (isClosed_of_cover hdisj hcov i.1)
      (d i.1)).obj A
  have h : ∀ i, DerivedCategory.homologyIn (IsHolonomicDModule (X := X)) (F i) := fun i =>
    homologyIn_shiftedPart (isClosed_of_cover hdisj hcov i.1) (d i.1) hA.2
  exact (DerivedCategory.homologyIn (IsHolonomicDModule (X := X))).prop_of_iso
    (biproduct.isoProduct F).symm
    ((DerivedCategory.homologyIn (IsHolonomicDModule (X := X))).prop_product (f := F) h)

end ClassicalLanglands
