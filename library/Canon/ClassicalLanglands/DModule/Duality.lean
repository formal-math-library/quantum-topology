/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.DualityTarget
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.ClassicalLanglands.DModule.BiInduction
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Localization.Opposite

/-!
# Duality of D-modules

On a smooth scheme over a field of characteristic zero the dual of a complex `M` of left
`D_X`-modules is `RHom_{D_X}(M, D_X) ⊗ ω⁻¹` shifted by the dimension.  It is computed as the
complex of `D_X`-linear maps into a K-injective resolution of `D_X ⊗ ω⁻¹` with its two actions,
placed on the part of dimension `n` in degree `-n`.

## Main definitions

* `ClassicalLanglands.duality`: the duality functor on the derived category.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- The union of the parts of dimension `n` with `n = -j`: the part where `D_X ⊗ ω⁻¹` stands in
degree `j`. -/
def dualityLocus (j : ℤ) : X.left.Opens :=
  ⨆ n : ℕ, ⨆ (_ : (n : ℤ) = -j), dimensionLocus X n

/-- The complex `D_X ⊗ ω⁻¹[dim X]`: on the part of dimension `n` the bimodule in degree `-n`. -/
def dualityComplex : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ where
  X j := sectionsSupportedIn (dualityTarget X) (dualityLocus X j)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

/-- K-injective resolutions of `D_X ⊗ ω⁻¹[dim X]` exist. -/
theorem exists_dualityResolution :
    ∃ I : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ,
      I.IsKInjective ∧ ∃ η : dualityComplex X ⟶ I, QuasiIso η := by
  have := SheafOfModules.isGrothendieckAbelian (biOperatorSheaf X)
  obtain ⟨R, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (SheafOfModules.{u} (biOperatorSheaf X))
  exact ⟨R.obj (dualityComplex X), (h _).2.2.1, η.app _, (h _).2.1⟩

/-- A K-injective resolution of `D_X ⊗ ω⁻¹[dim X]`. -/
def dualityResolution : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ :=
  (exists_dualityResolution X).choose

instance : (dualityResolution X).IsKInjective := (exists_dualityResolution X).choose_spec.1

/-- The map from `D_X ⊗ ω⁻¹[dim X]` to its resolution. -/
def dualityResolutionι : dualityComplex X ⟶ dualityResolution X :=
  (exists_dualityResolution X).choose_spec.2.choose

instance : QuasiIso (dualityResolutionι X) :=
  (exists_dualityResolution X).choose_spec.2.choose_spec

omit [CharZero k] [Smooth X.hom] in
/-- Restriction along the first factor preserves K-injective complexes. -/
theorem isKInjective_firstFactor (I : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ)
    [I.IsKInjective] : CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars (firstFactor X)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) :=
  (biInductionAdjunction X).isKInjective_map I

/-- The complex of `D_X`-linear maps for the first action into a complex with two actions, with
the second action. -/
def dualComplexFunctor (I : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ) :
    (CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)ᵒᵖ ⥤
      CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  SheafHomComplex.functor (φ := firstFactor X) (ψ := secondFactor X)
    (fun U => firstFactor_mul_secondFactor X U.unop) I

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [CharZero k] [Smooth X.hom] in
/-- Maps into a K-injective complex take quasi-isomorphisms to isomorphisms of the derived
category. -/
theorem dualComplexFunctor_isInvertedBy
    (I : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ) [I.IsKInjective] :
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
      (ComplexShape.up ℤ)).op.IsInvertedBy (dualComplexFunctor X I ⋙ DerivedCategory.Q) :=
  fun K L f hf => by
    have := isKInjective_firstFactor X I
    have : QuasiIso f.unop := hf
    have : QuasiIso ((dualComplexFunctor X I).map f) :=
      SheafHomComplex.quasiIso_complexMap I (fun U => firstFactor_mul_secondFactor X U.unop) f.unop
    exact inferInstanceAs (IsIso (DerivedCategory.Q.map ((dualComplexFunctor X I).map f)))

/-- Duality of complexes of left D-modules on a smooth scheme over a field of characteristic zero,
`D(M) = RHom_{D_X}(M, D_X) ⊗_{O_X} ω_X^{-1}[dim X]`, as a contravariant functor of the derived
category.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities (lecture notes, Math 732, Winter 2023), Section 6.6
(before Exercise 6.55)
Convention: `D_X ⊗ ω⁻¹` is realised as the differential operators `ω → O`, with `P` acting by composition after and by composition before with `ᵗP`; the shift is by the local dimension, and `RHom` is computed by a K-injective resolution of this bimodule. -/
def duality :
    (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))ᵒᵖ ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  Localization.lift (dualComplexFunctor X (dualityResolution X) ⋙ DerivedCategory.Q)
    (dualComplexFunctor_isInvertedBy X (dualityResolution X)) DerivedCategory.Q.op

/-- The dual of a complex is the complex of maps into the resolution. -/
def dualityQIso : DerivedCategory.Q.op ⋙ duality X ≅
    dualComplexFunctor X (dualityResolution X) ⋙ DerivedCategory.Q :=
  Localization.fac _ _ _

end ClassicalLanglands

end
