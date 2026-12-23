import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Grothendieck
import Canon.Lemmas.ClassicalLanglands.Mukai.DerivedAdjunctionModel
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelTransport
import Canon.Lemmas.InfinityCat.DerivedCategory.Quasicategory
import Canon.Lemmas.InfinityCat.LocalizationInverse
import Canon.Models.FurtherTheory.DerivedInfinityCategory.ChainLocalization
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# The values of a family are derived infinity-categories

In a family of derived categories of quasi-coherent sheaves the value at a quasi-compact separated
scheme is the derived infinity-category of the Grothendieck abelian category of quasi-coherent
modules: both are localisations of the complexes of quasi-coherent modules at quasi-isomorphisms.
Over the spectrum of a ring these are the complexes of modules over the ring.

## Main results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.exists_isEquivalence_derivedInfinityCategory`
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.exists_isEquivalence_moduleCat`
-/

universe u

open CategoryTheory SSet InfinityCat

noncomputable section

namespace AlgebraicGeometry.Scheme

open Modules

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P}

/-- The value of a family at a quasi-compact separated scheme is the derived infinity-category of
every category equivalent to that of quasi-coherent modules. -/
theorem IsDerivedQCohFamily.exists_isEquivalence_of_equivalence
    (h : IsDerivedQCohFamily P L q) (X : P.FullSubcategory) [X.obj.left.IsSeparated]
    [CompactSpace X.obj.left] {B : Type (u + 1)} [Category.{u} B] [Abelian B]
    [IsGrothendieckAbelian.{u} B] (Φ : B ≌ (qcProp X.obj.left).FullSubcategory) :
    ∃ e : (familyValue q X : SSet.{u + 1}) ⟶ derivedInfinityCategory B,
      InfinityCat.IsEquivalence e := by
  have := h.quasicategory_derivedQCoh X
  obtain ⟨l, hl⟩ := exists_isLocalizationAt_derivedInfinityCategory.{u} B
  obtain ⟨n, U, hU, hc⟩ := exists_finite_affine_cover X.obj.left
  let hV (i : ULift.{u} (Fin n)) : IsAffineOpen (U i.down) := hU i.down
  have hi := isLocalizationAt_nerveMap_toKFlat hV (Equiv.ulift.iSup_comp.trans hc)
    (h.isLocalizationAt_modelLocalization X)
  have : Φ.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : Φ.inverse.Additive := Φ.inverse_additive
  let A := ChainComplex.cochainComplexEquivalence (qcProp X.obj.left).FullSubcategory
  let C := (Φ.mapHomologicalComplex (ComplexShape.down ℤ)).trans A
  have hf (K K' : ChainComplex B ℤ) (f : K ⟶ K') (hf : QuasiIso f) : QuasiIso (C.functor.map f) :=
    (quasiIso_cochainComplexEquivalence_functor_map_iff _).2
      (inferInstanceAs (QuasiIso ((Φ.functor.mapHomologicalComplex _).map f)))
  have hr (K K' : CochainComplex (qcProp X.obj.left).FullSubcategory ℤ) (f : K ⟶ K')
      (hf : QuasiIso f) : QuasiIso (C.inverse.map f) :=
    have : QuasiIso (A.inverse.map f) := (quasiIso_cochainComplexEquivalence_functor_map_iff _).1
      ((quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (A.counitIso.app K) (A.counitIso.app K')
        (A.counitIso.hom.naturality f).symm)).2 hf)
    inferInstanceAs (QuasiIso ((Φ.inverse.mapHomologicalComplex _).map (A.inverse.map f)))
  obtain ⟨e, he, -⟩ := exists_isEquivalence_of_inverse_functors hi hl C.inverse C.functor hr hf
    (natEquiv_nerveMap_comp_of_app (G := 𝟭 _) hi.1 C.counit fun K =>
      (inferInstance : QuasiIso (C.counit.app K)))
    (natEquiv_nerveMap_comp_of_app (G := 𝟭 _) hl.1 C.unitInv fun K =>
      (inferInstance : QuasiIso (C.unitInv.app K)))
  exact ⟨e, he⟩

/-- **The value of a family at a quasi-compact separated scheme is the derived infinity-category of
quasi-coherent modules.** -/
theorem IsDerivedQCohFamily.exists_isEquivalence_derivedInfinityCategory
    (h : IsDerivedQCohFamily P L q) (X : P.FullSubcategory) [X.obj.left.IsSeparated]
    [CompactSpace X.obj.left] :
    ∃ e : (familyValue q X : SSet.{u + 1}) ⟶
        derivedInfinityCategory (qcProp X.obj.left).FullSubcategory,
      InfinityCat.IsEquivalence e :=
  h.exists_isEquivalence_of_equivalence X .refl

/-- **Over the spectrum of `R` the value of a family is the derived infinity-category of
`R`-modules.** -/
theorem IsDerivedQCohFamily.exists_isEquivalence_moduleCat (h : IsDerivedQCohFamily P L q)
    {R : CommRingCat.{u}} (a : Spec R ⟶ S) (ha : P (Over.mk a)) :
    ∃ e : (familyValue q (⟨Over.mk a, ha⟩ : P.FullSubcategory) : SSet.{u + 1}) ⟶
        derivedInfinityCategory (ModuleCat.{u} R), InfinityCat.IsEquivalence e :=
  have : (Over.mk a).left.IsSeparated := inferInstanceAs (Spec R).IsSeparated
  have : CompactSpace (Over.mk a).left := inferInstanceAs (CompactSpace (Spec R))
  h.exists_isEquivalence_of_equivalence ⟨Over.mk a, ha⟩ tildeEquiv

end AlgebraicGeometry.Scheme

end
