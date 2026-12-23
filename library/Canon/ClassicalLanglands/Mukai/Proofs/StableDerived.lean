import Canon.Bridge.Proofs.InfinityCat.DerivedStable.Stable
import Canon.ClassicalLanglands.Mukai.Proofs.StableFibre
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Fibre
import Canon.Lemmas.ClassicalLanglands.SchemeFamily

/-!
# Stability of the derived infinity-category of quasi-coherent sheaves

In every family of derived categories of quasi-coherent sheaves the category of a quasi-compact
separated scheme is stable: it is a localisation of the K-flat complexes of quasi-coherent sheaves
at the quasi-isomorphisms, hence equivalent to the derived infinity-category of the quasi-coherent
modules.

## Main results

* `AlgebraicGeometry.Scheme.isStableCategory_derivedQCoh`.
* `AlgebraicGeometry.Scheme.isStableCategory_derivedQCoh_of_locallyOfFiniteType`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.RelativeLocalization

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

/-- **The derived category of a quasi-compact separated scheme in a family is stable.** -/
theorem isStableCategory_derivedQCoh
    {E : SSet.{u + 1}} {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P}
    (h : IsDerivedQCohFamily P L q) (X : P.FullSubcategory) [X.obj.left.IsSeparated]
    [CompactSpace X.obj.left] :
    IsStableCategory (familyValue q X : SSet.{u + 1}) := by
  have : Quasicategory E := h.isLocalization.1
  exact Modules.isStableCategory_fibre_of_kFlat
    (isStableCategory_derivedInfinityCategory _)
    (fun A _ f => KFlatTuple.exists_isStronglyCocartesian A f)
    KFlatTuple.isStableVertical_verticalQuasiIso h.comp_proj
    ((KFlatTuple.isLocalizationAt_verticalQuasiIso_iff P L).2 h.isLocalization)
    ((op X, FinPtd.of 1) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})
    (KFlatTuple.fibreFunctor X) (KFlatTuple.verticalQuasiIso_fibreFunctor_map_iff (X := X))

/-- A scheme separated and of finite type over a field has a stable derived category in every
family. -/
theorem isStableCategory_derivedQCoh_of_locallyOfFiniteType {k : Type u} [Field k]
    {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
    {E : SSet.{u + 1}} {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P}
    (h : IsDerivedQCohFamily P L q) (X : P.FullSubcategory) [LocallyOfFiniteType X.obj.hom]
    [QuasiCompact X.obj.hom] [IsSeparated X.obj.hom] :
    IsStableCategory (familyValue q X : SSet.{u + 1}) := by
  have : X.obj.left.IsSeparated := Modules.isSeparated_of_spec X.obj.hom
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  exact isStableCategory_derivedQCoh h X

end AlgebraicGeometry.Scheme
