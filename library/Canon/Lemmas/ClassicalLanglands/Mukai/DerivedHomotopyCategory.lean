import Canon.Lemmas.ClassicalLanglands.Mukai.ModelObjects
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LocalizationDescent

/-!
# The homotopy category of a family of derived categories

In a family of derived categories of quasi-coherent sheaves the homotopy category of the fibre
over a quasi-compact separated scheme is the derived category of quasi-coherent modules: both are
the localisation of K-flat complexes at the quasi-isomorphisms.

## Main definitions and results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.homotopyEquivalence`: the equivalence.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.nonempty_iso_Q`: on all complexes it is the class
  of a K-flat replacement.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.nonempty_iso_single`: it takes a sheaf in a degree
  to that single object.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

open Modules

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P} (h : IsDerivedQCohFamily P L q)

namespace IsDerivedQCohFamily

/-- K-flat complexes in the homotopy category of the fibre. -/
def kFlatToHo (X : P.FullSubcategory) : (isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤
    hoFunctor.obj (familyValue q X : SSet.{u + 1}) :=
  nerveToHo ⋙ (hoFunctor.map (h.modelLocalization X)).toFunctor

/-- The homotopy category of the fibre is a localisation of K-flat complexes. -/
theorem isLocalization_kFlatToHo (X : P.FullSubcategory) :
    (h.kFlatToHo X).IsLocalization (kFlatQuasiIso X.obj.left) := by
  have := h.quasicategory_derivedQCoh X
  exact isLocalization_nerveToHo_comp (h.isLocalizationAt_modelLocalization X)

variable (X : P.FullSubcategory) [X.obj.left.IsSeparated] [CompactSpace X.obj.left]
  [HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory]

/-- **The homotopy category of the fibre is the derived category.** -/
def homotopyEquivalence : hoFunctor.obj (familyValue q X : SSet.{u + 1}) ≌
    DerivedCategory (qcProp X.obj.left).FullSubcategory :=
  haveI := h.isLocalization_kFlatToHo X
  haveI := isLocalization_kFlatToDerived (X := X.obj.left)
  Localization.uniq (h.kFlatToHo X) (kFlatToDerived X.obj.left) (kFlatQuasiIso X.obj.left)

/-- The equivalence keeps the classes of K-flat complexes. -/
theorem nonempty_kFlatToHo_comp_homotopyEquivalence :
    Nonempty (h.kFlatToHo X ⋙ (h.homotopyEquivalence X).functor ≅ kFlatToDerived X.obj.left) :=
  haveI := h.isLocalization_kFlatToHo X
  haveI := isLocalization_kFlatToDerived (X := X.obj.left)
  ⟨Localization.compUniqFunctor (h.kFlatToHo X) (kFlatToDerived X.obj.left)
    (kFlatQuasiIso X.obj.left)⟩

variable {X} in
/-- On all complexes the equivalence is the class of a K-flat replacement. -/
theorem nonempty_iso_Q {ι : Type u} [LinearOrder ι] [Fintype ι] {U : ι → X.obj.left.Opens}
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤) :
    Nonempty (toKFlat hU ⋙ h.kFlatToHo X ≅
      DerivedCategory.Q ⋙ (h.homotopyEquivalence X).inverse) := by
  let e := h.homotopyEquivalence X
  obtain ⟨i⟩ := h.nonempty_kFlatToHo_comp_homotopyEquivalence X
  let j : toKFlat hU ⋙ kFlatToDerived X.obj.left ≅ kFlatReplacement hU ⋙ DerivedCategory.Q :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm
  have : IsIso (Functor.whiskerRight (kFlatReplacementToSections hU) DerivedCategory.Q) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K =>
      Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) _
        (quasiIso_kFlatReplacementToSections hU K)
  have : IsIso (Functor.whiskerRight (toSectionsReplacement hU) DerivedCategory.Q) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K =>
      Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) _
        (quasiIso_toSectionsReplacement hU hcov K)
  let a : toKFlat hU ⋙ kFlatToDerived X.obj.left ≅ DerivedCategory.Q :=
    j ≪≫ asIso (Functor.whiskerRight (kFlatReplacementToSections hU) DerivedCategory.Q) ≪≫
      (asIso (Functor.whiskerRight (toSectionsReplacement hU) DerivedCategory.Q)).symm ≪≫
        Functor.leftUnitor _
  exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ e.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫ a) e.inverse⟩

variable {X} in
/-- The equivalence takes a sheaf in a degree to that single object. -/
theorem nonempty_iso_single {n : ℤ} (M : (qcProp X.obj.left).FullSubcategory)
    {c : (familyValue q X : SSet.{u + 1}) _⦋0⦌} (hc : IsPlacedSheaf q L M.obj n c) :
    Nonempty ((h.homotopyEquivalence X).functor.obj (Truncated.HomotopyCategory.mk c) ≅
      (DerivedCategory.singleFunctor (qcProp X.obj.left).FullSubcategory n).obj M) := by
  have := h.quasicategory_derivedQCoh X
  obtain ⟨K, hK, hK₀, ⟨eK⟩⟩ := hc
  obtain ⟨a, ha⟩ := (h.isRepresentedBy_iff c K).1 hK
  obtain ⟨i⟩ := h.nonempty_kFlatToHo_comp_homotopyEquivalence X
  obtain ⟨j⟩ := nonempty_kFlatToDerived_iso_single K hK₀ eK
  have := (SSet.isInvertibleEdge_iff_isIso_homMk a).1 ((isInvertibleEdge_iff_edge a).1 ha)
  exact ⟨(h.homotopyEquivalence X).functor.mapIso (asIso
    (Truncated.HomotopyCategory.homMk a.toTruncated)) ≪≫ i.app K ≪≫ j⟩

end IsDerivedQCohFamily

end AlgebraicGeometry.Scheme

end
