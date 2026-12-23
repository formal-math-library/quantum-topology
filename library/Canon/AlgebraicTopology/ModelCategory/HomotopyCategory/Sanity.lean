import Canon.AlgebraicTopology.ModelCategory.HomotopyCategory
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

universe v u

open CategoryTheory

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- The functor `γ : M ⥤ HoM` sends every weak equivalence of `M` to an isomorphism.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 14.4.5.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.4.2; Theorem 3.4.5.
Catalogue: ht-def-homotopy-category-4. -/
theorem isIso_toHoCat_map_of_weakEquivalence {X Y : C} (w : X ⟶ Y) [WeakEquivalence w] :
    IsIso (toHoCat.map w) := by
  have hw : (weakEquivalences (CofibrantObject.HoCat C)).inverseImage
      CofibrantObject.HoCat.resolution w :=
    (CofibrantObject.HoCat.localizerMorphismResolution C).map w
      ((weakEquivalence_iff w).1 inferInstance)
  have : IsIso ((inducedFunctor (bifibrantResolution C).obj).map (toHoCat.map w)) :=
    Localization.inverts CofibrantObject.HoCat.bifibrantResolution
      (weakEquivalences (CofibrantObject.HoCat C)) _ hw
  exact (fullyFaithfulInducedFunctor (bifibrantResolution C).obj).isIso_of_isIso_map
    (toHoCat.map w)

/-- The functor `γ : M ⥤ HoM` is a localization of `M` with respect to the weak equivalences.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 14.4.5.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.4.2; Theorem 3.4.5.
Catalogue: ht-def-homotopy-category-4. -/
theorem toHoCat_isLocalization : (toHoCat (C := C)).IsLocalization (weakEquivalences C) := by
  let W := weakEquivalences C
  let T := CofibrantObject.HoCat.toLocalization W.Q
  have hT : (weakEquivalences (CofibrantObject.HoCat C)).IsInvertedBy T := by
    intro X Y f hf
    obtain ⟨X, rfl⟩ := CofibrantObject.toHoCat_obj_surjective X
    obtain ⟨Y, rfl⟩ := CofibrantObject.toHoCat_obj_surjective Y
    obtain ⟨f, rfl⟩ := CofibrantObject.toHoCat.map_surjective f
    rw [← weakEquivalence_iff, CofibrantObject.weakEquivalence_toHoCat_map_iff,
      weakEquivalence_iff_of_objectProperty, weakEquivalence_iff] at hf
    exact Localization.inverts W.Q W f.hom hf
  let G : BifibrantObject.HoCat C ⥤ W.Localization :=
    Localization.lift T hT CofibrantObject.HoCat.bifibrantResolution
  let eG : CofibrantObject.HoCat.bifibrantResolution ⋙ G ≅ T :=
    Localization.fac T hT CofibrantObject.HoCat.bifibrantResolution
  let e₁ : bifibrantResolution C ⋙ G ≅ W.Q :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eG ≪≫
      asIso (CofibrantObject.HoCat.resolutionCompToLocalizationNatTrans W.Q)
  let L₂ : BifibrantObject C ⥤ W.Localization :=
    BifibrantObject.ιCofibrantObject ⋙ CofibrantObject.ι ⋙ W.Q
  let e₂ : BifibrantObject.toHoCat ⋙ G ≅ L₂ :=
    Functor.isoWhiskerLeft _ ((Functor.leftUnitor G).symm ≪≫
        Functor.isoWhiskerRight CofibrantObject.HoCat.adjCounitIso.symm G ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eG) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight BifibrantObject.toHoCatCompιCofibrantObject T ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (CofibrantObject.HoCat.toHoCatCompToLocalizationIso W.Q)
  have : G.IsEquivalence := Functor.isEquivalence_of_iso
    (Localization.isoUniqFunctor BifibrantObject.toHoCat L₂
      (weakEquivalences (BifibrantObject C)) G e₂).symm
  have : (bifibrantResolution C).IsLocalization W :=
    Functor.IsLocalization.of_equivalence_target W.Q W (bifibrantResolution C)
      G.asEquivalence.symm
      (Functor.isoWhiskerRight e₁.symm _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ G.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _)
  let I := inducedFunctor (bifibrantResolution C).obj
  have : (bifibrantResolution C).EssSurj := Localization.essSurj _ W
  have : I.EssSurj := ⟨fun Y ↦ ⟨(bifibrantResolution C).objPreimage Y,
    ⟨(bifibrantResolution C).objObjPreimageIso Y⟩⟩⟩
  have : I.IsEquivalence := { }
  exact Functor.IsLocalization.of_equivalence_target (bifibrantResolution C) W toHoCat
    I.asEquivalence.symm
    (Functor.isoWhiskerRight (Iso.refl _ : bifibrantResolution C ≅ toHoCat ⋙ I)
        I.asEquivalence.symm.functor ≪≫
      Functor.associator toHoCat I I.asEquivalence.symm.functor ≪≫
      Functor.isoWhiskerLeft toHoCat I.asEquivalence.unitIso.symm ≪≫
      Functor.rightUnitor toHoCat)

/-- For `X` cofibrant and `Y` fibrant, two maps `f g : X ⟶ Y` have the same image under
`γ : M ⥤ HoM` if and only if they are left homotopic.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 14.4.5.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Theorem 3.4.5.
Catalogue: ht-def-homotopy-category-4. -/
theorem toHoCat_map_eq_iff_leftHomotopyRel {X Y : C} [IsCofibrant X] [IsFibrant Y]
    (f g : X ⟶ Y) : toHoCat.map f = toHoCat.map g ↔ LeftHomotopyRel f g := by
  have := toHoCat_isLocalization (C := C)
  exact (LeftHomotopyRel.iff_map_eq (L := toHoCat) (X := X) (Y := Y)).symm

end HomotopicalAlgebra
