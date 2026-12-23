import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedPullback
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.DerivedTransport.HomotopyProduct
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.DerivedTransport.TensorDerived
import Canon.Lemmas.ClassicalLanglands.Mukai.AffineDerivedPushforward

/-!
# Transport in a family of derived categories is derived inverse image and tensor product

In a family of derived categories of quasi-coherent sheaves the homotopy category of the fibre over
a quasi-compact separated scheme is the derived category of quasi-coherent modules.  A functor of
fibres therefore induces a functor of derived categories.  For the transport along a morphism of
schemes this is the left derived functor of the inverse image; for the transport along the map of
pointed finite sets that joins two points it is the left derived functor, in both variables, of the
tensor product.

## Main definitions and results

* `MainEquivalence.DerivedTransport.onDerived`, `MainEquivalence.DerivedTransport.onDerived₂`: the
  induced functors.
* `MainEquivalence.DerivedTransport.exists_isLeftDerivedFunctor_pullback`
* `MainEquivalence.DerivedTransport.exists_isLeftDerivedFunctor_tensor`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry
  AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.DerivedTransport

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P} (h : IsDerivedQCohFamily P L q)
  {X Y : P.FullSubcategory} [X.obj.left.IsSeparated] [CompactSpace X.obj.left]
  [HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory]

section Pullback

variable [Y.obj.left.IsSeparated] [CompactSpace Y.obj.left]
  [HasDerivedCategory.{u + 1} (qcProp Y.obj.left).FullSubcategory]

/-- The functor of derived categories of quasi-coherent modules that a functor between fibres
induces. -/
def onDerived (F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y) :
    DerivedCategory (qcProp X.obj.left).FullSubcategory ⥤
      DerivedCategory (qcProp Y.obj.left).FullSubcategory :=
  (h.homotopyEquivalence X).inverse ⋙ (hoFunctor.map F).toFunctor ⋙
    (h.homotopyEquivalence Y).functor

/-- A functor between fibres that extends a functor of K-flat complexes induces one that extends it
to the derived category. -/
theorem nonempty_iso_onDerived {F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y}
    {G : (isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤
      (isKFlatQuasicoherent Y.obj.left).FullSubcategory}
    (hF : AreNaturallyEquivalent (h.modelLocalization X ≫ F) (nerveMap G ≫ h.modelLocalization Y)) :
    Nonempty (kFlatToDerived X.obj.left ⋙ onDerived h F ≅ G ⋙ kFlatToDerived Y.obj.left) := by
  have := h.quasicategory_derivedQCoh X
  have := h.quasicategory_derivedQCoh Y
  obtain ⟨jX⟩ := h.nonempty_kFlatToHo_comp_homotopyEquivalence X
  obtain ⟨jY⟩ := h.nonempty_kFlatToHo_comp_homotopyEquivalence Y
  obtain ⟨θ⟩ := InfinityCat.nonempty_iso_of_nerveMap_square (𝟭 _) G (𝟭 _)
    (h.modelLocalization X) (h.modelLocalization Y) F hF
  let eX := h.homotopyEquivalence X
  let eY := h.homotopyEquivalence Y
  exact ⟨Functor.isoWhiskerRight jX.symm (onDerived h F) ≪≫
    Functor.isoWhiskerLeft (h.kFlatToHo X) (Functor.isoWhiskerRight eX.unitIso.symm
      ((hoFunctor.map F).toFunctor ⋙ eY.functor)) ≪≫
    Functor.isoWhiskerRight θ eY.functor ≪≫ Functor.isoWhiskerLeft G jY⟩

/-- **Transport along a morphism of schemes is the left derived functor of the inverse image.** -/
theorem exists_isLeftDerivedFunctor_pullback {f : Y ⟶ X}
    {F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y} (hF : IsFamilyPullback q f F) :
    ∃ α : DerivedCategory.Q ⋙ onDerived h F ⟶
        (qcPullback f.hom.left).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q,
      (onDerived h F).IsLeftDerivedFunctor α (HomologicalComplex.quasiIso _ (.up ℤ)) := by
  obtain ⟨n, U, hU, hc⟩ := exists_finite_affine_cover X.obj.left
  let hV (i : ULift.{u} (Fin n)) : IsAffineOpen (U i.down) := hU i.down
  have hcov : ⨆ i : ULift.{u} (Fin n), U i.down = ⊤ := Equiv.ulift.iSup_comp.trans hc
  let G := derivedPullback f.hom.left hV hcov
  let α := derivedPullbackCounit f.hom.left hV hcov
  have hG : G.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso _ (.up ℤ)) :=
    isLeftDerivedFunctor_derivedPullback f.hom.left hV hcov
  obtain ⟨b⟩ := nonempty_iso_onDerived h (hF.areNaturallyEquivalent_modelLocalization h)
  have := isLocalization_kFlatToDerived (X := X.obj.left)
  have hα : ∀ K, IsIso ((Functor.whiskerLeft (ofKFlat X.obj.left) α).app K) := fun K =>
    isIso_derivedPullbackCounit_app f.hom.left hV hcov
      ((qcKFlatEquivalence X.obj.left).inverse.obj K).property
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (ofKFlat X.obj.left) α)
  let a : kFlatToDerived X.obj.left ⋙ G ≅ kFlatPullback f.hom.left ⋙ kFlatToDerived Y.obj.left :=
    asIso (Functor.whiskerLeft (ofKFlat X.obj.left) α)
  let e : onDerived h F ≅ G := Localization.liftNatIso (kFlatToDerived X.obj.left)
    (kFlatQuasiIso X.obj.left) (kFlatToDerived X.obj.left ⋙ onDerived h F)
    (kFlatToDerived X.obj.left ⋙ G) _ _ (b ≪≫ a.symm)
  exact ⟨Functor.whiskerLeft _ e.hom ≫ α,
    (Functor.isLeftDerivedFunctor_iff_of_iso _ _ _ α _ e rfl).2 hG⟩

end Pullback

section Tensor

/-- The functor of two variables on the derived category of quasi-coherent modules that a functor
of two variables on the fibre induces. -/
def onDerived₂ (T : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶
      familyValue q X) :
    DerivedCategory (qcProp X.obj.left).FullSubcategory ×
        DerivedCategory (qcProp X.obj.left).FullSubcategory ⥤
      DerivedCategory (qcProp X.obj.left).FullSubcategory :=
  (h.homotopyEquivalence X).inverse.prod (h.homotopyEquivalence X).inverse ⋙
    (Functor.LaxMonoidal.μ hoFunctor (familyValue q X : SSet.{u + 1})
      (familyValue q X : SSet.{u + 1})).toFunctor ⋙
      (hoFunctor.map T).toFunctor ⋙ (h.homotopyEquivalence X).functor

variable {T : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶
  familyValue q X} (hT : IsFamilyTensor q X T)

include hT in
/-- The functor of two variables that a derived tensor product induces is the tensor product on
K-flat complexes. -/
theorem nonempty_iso_onDerived₂ :
    Nonempty ((kFlatToDerived X.obj.left).prod (kFlatToDerived X.obj.left) ⋙ onDerived₂ h T ≅
      kFlatTensor X.obj.left ⋙ kFlatToDerived X.obj.left) := by
  have := h.quasicategory_derivedQCoh X
  let e := h.homotopyEquivalence X
  let K := h.kFlatToHo X
  obtain ⟨j⟩ := h.nonempty_kFlatToHo_comp_homotopyEquivalence X
  obtain ⟨θ⟩ := nonempty_iso_of_pair (hT.areNaturallyEquivalent_modelLocalization h)
  let i : K ≅ kFlatToDerived X.obj.left ⋙ e.inverse :=
    K.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft K e.unitIso ≪≫ Functor.isoWhiskerRight j e.inverse
  let i₂ : (kFlatToDerived X.obj.left).prod (kFlatToDerived X.obj.left) ⋙ e.inverse.prod e.inverse ≅
      K.prod K := NatIso.prod i.symm i.symm
  exact ⟨Functor.isoWhiskerRight i₂ ((Functor.LaxMonoidal.μ hoFunctor
      (familyValue q X : SSet.{u + 1}) (familyValue q X : SSet.{u + 1})).toFunctor ⋙
        (hoFunctor.map T).toFunctor ⋙ e.functor) ≪≫
    Functor.isoWhiskerRight θ e.functor ≪≫ Functor.isoWhiskerLeft (kFlatTensor X.obj.left) j⟩

include hT in
/-- **The derived tensor product of a family is the left derived functor, in both variables, of the
tensor product of complexes of quasi-coherent modules.** -/
theorem exists_isLeftDerivedFunctor_tensor :
    ∃ α : DerivedCategory.Q.prod DerivedCategory.Q ⋙ onDerived₂ h T ⟶
        qcTensor X.obj.left ⋙ DerivedCategory.Q,
      (onDerived₂ h T).IsLeftDerivedFunctor α
        ((HomologicalComplex.quasiIso _ (.up ℤ)).prod (HomologicalComplex.quasiIso _ (.up ℤ))) :=
  (nonempty_iso_onDerived₂ h hT).elim exists_isLeftDerivedFunctor_qcTensor

end Tensor

end MainEquivalence.DerivedTransport
