import Canon.Lemmas.Bicategory.Companions.Natural
import Canon.Lemmas.CobordismLow.Companions.System

/-!
# Natural families of relabellings

A bijection at every object and a relabelling over them at every 1-morphism, such that transfer
along the relabellings carries one pseudofunctor to another, give inverse natural families of
squares of the companion system.

## Main definitions

* `CobordismLow.FramedPoints.RelabellingFamily F G`: such families.
* `CobordismLow.FramedPoints.RelabellingFamily.naturalEquiv`: their natural families of squares.
-/

open CategoryTheory Bicategory Set

noncomputable section

namespace CobordismLow

open FramedPoints FramedTwoCell
open FramedBordism (Relabelling SquareCore)

universe u' v' w'

variable {C : Type u'} [Bicategory.{w', v'} C]

/-- The cells of relabellings are natural: transferred 2-cells slide past them. -/
theorem FramedTwoCell.squareCell_naturality {X X' Y Y' : FramedPoints} {φ : X.Bijection X'}
    {ψ : Y.Bijection Y'} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (r : Relabelling φ ψ f f')
    (r' : Relabelling φ ψ g g') {x : f ⟶ g} {y : f' ⟶ g'} (h : transfer r r' x = y) :
    x ▷ arcsHom ψ ≫ (squareCell r').hom = (squareCell r).hom ≫ arcsHom φ ◁ y := by
  subst h
  conv_lhs => arg 1; rw [← transfer_refl x]
  rw [← transfer_whiskerRight _ _ (Relabelling.arcs ψ), ← transfer_whiskerLeft (Relabelling.arcs φ)]
  simp only [squareCell, transferIso_hom]
  exact (transfer_comp _ _ _ _ _).symm.trans
    ((congrArg _ (slideVia_naturality _ _ x)).trans (transfer_comp _ _ _ _ _))

/-- Transfer along inverse relabellings undoes transfer. -/
theorem FramedTwoCell.transfer_symm {X X' Y Y' : FramedPoints} {e : X.Bijection X'}
    {e' : Y.Bijection Y'} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (r : Relabelling e e' f f')
    (r' : Relabelling e e' g g') (x : f ⟶ g) :
    transfer r.symm r'.symm (transfer r r' x) = x := by
  rw [← transfer_trans]
  refine (transfer_congr (s := Relabelling.refl f) (s' := Relabelling.refl g) ?_ ?_ x).trans
    (transfer_refl x)
  · exact fun q hq ↦ r.left_inv hq
  · exact fun q hq ↦ r'.left_inv hq

/-- A bijection after its inverse is the identity. -/
theorem FramedPoints.Bijection.trans_symm {X Y : FramedPoints} (e : X.Bijection Y) :
    e.trans e.symm = Bijection.refl X :=
  Bijection.ext fun x ↦ e.toEquiv.symm_apply_apply x

/-- A bijection before its inverse is the identity. -/
theorem FramedPoints.Bijection.symm_trans {X Y : FramedPoints} (e : X.Bijection Y) :
    e.symm.trans e = Bijection.refl Y :=
  Bijection.ext fun x ↦ e.toEquiv.apply_symm_apply x

/-- A bijection at every object and a relabelling at every 1-morphism, natural in the 2-morphisms
and compatible with the comparisons of two pseudofunctors. -/
structure FramedPoints.RelabellingFamily (F G : C ⥤ᵖ FramedPoints) where
  /-- The bijection at an object. -/
  app (A : C) : (F.obj A).Bijection (G.obj A)
  /-- The relabelling at a 1-morphism. -/
  rel {A B : C} (f : A ⟶ B) : Relabelling (app A) (app B) (F.map f) (G.map f)
  transfer_map₂ {A B : C} {f g : A ⟶ B} (η : f ⟶ g) :
    transfer (rel f) (rel g) (F.map₂ η) = G.map₂ η
  transfer_mapId (A : C) :
    transfer (rel (𝟙 A)) (Relabelling.idPoints (app A)) (F.mapId A).hom = (G.mapId A).hom
  transfer_mapComp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    transfer (rel (f ≫ g)) ((rel f).glue (rel g)) (F.mapComp f g).hom = (G.mapComp f g).hom

namespace FramedPoints.RelabellingFamily

variable {F G : C ⥤ᵖ FramedPoints} (R : RelabellingFamily F G)

/-- The inverse family. -/
protected def symm : RelabellingFamily G F where
  app A := (R.app A).symm
  rel f := (R.rel f).symm
  transfer_map₂ η := by
    rw [← R.transfer_map₂ η, transfer_symm]
  transfer_mapId A := by
    rw [← R.transfer_mapId A]
    exact (transfer_congr (s := (R.rel (𝟙 A)).symm) (s' := (Relabelling.idPoints (R.app A)).symm)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans (transfer_symm _ _ _)
  transfer_mapComp f g := by
    rw [← R.transfer_mapComp f g]
    refine (transfer_congr (s := (R.rel (f ≫ g)).symm) (s' := ((R.rel f).glue (R.rel g)).symm)
      (fun _ _ ↦ rfl) (fun q _ ↦ ?_) _).trans (transfer_symm _ _ _)
    change FramedSurface.overPlane _ q = FramedSurface.overPlane _ q
    simp [FramedBordism.Relabelling.glue, (R.rel f).length_eq]

/-- The natural family of squares. -/
def natural : companions.Natural F G where
  app := R.app
  core f := SquareCore.ofMap (R.rel f).toFun
  isOver f := SquareCore.isOver_ofMap (R.rel f)
  naturality₂ {A B f g} η := by
    change _ ▷ _ ≫ (coreCell _ _ _ _).hom = (coreCell _ _ _ _).hom ≫ _
    rw [coreCell_eq _ (R.rel f) rfl, coreCell_eq _ (R.rel g) rfl]
    exact squareCell_naturality _ _ (R.transfer_map₂ η)
  naturality_id A := by
    change (coreCell _ _ _ _).hom ≫ _ = _
    rw [coreCell_eq _ (R.rel (𝟙 A)) rfl]
    exact (squareCell_naturality _ _ (R.transfer_mapId A)).symm.trans
      (congrArg (_ ≫ ·) (squareCell_idPoints (R.app A)))
  naturality_comp {A B D} f g := by
    change (coreCell _ _ _ _).hom ≫ _ = _ ≫ _ ≫ _ ◁ (coreCell _ _ _ _).hom ≫ _ ≫
      (coreCell _ _ _ _).hom ▷ _ ≫ _
    rw [coreCell_eq _ (R.rel (f ≫ g)) rfl, coreCell_eq _ (R.rel f) rfl, coreCell_eq _ (R.rel g) rfl]
    exact (squareCell_naturality _ _ (R.transfer_mapComp f g)).symm.trans
      (congrArg (_ ≫ ·) (squareCell_glue (R.rel f) (R.rel g)))

/-- The inverse natural families of squares. -/
def naturalEquiv : companions.NaturalEquiv F G where
  hom := R.natural
  inv := R.symm.natural
  hom_inv_app A := Bijection.trans_symm (R.app A)
  inv_hom_app A := Bijection.symm_trans (R.app A)
  hom_inv_core f := (SquareCore.comp_ofMap (N := G.map f) (G := (R.rel f).symm.toFun)
    (R.rel f).isFramedMap.mapsTo).trans
      (SquareCore.ofMap_congr (N := F.map f) (G := id) fun _ hq ↦ (R.rel f).left_inv hq)
  inv_hom_core f := (SquareCore.comp_ofMap (N := F.map f) (G := (R.rel f).toFun)
    (R.rel f).symm.isFramedMap.mapsTo).trans
      (SquareCore.ofMap_congr (N := G.map f) (G := id) fun _ hq ↦ (R.rel f).right_inv hq)

end FramedPoints.RelabellingFamily

end CobordismLow
