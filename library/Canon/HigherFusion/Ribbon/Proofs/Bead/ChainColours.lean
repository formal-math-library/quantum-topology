import Canon.HigherFusion.Ribbon.Proofs.BeadModel
import Canon.TangleGeneral.Labels.Proofs.LabelMap

/-!
# Configurations of points coloured by chains of zones

The `c` middles divide the heights into `c + 1` zones.  A vertical strand with a height that
passes the middles upwards meets the intervals of the last direction in a chain of zones.  So
vertical strands are seen as configurations of points in the first two directions whose colours
are a colour and such a chain; selecting intervals composes the chain.

## Main definitions

* `HigherFusion.Bead.ZoneChain c Z`: the chains.
* `HigherFusion.Bead.chainColoured S c`: the diagram of the configurations.
-/

open CategoryTheory Opposite HigherBord
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (labelModel mapPointModel)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion.Bead

/-- A chain of the `c + 1` zones along the intervals of one direction. -/
abbrev ZoneChain (c : ℕ) (Z : SimplexCategory) : Type :=
  {f : Fin (Z.len + 1) → Fin (c + 1) // Monotone f}

/-- A selection of intervals selects the entries of a chain. -/
def zoneChainMap (c : ℕ) {Z Z' : SimplexCategory} (g : Z' ⟶ Z) :
    C(ZoneChain c Z, ZoneChain c Z') :=
  ⟨fun f ↦ ⟨f.1 ∘ g.toOrderHom, f.2.comp g.toOrderHom.monotone⟩, by fun_prop⟩

/-- A colour and a chain, with the plane of the points of the first two directions over them. -/
abbrev chainPlane (S : Type) [TopologicalSpace S] (c : ℕ) (Z : SimplexCategory) :
    C(S × ZoneChain c Z, Plane 2 0) :=
  ContinuousMap.const (S × ZoneChain c Z) (HigherTangle.basePoint 0 2 0)

/-- **Configurations of points of the first two directions coloured by a colour and a chain of
zones along the last.** -/
def chainColoured (S : Type) [TopologicalSpace S] (c : ℕ) :
    TangleGeneral.Local.Diagram (2 + 1) where
  obj K := (labelModel (chainPlane S c (K.unop 2))).diagram.obj (op fun i ↦ K.unop i.castSucc)
  map {K K'} g :=
    (labelModel (chainPlane S c (K.unop 2))).diagram.map
        (Quiver.Hom.op fun i ↦ g.unop i.castSucc :
          (op fun i : Fin (2 + 0) ↦ K.unop i.castSucc) ⟶ op fun i ↦ K'.unop i.castSucc) ≫
      (mapPointModel (π := chainPlane S c (K'.unop 2)) (π' := chainPlane S c (K.unop 2))
        ((ContinuousMap.id S).prodMap (zoneChainMap c (g.unop 2))) fun _ ↦ rfl).app _
  map_id K := by
    have h : (labelModel (chainPlane S c (K.unop 2))).diagram.map
        (𝟙 (op fun i : Fin (2 + 0) ↦ K.unop i.castSucc)) = 𝟙 _ :=
      (labelModel (chainPlane S c (K.unop 2))).diagram.map_id _
    refine (congrArg (· ≫ _) h).trans ?_
    rw [Category.id_comp]
    ext L v : 4
    exact Subtype.ext (funext fun s ↦ TangMember.ext rfl (funext fun e ↦ Option.map_id_apply))
  map_comp {K K' K''} g h := by
    let f := fun {Z Z' : SimplexCategory} (a : Z' ⟶ Z) ↦ mapPointModel
      (π := chainPlane S c Z') (π' := chainPlane S c Z)
      ((ContinuousMap.id S).prodMap (zoneChainMap c a)) fun _ ↦ rfl
    let d := fun {Z : SimplexCategory} {A B : Fin (2 + 0) → SimplexCategory} (a : B ⟶ A) ↦
      (labelModel (chainPlane S c Z)).diagram.map a.op
    have e₁ := (labelModel (chainPlane S c (K.unop 2))).diagram.map_comp
      (Quiver.Hom.op fun i ↦ g.unop i.castSucc :
        (op fun i : Fin (2 + 0) ↦ K.unop i.castSucc) ⟶ op fun i ↦ K'.unop i.castSucc)
      (Quiver.Hom.op fun i ↦ h.unop i.castSucc :
        (op fun i : Fin (2 + 0) ↦ K'.unop i.castSucc) ⟶ op fun i ↦ K''.unop i.castSucc)
    have e₂ := (f (g.unop 2)).naturality
      (Quiver.Hom.op fun i ↦ h.unop i.castSucc :
        (op fun i : Fin (2 + 0) ↦ K'.unop i.castSucc) ⟶ op fun i ↦ K''.unop i.castSucc)
    refine (congrArg (· ≫ _) e₁).trans ?_
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (congrArg (· ≫ (f (h.unop 2)).app _) e₂ |>.trans (Category.assoc _ _ _))
    rw [Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    ext L v : 4
    refine Subtype.ext (funext fun s ↦ TangMember.ext rfl (funext fun e ↦ ?_))
    change ((v.1 s).label e).map _ = (((v.1 s).label e).map _).map _
    rw [Option.map_map]
    rfl

/-- An image of a configuration selects intervals and entries of chains. -/
theorem chainColoured_map_apply {S : Type} [TopologicalSpace S] {c : ℕ}
    {K K' : (Fin (2 + 1) → SimplexCategory)ᵒᵖ} (g : K ⟶ K') {L : SimplexCategoryᵒᵖ}
    (v : ((chainColoured S c).obj K).obj L) (s : Canon.TopologicalSimplex L.unop.len) :
    (((chainColoured S c).map g).app L v).1 s =
      TangleGeneral.Labels.mapPoint (π := chainPlane S c (K'.unop 2))
        ((ContinuousMap.id S).prodMap (zoneChainMap c (g.unop 2))) (fun _ ↦ rfl)
        ((labelModel (chainPlane S c (K.unop 2))).select
          (fun i : Fin (2 + 0) ↦ (g.unop i.castSucc).toOrderHom) (v.1 s)) :=
  rfl

end HigherFusion.Bead

end
