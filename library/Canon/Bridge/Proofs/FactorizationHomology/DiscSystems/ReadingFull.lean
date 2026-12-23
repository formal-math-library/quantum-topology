/-
Isomorphisms of cocones on disks are the morphisms of the cocones read on a round model.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ReadingLegs
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Values

/-!
# Reading is fully faithful

When maps of planes straighten to round ones along tame paths, every object is a disjoint union of
planes and there are enough shrinks, a morphism of the cocones read on a round model comes from
exactly one isomorphism of the cocones on disks.

## Main definitions

* `PlaneProducts.planeIso`: the isomorphism of legs at any map of planes.
* `PlaneProducts.objIso`: the isomorphism of legs at any map of an object.
* `PlaneProducts.coconeIso`: the isomorphism of cocones on disks.

## Main results

* `PlaneProducts.bijective_coconeHom`.
-/

open CategoryTheory Limits MonoidalCategory Canon
open FactorizationHomology.Bridge.DiskFunctor
open PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

universe w vC uC uY

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P} {D : PlaneModel P} {A : Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {L : F.LinearStructure k} {Q : PlaneProducts F D A.carrier}
  {E : PresentableLinearCategory.{w, w, w + 1} k} {M : C}
  {R : RoundModel.{vC, uC, uY} D M} {hQ : Q.IsUniversal L} {hl : Q.Laws}
  {tame : ∀ r (f g : (D.obj r).1 ⟶ M), Path f g → Prop}
  {tamePlanes : ∀ s r (a b : (D.obj s).1 ⟶ (D.obj r).1), Path a b → Prop}
  {G G' : F.PathCocone M E.carrier} {hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f)}
  {hG' : ∀ X f, L.IsLinearLeg (G'.cocone.leg X f)}

namespace PlaneProducts

/-- An isomorphism of cocones is determined by the morphism read on the round model. -/
theorem injective_coconeHom (hS : R.Straightening hC tame tamePlanes)
    (hcov : ∀ X : {D : C // P D}, ∃ n, Nonempty ((D.obj n).1 ≅ X.1)) :
    Function.Injective
      fun m : G ≅ G' => coconeHom R hQ hl (hG := hG) (hG' := hG') m := by
  intro m m' h
  have hround : ∀ r (y : R.system.Y r),
      m.hom.hom.app (D.obj r) (R.map r y) = m'.hom.hom.app (D.obj r) (R.map r y) := fun r y =>
    hQ.hom_ext (hG _ _) (hG' _ _) fun X => congrArg
      (fun u : cocone R hQ hl G hG ⟶ cocone R hQ hl G' hG' => ((u.iso r).hom.app ⟨y⟩).app X) h
  have hplane : ∀ r (g : (D.obj r).1 ⟶ M),
      m.hom.hom.app (D.obj r) g = m'.hom.hom.app (D.obj r) g := fun r g => by
    obtain ⟨y, γ, -⟩ := hS.exists_tame g
    rw [← cancel_mono (G'.moveIso (D.obj r) γ).hom]
    exact (m.hom.move_comm (D.obj r) γ).symm.trans
      ((congrArg (G.action.move (D.obj r) γ ≫ ·) (hround r y)).trans
        (m'.hom.move_comm (D.obj r) γ))
  refine Iso.ext (PathCocone.hom_ext fun X g => ?_)
  obtain ⟨n, ⟨ι⟩⟩ := hcov X
  rw [← cancel_mono (G'.cocone.cell ι.inv (ι.hom ≫ g) g (ι.inv_hom_id_assoc g)).hom,
    m.hom.hom.comm ι.inv (ι.hom ≫ g) g (ι.inv_hom_id_assoc g),
    m'.hom.hom.comm ι.inv (ι.hom ≫ g) g (ι.inv_hom_id_assoc g), hplane n _]

section Surjective

variable (f : cocone R hQ hl G hG ⟶ cocone R hQ hl G' hG')
  (hS : R.Straightening hC tame tamePlanes)

include hS in
/-- The isomorphisms at round maps commute with tame paths between round maps. -/
theorem roundIso_tame {r : ℕ} {y y' : R.system.Y r} (γ : Path (R.map r y) (R.map r y'))
    (hγ : tame r _ _ γ) :
    G.action.move (D.obj r) γ ≫ (roundIso f y').hom =
      (roundIso f y).hom ≫ G'.action.move (D.obj r) γ := by
  obtain ⟨δ, hδ⟩ := hS.exists_lift γ hγ
  rw [G.action.move_congr _ hδ, G'.action.move_congr _ hδ]
  exact roundIso_move f δ

/-- The isomorphism of legs at a map of planes, moved from a round one. -/
def planeIso {r : ℕ} (g : (D.obj r).1 ⟶ M) :
    G.cocone.leg (D.obj r) g ≅ G'.cocone.leg (D.obj r) g :=
  G.moveIso _ (hS.exists_tame g).choose_spec.choose ≪≫ roundIso f (hS.exists_tame g).choose ≪≫
    (G'.moveIso _ (hS.exists_tame g).choose_spec.choose).symm

/-- The isomorphism at a map of planes along any tame path to a round one. -/
theorem planeIso_spec {r : ℕ} {g : (D.obj r).1 ⟶ M} {y : R.system.Y r}
    (γ : Path g (R.map r y)) (hγ : tame r _ _ γ) :
    G.action.move (D.obj r) γ ≫ (roundIso f y).hom =
      (planeIso f hS g).hom ≫ G'.action.move (D.obj r) γ := by
  let γ₀ := (hS.exists_tame g).choose_spec.choose
  have h := roundIso_tame f hS (γ₀.symm.trans γ)
    (hS.trans (hS.symm (hS.exists_tame g).choose_spec.choose_spec) hγ)
  rw [G.action.move_trans, G'.action.move_trans, Category.assoc] at h
  rw [← cancel_epi (G.moveIso (D.obj r) γ₀).inv, planeIso, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact h

theorem planeIso_round {r : ℕ} (y : R.system.Y r) :
    planeIso f hS (R.map r y) = roundIso f y := by
  have h := planeIso_spec f hS (Path.refl (R.map r y)) (hS.refl _)
  rw [G.action.move_refl, G'.action.move_refl, Category.id_comp, Category.comp_id] at h
  exact Iso.ext h.symm

/-- The isomorphisms at maps of planes are compatible with composition. -/
theorem planeIso_comp {s r : ℕ} (a : (D.obj s).1 ⟶ (D.obj r).1) {g : (D.obj r).1 ⟶ M}
    {h : (D.obj s).1 ⟶ M} (w : a ≫ g = h) :
    planeIso f hS h = SliceCocone.crossPush G.cocone G'.cocone a (planeIso f hS g) w := by
  obtain ⟨y, γ, hγ⟩ := hS.exists_tame g
  obtain ⟨c, α, hα⟩ := hS.exists_tamePlanes a
  let β := pathPrecomp hC a γ w rfl
  let β' := pathPostcomp hC α (R.map r y) rfl (R.map_pre c y).symm
  have hspec := planeIso_spec f hS (β.trans β')
    (hS.trans (hS.precomp a w rfl hγ) (hS.postcomp (R.map r y) rfl (R.map_pre c y).symm hα))
  refine Iso.ext ?_
  rw [← cancel_mono (G'.moveIso (D.obj s) (β.trans β')).hom]
  refine hspec.symm.trans ?_
  change G.action.move (D.obj s) (β.trans β') ≫ _ = _ ≫ G'.action.move (D.obj s) (β.trans β')
  rw [G.action.move_trans, G'.action.move_trans, G.action.move_precomp,
    G.action.move_postcomp, G'.action.move_precomp, G'.action.move_postcomp, Category.assoc,
    roundIso_pre f c y,
    SliceCocone.act_crossPush G.cocone G'.cocone α (roundIso f y) rfl (R.map_pre c y).symm,
    ← Category.assoc,
    SliceCocone.push_crossPush G.cocone G'.cocone a (planeIso_spec f hS γ hγ) w rfl,
    Category.assoc]

variable (hcov : ∀ X : {D : C // P D}, ∃ n, Nonempty ((D.obj n).1 ≅ X.1))

/-- The number of planes of an object. -/
def planeCount (X : {D : C // P D}) : ℕ :=
  (hcov X).choose

/-- The planes of an object. -/
def planesOf (X : {D : C // P D}) : (D.obj (planeCount hcov X)).1 ≅ X.1 :=
  (hcov X).choose_spec.some

/-- The isomorphism of legs at a map of an object. -/
def objIso (X : {D : C // P D}) (g : X.1 ⟶ M) : G.cocone.leg X g ≅ G'.cocone.leg X g :=
  SliceCocone.crossPush G.cocone G'.cocone (planesOf hcov X).inv
    (planeIso f hS ((planesOf hcov X).hom ≫ g)) ((planesOf hcov X).inv_hom_id_assoc g)

/-- The isomorphisms at maps of objects are compatible with composition. -/
theorem objIso_comp {X X' : {D : C // P D}} (a : X.1 ⟶ X'.1) {g' : X'.1 ⟶ M} {g : X.1 ⟶ M}
    (w : a ≫ g' = g) :
    objIso f hS hcov X g =
      SliceCocone.crossPush G.cocone G'.cocone a (objIso f hS hcov X' g') w := by
  let ι := planesOf hcov X
  let ι' := planesOf hcov X'
  have hb : (ι.hom ≫ a ≫ ι'.inv) ≫ ι'.hom ≫ g' = ι.hom ≫ g := by
    simp [w]
  have hp : (a ≫ ι'.inv) ≫ ι'.hom ≫ g' = g := by simp [w]
  rw [objIso, objIso, planeIso_comp f hS (ι.hom ≫ a ≫ ι'.inv) hb,
    SliceCocone.crossPush_comp G.cocone G'.cocone ι.inv (ι.hom ≫ a ≫ ι'.inv) (a ≫ ι'.inv)
      (ι.inv_hom_id_assoc _) (planeIso f hS _) hb (ι.inv_hom_id_assoc g) hp,
    SliceCocone.crossPush_comp G.cocone G'.cocone a ι'.inv (a ≫ ι'.inv) rfl
      (planeIso f hS _) (ι'.inv_hom_id_assoc g') w hp]

theorem objIso_round {r : ℕ} (y : R.system.Y r) :
    objIso f hS hcov (D.obj r) (R.map r y) = roundIso f y :=
  (planeIso_comp f hS _ _).symm.trans (planeIso_round f hS y)

/-- The isomorphism of cocones on disks of a morphism read on the round model. -/
def coconeIso (S : F.ShrinkSystem M) : G ≅ G' :=
  let comm : ∀ {X X' : {D : C // P D}} (a : X.1 ⟶ X'.1) (g' : X'.1 ⟶ M) (g : X.1 ⟶ M)
      (w : a ≫ g' = g), (objIso f hS hcov X g).hom ≫ (G'.cocone.cell a g' g w).hom =
        (G.cocone.cell a g' g w).hom ≫
          Functor.whiskerLeft ((F.map X X').obj ⟨a⟩) (objIso f hS hcov X' g').hom :=
    fun a g' g w => by
      rw [objIso_comp f hS hcov a w]
      exact SliceCocone.crossPush_comm G.cocone G'.cocone a _ w
  PathCocone.isoMk (objIso f hS hcov) comm fun X {_ _} γ =>
    S.move_comp_app (G := G.cocone) (G' := G'.cocone)
      ⟨fun X g => (objIso f hS hcov X g).hom, comm⟩ G.action G'.action X γ

theorem coconeHom_coconeIso (S : F.ShrinkSystem M) :
    coconeHom R hQ hl (hG := hG) (hG' := hG') (coconeIso f hS hcov S) = f := by
  refine DiscSystem.Cocone.Hom.ext (funext fun r => Iso.ext (NatTrans.ext (funext fun y =>
    NatTrans.ext (funext fun X => ?_))))
  change (objIso f hS hcov (D.obj r) (R.map r y.as)).hom.app ((Q.mult r).obj X) = _
  rw [objIso_round f hS hcov y.as, roundIso_app f y.as X]

end Surjective

/-- A morphism of the read cocones comes from exactly one isomorphism of cocones on disks. -/
theorem bijective_coconeHom (hS : R.Straightening hC tame tamePlanes) (S : F.ShrinkSystem M)
    (hcov : ∀ X : {D : C // P D}, ∃ n, Nonempty ((D.obj n).1 ≅ X.1)) :
    Function.Bijective
      fun m : G ≅ G' => coconeHom R hQ hl (hG := hG) (hG' := hG') m :=
  ⟨injective_coconeHom hS hcov, fun f => ⟨coconeIso f hS hcov S,
    coconeHom_coconeIso f hS hcov S⟩⟩

end PlaneProducts

end FactorizationHomology.Bridge

end
