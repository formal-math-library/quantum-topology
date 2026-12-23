/-
Isomorphisms of legs of two cocones, moved along morphisms and paths.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone

/-!
# Isomorphisms between the legs of two cocones

An isomorphism of the legs of two cocones at a map to `M` gives one at every map which factors
through it.

## Main definitions

* `DiskFunctor.SliceCocone.crossPush`: the isomorphism at a composite.

## Main results

* `DiskFunctor.SliceCocone.crossPush_comp`: pushing twice is pushing along the composite.
* `DiskFunctor.SliceCocone.act_crossPush`, `push_crossPush`: compatibility with paths.
* `DiskFunctor.SliceCocone.cell_of_eq_id`: the comparison at an identity.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.SliceCocone

universe vE uE v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {M : C}
  {E : Type uE} [Category.{vE} E] (G G' : F.SliceCocone M E)

/-- An isomorphism of legs composed with a morphism. -/
def crossPush {X D : {D : C // P D}} (a : X.1 ⟶ D.1) {f : D.1 ⟶ M} (θ : G.leg D f ≅ G'.leg D f)
    {h : X.1 ⟶ M} (w : a ≫ f = h) : G.leg X h ≅ G'.leg X h :=
  G.cell a f h w ≪≫ Functor.isoWhiskerLeft ((F.map X D).obj ⟨a⟩) θ ≪≫ (G'.cell a f h w).symm

theorem crossPush_app {X D : {D : C // P D}} (a : X.1 ⟶ D.1) {f : D.1 ⟶ M}
    (θ : G.leg D f ≅ G'.leg D f) {h : X.1 ⟶ M} (w : a ≫ f = h) (x : F.obj X) :
    (crossPush G G' a θ w).hom.app x = (G.cell a f h w).hom.app x ≫
      θ.hom.app (((F.map X D).obj ⟨a⟩).obj x) ≫ (G'.cell a f h w).inv.app x :=
  rfl

theorem crossPush_comm {X D : {D : C // P D}} (a : X.1 ⟶ D.1) {f : D.1 ⟶ M}
    (θ : G.leg D f ≅ G'.leg D f) {h : X.1 ⟶ M} (w : a ≫ f = h) :
    (crossPush G G' a θ w).hom ≫ (G'.cell a f h w).hom =
      (G.cell a f h w).hom ≫ Functor.whiskerLeft ((F.map X D).obj ⟨a⟩) θ.hom := by
  simp [crossPush]

/-- Pushing along two morphisms in turn is pushing along their composite. -/
theorem crossPush_comp {Y X D : {D : C // P D}} (q : Y.1 ⟶ X.1) (r : X.1 ⟶ D.1) (p : Y.1 ⟶ D.1)
    (hp : q ≫ r = p) {f : D.1 ⟶ M} (θ : G.leg D f ≅ G'.leg D f) {h : X.1 ⟶ M} (w : r ≫ f = h)
    {g : Y.1 ⟶ M} (v : q ≫ h = g) (u₀ : p ≫ f = g) :
    crossPush G G' q (crossPush G G' r θ w) v = crossPush G G' p θ u₀ := by
  ext y
  simp only [crossPush_app, Category.assoc]
  rw [G'.cell_comp_inv q r p f h g hp w v u₀ y, G.cell_comp_assoc q r p f h g hp w v u₀ y,
    θ.hom.naturality_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  simp

/-- The comparison at an identity is the comparison of the functor of the identity. -/
theorem cell_of_eq_id {D : {D : C // P D}} {e : D.1 ⟶ D.1} (he : e = 𝟙 D.1) {f f' : D.1 ⟶ M}
    (hf : f' = f) (w : e ≫ f = f') (x : F.obj D) :
    (G.cell e f f' w).hom.app x = eqToHom (congrArg (fun u => (G.leg D u).obj x) hf) ≫
      (G.leg D f).map ((eqToIso (congrArg (fun a => (F.map D D).obj ⟨a⟩) he) ≪≫
        F.mapId D).inv.app x) := by
  subst he hf
  simp only [eqToHom_refl, Category.id_comp, eqToIso_refl, Iso.refl_trans]
  have h := G.cell_comp (𝟙 D.1) (𝟙 D.1) (𝟙 D.1) f' f' f' (Category.id_comp _) w w w x
  rw [cancel_epi] at h
  have hn := (G.cell (𝟙 D.1) f' f' w).hom.naturality ((F.mapId D).hom.app x)
  simp only [Functor.comp_map] at hn
  erw [h, ← Functor.map_comp, F.mapId_comp (𝟙 D.1) x, CategoryTheory.Functor.map_id] at hn
  rw [← cancel_epi ((G.leg D f').map ((F.mapId D).hom.app x)), ← Functor.map_comp,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  exact hn

/-- An isomorphism of legs pushed along an identity is itself. -/
theorem crossPush_eq_of_eq_id {D : {D : C // P D}} {e : D.1 ⟶ D.1} (he : e = 𝟙 D.1)
    {f f' : D.1 ⟶ M} (hf : f' = f) (w : e ≫ f = f') (θ : G.leg D f ≅ G'.leg D f)
    (θ' : G.leg D f' ≅ G'.leg D f') (h : HEq θ' θ) : crossPush G G' e θ w = θ' := by
  subst hf
  obtain rfl := eq_of_heq h
  ext x
  rw [crossPush_app, G.cell_of_eq_id he rfl w, eqToHom_refl, Category.id_comp, ← Category.assoc,
    θ'.hom.naturality, Category.assoc]
  refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
  rw [← cancel_mono ((G'.cell e f' f' w).hom.app x), Category.assoc, Iso.inv_hom_id_app,
    G'.cell_of_eq_id he rfl w]
  simp

/-- The action of a path commutes with pushing along its ends. -/
theorem act_crossPush {X D : {D : C // P D}} {a a' : X.1 ⟶ D.1} (α : Path a a') {f : D.1 ⟶ M}
    (θ : G.leg D f ≅ G'.leg D f) {h h' : X.1 ⟶ M} (w : a ≫ f = h) (w' : a' ≫ f = h') :
    G.act α f w w' ≫ (crossPush G G' a' θ w').hom =
      (crossPush G G' a θ w).hom ≫ G'.act α f w w' := by
  ext x
  simp only [NatTrans.comp_app, act_app, crossPush_app, Category.assoc]
  erw [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc, θ.hom.naturality_assoc]

/-- Pushing preserves commuting squares. -/
theorem push_crossPush {X D : {D : C // P D}} (r : X.1 ⟶ D.1) {f f' : D.1 ⟶ M}
    {φ : G.leg D f ⟶ G.leg D f'} {φ' : G'.leg D f ⟶ G'.leg D f'} {θ : G.leg D f ≅ G'.leg D f}
    {θ' : G.leg D f' ≅ G'.leg D f'} (hsq : φ ≫ θ'.hom = θ.hom ≫ φ') {h h' : X.1 ⟶ M}
    (w : r ≫ f = h) (w' : r ≫ f' = h') :
    G.push r φ w w' ≫ (crossPush G G' r θ' w').hom =
      (crossPush G G' r θ w).hom ≫ G'.push r φ' w w' := by
  simp only [push, crossPush, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.whiskerLeft_comp_assoc, hsq, Functor.whiskerLeft_comp_assoc]

end FactorizationHomology.Bridge.DiskFunctor.SliceCocone

end
