/-
Cocones pulled along fillings with a parameter.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone

/-!
# Cocones along fillings

Let an object of the value of one functor on disks at `D` and an object of a category `E` give an
object of the value of another at `D`, naturally in morphisms and their paths. A cocone for the
second, with vertex `E'`, then gives one for the first with vertex `E ⥤ E'`.

* `DiskFunctor.Filling`: the fillings.
* `DiskFunctor.Filling.pull`: the pulled cocone.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe vE uE vE' uE' v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (F G : DiskFunctor.{v, u} hC P)
  (E : Type uE) [Category.{vE} E]

/-- Objects of the values of one functor on disks filled by those of a category to objects of the
values of another. -/
structure Filling where
  /-- The filling. -/
  fill : ∀ D, F.obj D ⥤ E ⥤ G.obj D
  /-- The comparison at a morphism. -/
  square : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1),
    fill D ⋙ (Functor.whiskeringRight E _ _).obj ((G.map D D').obj ⟨a⟩) ≅
      (F.map D D').obj ⟨a⟩ ⋙ fill D'
  square_comp : ∀ {D D' D'' : {D : C // P D}} (a : D.1 ⟶ D'.1) (b : D'.1 ⟶ D''.1)
    (c : D.1 ⟶ D''.1) (hc : a ≫ b = c) (x : F.obj D) (e : E),
    (G.mapComp a b c hc).hom.app (((fill D).obj x).obj e) ≫
        ((G.map D' D'').obj ⟨b⟩).map (((square a).hom.app x).app e) ≫
          ((square b).hom.app (((F.map D D').obj ⟨a⟩).obj x)).app e =
      ((square c).hom.app x).app e ≫ ((fill D'').map ((F.mapComp a b c hc).hom.app x)).app e
  square_path : ∀ {D D' : {D : C // P D}} {a a' : D.1 ⟶ D'.1} (α : Path a a') (x : F.obj D)
    (e : E),
    ((G.map D D').map (X := ⟨a⟩) (Y := ⟨a'⟩) (Path.Homotopic.Quotient.mk α)).app
          (((fill D).obj x).obj e) ≫ ((square a').hom.app x).app e =
      ((square a).hom.app x).app e ≫ ((fill D').map
        (((F.map D D').map (X := ⟨a⟩) (Y := ⟨a'⟩) (Path.Homotopic.Quotient.mk α)).app x)).app e

namespace Filling

attribute [reassoc] square_comp square_path

variable {F G E} (T : Filling F G E) {M : C} {E' : Type uE'} [Category.{vE'} E']

/-- The pulled cocone on strict factorisations. -/
def pullCocone (K : G.SliceCocone M E') : F.SliceCocone M (E ⥤ E') where
  leg D f := T.fill D ⋙ (Functor.whiskeringRight E _ _).obj (K.leg D f)
  cell {D D'} a f' f w :=
    Functor.isoWhiskerLeft (T.fill D)
        ((Functor.whiskeringRight E _ _).mapIso (K.cell a f' f w)) ≪≫
      Functor.isoWhiskerRight (T.square a) ((Functor.whiskeringRight E _ _).obj (K.leg D' f'))
  cell_comp {D D' D''} a b c f'' f' f hc h' h h'' x := by
    ext e
    simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.mapIso_hom, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.whiskeringRight_map_app_app,
      Functor.whiskeringRight_obj_map, Functor.comp_map, Category.assoc]
    erw [(K.cell b f'' f' h').hom.naturality_assoc]
    rw [K.cell_comp_assoc a b c f'' f' f hc h' h h'']
    refine congrArg (_ ≫ ·) ?_
    refine (congrArg (_ ≫ ·) ((K.leg D'' f'').map_comp _ _).symm).trans
      (((K.leg D'' f'').map_comp _ _).symm.trans ?_)
    exact (congrArg (K.leg D'' f'').map (T.square_comp a b c hc x e)).trans
      ((K.leg D'' f'').map_comp _ _)

theorem pullCocone_cell_app (K : G.SliceCocone M E') {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1)
    (f' : D'.1 ⟶ M) (f : D.1 ⟶ M) (w : a ≫ f' = f) (x : F.obj D) (e : E) :
    (((T.pullCocone K).cell a f' f w).hom.app x).app e =
      (K.cell a f' f w).hom.app (((T.fill D).obj x).obj e) ≫
        (K.leg D' f').map (((T.square a).hom.app x).app e) :=
  rfl

theorem pullCocone_cell_inv_app (K : G.SliceCocone M E') {D D' : {D : C // P D}}
    (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M) (w : a ≫ f' = f) (x : F.obj D) (e : E) :
    (((T.pullCocone K).cell a f' f w).inv.app x).app e =
      (K.leg D' f').map (((T.square a).inv.app x).app e) ≫
        (K.cell a f' f w).inv.app (((T.fill D).obj x).obj e) :=
  rfl

/-- The pulled cocone. -/
def pull (K : G.PathCocone M E') : F.PathCocone M (E ⥤ E') where
  cocone := T.pullCocone K.cocone
  action :=
    { move := fun D {f g} γ => Functor.whiskerLeft (T.fill D)
        ((Functor.whiskeringRight E _ _).map (K.action.move D γ))
      move_congr := fun D {f g γ γ'} h => by rw [K.action.move_congr D h]
      move_refl := fun D f => by
        rw [K.action.move_refl, CategoryTheory.Functor.map_id]
        rfl
      move_trans := fun D {f g h} γ γ' => by
        rw [K.action.move_trans, Functor.map_comp]
        rfl
      move_postcomp := fun {X D a a'} α f {h h'} w w' => by
        ext x e
        change (K.action.move X (pathPostcomp hC α f w w')).app (((T.fill X).obj x).obj e) = _
        rw [K.action.move_postcomp α f w w', SliceCocone.act_app, SliceCocone.act_app,
          NatTrans.comp_app, NatTrans.comp_app, pullCocone_cell_app, pullCocone_cell_inv_app]
        let L := K.cocone.leg D f
        change _ = (_ ≫ L.map _) ≫ L.map (((T.fill D).map
          (((F.map X D).map (X := ⟨a⟩) (Y := ⟨a'⟩) (Path.Homotopic.Quotient.mk α)).app x)).app e)
            ≫ L.map _ ≫ _
        simp only [Category.assoc]
        refine congrArg (_ ≫ ·) ?_
        rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← T.square_path α x e,
          Category.assoc, ← NatTrans.comp_app, Iso.hom_inv_id_app]
        erw [Category.comp_id]
      move_precomp := fun {X D} a {f f'} γ {h h'} w w' => by
        ext x e
        change (K.action.move X (pathPrecomp hC a γ w w')).app (((T.fill X).obj x).obj e) =
          (((T.pullCocone K.cocone).cell a f h w).hom.app x).app e ≫
            (K.action.move D γ).app (((T.fill D).obj (((F.map X D).obj ⟨a⟩).obj x)).obj e) ≫
              (((T.pullCocone K.cocone).cell a f' h' w').inv.app x).app e
        rw [K.action.move_precomp a γ w w', SliceCocone.push_app, pullCocone_cell_app,
          pullCocone_cell_inv_app]
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine congrArg (_ ≫ ·) ?_
        let φ := K.action.move D γ
        change φ.app _ ≫ _ = (K.cocone.leg D f).map _ ≫ φ.app _ ≫ (K.cocone.leg D f').map _ ≫ _
        rw [φ.naturality_assoc, ← Functor.map_comp_assoc, ← NatTrans.comp_app, Iso.hom_inv_id_app]
        erw [CategoryTheory.Functor.map_id, Category.id_comp] }

end Filling

end FactorizationHomology.Bridge.DiskFunctor

end
