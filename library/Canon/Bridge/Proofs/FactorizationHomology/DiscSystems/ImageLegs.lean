/-
Cocones of restricted and transported functors on disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Transport

/-!
# Cocones of restrictions and transports

A cocone with an action of paths over the image of an object restricts along a continuous functor,
and one with legs at the values gives one with legs at isomorphic values.

## Main definitions

* `DiskFunctor.PathCocone.comap`: the restricted cocone.
* `DiskFunctor.PathCocone.conj`: the transported cocone.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.PathCocone

universe w vC uC vC' uC' vE uE

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {C' : Type uC'} [Category.{vC'} C']
  [∀ X Y : C', TopologicalSpace (X ⟶ Y)] {hC' : ContinuousComp C'} {P' : C' → Prop}
  {E : Type uE} [Category.{vE} E]

section Comap

variable {G : DiskFunctor.{w, w + 1} hC' P'} (Φ : C ⥤ C')
  (hΦ : ∀ X Y : C, Continuous fun f : X ⟶ Y => Φ.map f) (hP : ∀ X, P X → P' (Φ.obj X)) {M : C}

/-- The legs at the images of the maps to an object. -/
def comapCocone (H : G.SliceCocone (Φ.obj M) E) :
    (G.comap (hC := hC) Φ hΦ hP).SliceCocone M E where
  leg X f := H.leg (comapObj Φ hP X) (Φ.map f)
  cell {X Y} a f' f w := H.cell (D := comapObj Φ hP X) (D' := comapObj Φ hP Y) (Φ.map a) (Φ.map f')
    (Φ.map f) ((Φ.map_comp a f').symm.trans (congrArg Φ.map w))
  cell_comp {X Y Z} a b c f'' f' f hc h' h h'' x :=
    H.cell_comp (D := comapObj Φ hP X) (D' := comapObj Φ hP Y) (D'' := comapObj Φ hP Z) (Φ.map a)
      (Φ.map b) (Φ.map c) (Φ.map f'') (Φ.map f') (Φ.map f)
      ((Φ.map_comp a b).symm.trans (congrArg Φ.map hc))
      ((Φ.map_comp b f'').symm.trans (congrArg Φ.map h'))
      ((Φ.map_comp a f').symm.trans (congrArg Φ.map h))
      ((Φ.map_comp c f'').symm.trans (congrArg Φ.map h'')) x

/-- A cocone restricted along a continuous functor. -/
def comap (H : G.PathCocone (Φ.obj M) E) : (G.comap (hC := hC) Φ hΦ hP).PathCocone M E where
  cocone := comapCocone Φ hΦ hP H.cocone
  action :=
    { move := fun X {f g} γ => H.action.move (comapObj Φ hP X) (γ.map (hΦ X.1 M))
      move_congr := fun X {f g γ γ'} h =>
        H.action.move_congr (comapObj Φ hP X) (h.map ⟨fun f => Φ.map f, hΦ X.1 M⟩)
      move_refl := fun X f =>
        (congrArg (H.action.move (comapObj Φ hP X)) (Path.ext rfl)).trans (H.action.move_refl _ _)
      move_trans := fun X {f g h} γ γ' =>
        (congrArg (H.action.move (comapObj Φ hP X)) (Path.map_trans γ γ' (hΦ X.1 M))).trans
          (H.action.move_trans _ _ _)
      move_postcomp := fun {X D a a'} α f {h h'} w w' => by
        have hw := (Φ.map_comp a f).symm.trans (congrArg Φ.map w)
        have hw' := (Φ.map_comp a' f).symm.trans (congrArg Φ.map w')
        refine (congrArg _ (Path.ext (funext fun t => ?_))).trans
          (H.action.move_postcomp (X := comapObj Φ hP X) (D := comapObj Φ hP D)
            (α.map (hΦ X.1 D.1)) (Φ.map f) hw hw')
        exact Φ.map_comp (α t) f
      move_precomp := fun {X D} a {f f'} γ {h h'} w w' => by
        have hw := (Φ.map_comp a f).symm.trans (congrArg Φ.map w)
        have hw' := (Φ.map_comp a f').symm.trans (congrArg Φ.map w')
        refine (congrArg _ (Path.ext (funext fun t => ?_))).trans
          (H.action.move_precomp (X := comapObj Φ hP X) (D := comapObj Φ hP D) (Φ.map a)
            (γ.map (hΦ D.1 M)) hw hw')
        exact Φ.map_comp a (γ t) }

end Comap

section Conj

variable {F : DiskFunctor.{w, w + 1} hC P} (V : {X : C // P X} → Cat.{w, w + 1})
  (i : ∀ X, V X ⥤ F.obj X) (e : ∀ X, F.obj X ⥤ V X) (hie : ∀ X, i X ⋙ e X = 𝟭 (V X))
  (hei : ∀ X, e X ⋙ i X = 𝟭 (F.obj X)) {M : C}

theorem app_eqToIso {A B : Type*} [Category A] [Category B] {G G' : A ⥤ B} (h : G = G') (x : A) :
    (eqToIso h).hom.app x = eqToHom (congrArg (fun G => G.obj x) h) := by
  subst h
  rfl

theorem inv_app_eqToIso {A B : Type*} [Category A] [Category B] {G G' : A ⥤ B} (h : G = G')
    (x : A) : (eqToIso h).inv.app x = eqToHom (congrArg (fun G => G.obj x) h).symm := by
  subst h
  rfl

theorem map_map_map_comp_eqToHom {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B]
    {D : Type*} [Category D] {i : A ⥤ B} {e : B ⥤ A} (h : e ⋙ i = 𝟭 B) (G : B ⥤ D) {y z : B}
    (m : y ⟶ z) {u : A} (q : e.obj z = u) :
    G.map (i.map (e.map m ≫ eqToHom q)) = eqToHom (congrArg G.obj (obj_of_comp_eq_id h y)) ≫
      G.map m ≫ eqToHom (by rw [← q, obj_of_comp_eq_id h z]) := by
  subst q
  simp [map_of_comp_eq_id h, eqToHom_map]

/-- The comparison of the legs at isomorphic values. -/
def conjCell (H : F.SliceCocone M E) {X Y : {X : C // P X}} (a : X.1 ⟶ Y.1) (f' : Y.1 ⟶ M)
    (f : X.1 ⟶ M) (w : a ≫ f' = f) :
    i X ⋙ H.leg X f ≅ ((i X ⋙ (F.map X Y).obj ⟨a⟩) ⋙ e Y) ⋙ i Y ⋙ H.leg Y f' :=
  Functor.isoWhiskerLeft (i X) (H.cell a f' f w) ≪≫
    eqToIso (congrArg (fun Φ => (i X ⋙ (F.map X Y).obj ⟨a⟩) ⋙ Φ ⋙ H.leg Y f') (hei Y).symm)

theorem conjCell_hom_app (H : F.SliceCocone M E) {X Y : {X : C // P X}} (a : X.1 ⟶ Y.1)
    (f' : Y.1 ⟶ M) (f : X.1 ⟶ M) (w : a ≫ f' = f) (x : V X) :
    (conjCell V i e hei H a f' f w).hom.app x = (H.cell a f' f w).hom.app ((i X).obj x) ≫
      eqToHom (congrArg (H.leg Y f').obj
        (obj_of_comp_eq_id (hei Y) (((F.map X Y).obj ⟨a⟩).obj ((i X).obj x))).symm) :=
  congrArg (_ ≫ ·) (app_eqToIso _ x)

theorem conjCell_inv_app (H : F.SliceCocone M E) {X Y : {X : C // P X}} (a : X.1 ⟶ Y.1)
    (f' : Y.1 ⟶ M) (f : X.1 ⟶ M) (w : a ≫ f' = f) (x : V X) :
    (conjCell V i e hei H a f' f w).inv.app x = eqToHom (congrArg (H.leg Y f').obj
        (obj_of_comp_eq_id (hei Y) (((F.map X Y).obj ⟨a⟩).obj ((i X).obj x)))) ≫
      (H.cell a f' f w).inv.app ((i X).obj x) :=
  congrArg (· ≫ _) (inv_app_eqToIso _ x)

include hie in
/-- The comparisons of composite factorisations at isomorphic values. -/
theorem conjCell_comp (H : F.SliceCocone M E) {X Y Z : {X : C // P X}} (a : X.1 ⟶ Y.1)
    (b : Y.1 ⟶ Z.1) (c : X.1 ⟶ Z.1) (f'' : Z.1 ⟶ M) (f' : Y.1 ⟶ M) (f : X.1 ⟶ M) (hc : a ≫ b = c)
    (h' : b ≫ f'' = f') (h : a ≫ f' = f) (h'' : c ≫ f'' = f) (x : V X) :
    (conjCell V i e hei H a f' f h).hom.app x ≫ (conjCell V i e hei H b f'' f' h').hom.app
        ((e Y).obj (((F.map X Y).obj ⟨a⟩).obj ((i X).obj x))) =
      (conjCell V i e hei H c f'' f h'').hom.app x ≫ (H.leg Z f'').map ((i Z).map
        ((((F.conj V i e hie hei).mapComp a b c hc).hom.app x))) := by
  have key := H.cell_comp a b c f'' f' f hc h' h h'' ((i X).obj x)
  have hm : ((F.conj V i e hie hei).mapComp a b c hc).hom.app x =
      (e Z).map ((F.mapComp a b c hc).hom.app ((i X).obj x)) ≫
        eqToHom (congrArg (fun z => (e Z).obj (((F.map Y Z).obj ⟨b⟩).obj z))
          (obj_of_comp_eq_id (hei Y) (((F.map X Y).obj ⟨a⟩).obj ((i X).obj x))).symm) :=
    congrArg (_ ≫ ·) (app_eqToIso _ x)
  rw [hm, conjCell_hom_app, conjCell_hom_app, conjCell_hom_app]
  erw [map_map_map_comp_eqToHom (hei Z) (H.leg Z f'')]
  simp [app_of_eq (H.cell b f'' f' h').hom
    (obj_of_comp_eq_id (hei Y) (((F.map X Y).obj ⟨a⟩).obj ((i X).obj x))), reassoc_of% key]
  rfl

/-- The legs at isomorphic values. -/
def conjCocone (H : F.SliceCocone M E) : (F.conj V i e hie hei).SliceCocone M E where
  leg X f := i X ⋙ H.leg X f
  cell a f' f w := conjCell V i e hei H a f' f w
  cell_comp a b c f'' f' f hc h' h h'' x :=
    conjCell_comp V i e hie hei H a b c f'' f' f hc h' h h'' x

/-- A cocone carried to isomorphic values. -/
def conj (H : F.PathCocone M E) : (F.conj V i e hie hei).PathCocone M E where
  cocone := conjCocone V i e hie hei H.cocone
  action :=
    { move := fun X {f g} γ => Functor.whiskerLeft (i X) (H.action.move X γ)
      move_congr := fun X {f g γ γ'} h =>
        congrArg (Functor.whiskerLeft (i X)) (H.action.move_congr X h)
      move_refl := fun X f =>
        (congrArg (Functor.whiskerLeft (i X)) (H.action.move_refl X f)).trans
          (Functor.whiskerLeft_id _)
      move_trans := fun X {f g h} γ γ' =>
        (congrArg (Functor.whiskerLeft (i X)) (H.action.move_trans X γ γ')).trans
          (Functor.whiskerLeft_comp _ _ _)
      move_postcomp := fun {X D a a'} α f {h h'} w w' => by
        ext x
        refine (NatTrans.congr_app (H.action.move_postcomp α f w w') ((i X).obj x)).trans ?_
        rw [SliceCocone.act_app]
        change _ = (conjCell V i e hei H.cocone a f h w).hom.app x ≫ (H.cocone.leg D f).map
            ((i D).map ((e D).map (((F.map X D).map (X := ⟨a⟩) (Y := ⟨a'⟩)
              (Path.Homotopic.Quotient.mk α)).app ((i X).obj x)))) ≫
            (conjCell V i e hei H.cocone a' f h' w').inv.app x
        simp [conjCell_hom_app, conjCell_inv_app, map_of_comp_eq_id (hei D), eqToHom_map]
      move_precomp := fun {X D} a {f f'} γ {h h'} w w' => by
        ext x
        refine (NatTrans.congr_app (H.action.move_precomp a γ w w') ((i X).obj x)).trans ?_
        change (H.cocone.cell a f h w).hom.app ((i X).obj x) ≫
            (H.action.move D γ).app (((F.map X D).obj ⟨a⟩).obj ((i X).obj x)) ≫
              (H.cocone.cell a f' h' w').inv.app ((i X).obj x) =
          (conjCell V i e hei H.cocone a f h w).hom.app x ≫ (H.action.move D γ).app
              ((i D).obj ((e D).obj (((F.map X D).obj ⟨a⟩).obj ((i X).obj x)))) ≫
            (conjCell V i e hei H.cocone a f' h' w').inv.app x
        simp [conjCell_hom_app, conjCell_inv_app, app_of_eq (H.action.move D γ)
          (obj_of_comp_eq_id (hei D) (((F.map X D).obj ⟨a⟩).obj ((i X).obj x)))] }

end Conj

end FactorizationHomology.Bridge.DiskFunctor.PathCocone

end
