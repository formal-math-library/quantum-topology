/-
The comparison of a functor on disks with its restriction carried along isomorphisms of the
values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Transport

/-!
# The comparison along a restriction and isomorphisms of the values

* `DiskFunctor.comapConjIso`: the functors of a morphism before and after restriction and
  transport, compared.
* `DiskFunctor.comapConjIso_id`, `DiskFunctor.comapConjIso_comp`: the comparisons are coherent.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe w vC uC vC' uC'

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop}

section Conj

variable (F : DiskFunctor.{w, w + 1} hC P)
  (V : {X : C // P X} → Cat.{w, w + 1}) (i : ∀ X, V X ⥤ F.obj X) (e : ∀ X, F.obj X ⥤ V X)
  (hie : ∀ X, i X ⋙ e X = 𝟭 (V X)) (hei : ∀ X, e X ⋙ i X = 𝟭 (F.obj X))

/-- The functor of a morphism and its transport, compared along the isomorphisms. -/
def conjIso {X Y : {X : C // P X}} (f : X.1 ⟶ Y.1) :
    (F.map X Y).obj ⟨f⟩ ⋙ e Y ≅ e X ⋙ ((F.conj V i e hie hei).map X Y).obj ⟨f⟩ :=
  eqToIso (show (F.map X Y).obj ⟨f⟩ ⋙ e Y = e X ⋙ ((i X ⋙ (F.map X Y).obj ⟨f⟩) ⋙ e Y) from
    congrArg (fun Φ => (Φ ⋙ (F.map X Y).obj ⟨f⟩) ⋙ e Y) (hei X).symm)

theorem conjIso_hom_app {X Y : {X : C // P X}} (f : X.1 ⟶ Y.1) (x : F.obj X) :
    (F.conjIso V i e hie hei f).hom.app x =
      eqToHom (congrArg (fun z => (e Y).obj (((F.map X Y).obj ⟨f⟩).obj z))
        (obj_of_comp_eq_id (hei X) x).symm) := by
  have aux : ∀ {A B : ↑(F.obj X) ⥤ ↑(V Y)} (h : A = B),
      (eqToIso h).hom.app x = eqToHom (congrArg (fun A => A.obj x) h) := by
    rintro A B rfl
    rfl
  exact aux _

theorem conjIso_id (X : {X : C // P X}) (x : F.obj X) :
    (F.conjIso V i e hie hei (𝟙 X.1)).hom.app x ≫
        ((F.conj V i e hie hei).mapId X).hom.app ((e X).obj x) =
      (e X).map ((F.mapId X).hom.app x) := by
  simp [conjIso_hom_app, conj, app_of_eq (F.mapId X).hom (obj_of_comp_eq_id (hei X) x),
    eqToHom_map]

theorem conjIso_comp {X Y Z : {X : C // P X}} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) (h : X.1 ⟶ Z.1)
    (w : f ≫ g = h) (x : F.obj X) :
    (e Z).map ((F.mapComp f g h w).hom.app x) ≫
        (F.conjIso V i e hie hei g).hom.app (((F.map X Y).obj ⟨f⟩).obj x) ≫
          (((F.conj V i e hie hei).map Y Z).obj ⟨g⟩).map
            ((F.conjIso V i e hie hei f).hom.app x) =
      (F.conjIso V i e hie hei h).hom.app x ≫
        ((F.conj V i e hie hei).mapComp f g h w).hom.app ((e X).obj x) := by
  simp [conjIso_hom_app, conj, app_of_eq (F.mapComp f g h w).hom (obj_of_comp_eq_id (hei X) x),
    eqToHom_map]

end Conj

variable {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC' : ContinuousComp C'} {P' : C' → Prop}
  (G : DiskFunctor.{w, w + 1} hC' P') (Φ : C ⥤ C')
  (hΦ : ∀ X Y : C, Continuous fun f : X ⟶ Y => Φ.map f) (hP : ∀ X, P X → P' (Φ.obj X))
  (V : {X : C // P X} → Cat.{w, w + 1}) (i : ∀ X, V X ⥤ G.obj (comapObj Φ hP X))
  (e : ∀ X, G.obj (comapObj Φ hP X) ⥤ V X) (hie : ∀ X, i X ⋙ e X = 𝟭 (V X))
  (hei : ∀ X, e X ⋙ i X = 𝟭 (G.obj (comapObj Φ hP X)))

/-- The functor of a morphism, and that of its restriction and transport, compared along the
isomorphisms of the values. -/
def comapConjIso {X Y : {X : C // P X}} (f : X.1 ⟶ Y.1) :
    (G.map (comapObj Φ hP X) (comapObj Φ hP Y)).obj ⟨Φ.map f⟩ ⋙ e Y ≅
      e X ⋙ (((G.comap (hC := hC) Φ hΦ hP).conj V i e hie hei).map X Y).obj ⟨f⟩ :=
  (G.comap (hC := hC) Φ hΦ hP).conjIso V i e hie hei f

theorem comapConjIso_id (X : {X : C // P X}) (x : G.obj (comapObj Φ hP X)) :
    (G.comapConjIso (hC := hC) Φ hΦ hP V i e hie hei (𝟙 X.1)).hom.app x ≫
        (((G.comap (hC := hC) Φ hΦ hP).conj V i e hie hei).mapId X).hom.app ((e X).obj x) =
      (e X).map ((eqToIso (congrArg
        (fun a => (G.map (comapObj Φ hP X) (comapObj Φ hP X)).obj ⟨a⟩) (Φ.map_id X.1)) ≪≫
          G.mapId (comapObj Φ hP X)).hom.app x) :=
  (G.comap (hC := hC) Φ hΦ hP).conjIso_id V i e hie hei X x

theorem comapConjIso_comp {X Y Z : {X : C // P X}} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    (h : X.1 ⟶ Z.1) (w : f ≫ g = h) (x : G.obj (comapObj Φ hP X)) :
    (e Z).map ((G.mapComp (D := comapObj Φ hP X) (D' := comapObj Φ hP Y)
        (D'' := comapObj Φ hP Z) (Φ.map f) (Φ.map g) (Φ.map h)
        ((Φ.map_comp f g).symm.trans (congrArg _ w))).hom.app x) ≫
        (G.comapConjIso (hC := hC) Φ hΦ hP V i e hie hei g).hom.app
            (((G.map (comapObj Φ hP X) (comapObj Φ hP Y)).obj ⟨Φ.map f⟩).obj x) ≫
          ((((G.comap (hC := hC) Φ hΦ hP).conj V i e hie hei).map Y Z).obj ⟨g⟩).map
            ((G.comapConjIso (hC := hC) Φ hΦ hP V i e hie hei f).hom.app x) =
      (G.comapConjIso (hC := hC) Φ hΦ hP V i e hie hei h).hom.app x ≫
        (((G.comap (hC := hC) Φ hΦ hP).conj V i e hie hei).mapComp f g h w).hom.app
          ((e X).obj x) :=
  (G.comap (hC := hC) Φ hΦ hP).conjIso_comp V i e hie hei f g h w x

end FactorizationHomology.Bridge.DiskFunctor

end
