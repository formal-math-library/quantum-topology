/-
Functors on disks restricted along functors and carried along isomorphisms of the values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Values

/-!
# Restriction and transport of functors on disks

* `DiskFunctor.comap`: restriction along a functor that is continuous on morphisms.
* `DiskFunctor.conj`: the same data on categories isomorphic to the values.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe w vC uC vC' uC'

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {hC' : ContinuousComp C'} {P : C → Prop} {P' : C' → Prop}

section Comap

variable (F : DiskFunctor.{w, w + 1} hC' P') (Φ : C ⥤ C')
  (hΦ : ∀ X Y : C, Continuous fun f : X ⟶ Y => Φ.map f) (hP : ∀ X, P X → P' (Φ.obj X))

/-- The object of the target of a restriction. -/
abbrev comapObj (X : {X : C // P X}) : {X : C' // P' X} :=
  ⟨Φ.obj X.1, hP X.1 X.2⟩

/-- The effect of a continuous functor on the classes of paths of morphisms. -/
def pathsMap (X Y : C) :
    FundamentalGroupoid (X ⟶ Y) ⥤ FundamentalGroupoid (Φ.obj X ⟶ Φ.obj Y) :=
  FundamentalGroupoid.map ⟨fun f => Φ.map f, hΦ X Y⟩

theorem map_congr {X Y : {X : C' // P' X}} {f g f' g' : X.1 ⟶ Y.1} (γ : Path f g)
    (γ' : Path f' g') (hf : f = f') (hg : g = g') (h : ∀ t, γ t = γ' t) (x : F.obj X) :
    ((F.map X Y).map (X := ⟨f⟩) (Y := ⟨g⟩) (Path.Homotopic.Quotient.mk γ)).app x =
      eqToHom (congrArg (fun a => ((F.map X Y).obj ⟨a⟩).obj x) hf) ≫
        ((F.map X Y).map (X := ⟨f'⟩) (Y := ⟨g'⟩) (Path.Homotopic.Quotient.mk γ')).app x ≫
          eqToHom (congrArg (fun a => ((F.map X Y).obj ⟨a⟩).obj x) hg).symm := by
  subst hf hg
  obtain rfl : γ = γ' := Path.ext (funext h)
  simp

/-- The restriction of a functor on disks along a functor. -/
def comap : DiskFunctor.{w, w + 1} hC P where
  obj X := F.obj (comapObj Φ hP X)
  map X Y := pathsMap Φ hΦ X.1 Y.1 ⋙ F.map (comapObj Φ hP X) (comapObj Φ hP Y)
  mapId X := eqToIso (congrArg (fun a => (F.map (comapObj Φ hP X) (comapObj Φ hP X)).obj ⟨a⟩)
    (Φ.map_id X.1)) ≪≫ F.mapId (comapObj Φ hP X)
  mapComp {X Y Z} f g h w :=
    F.mapComp (D := comapObj Φ hP X) (D' := comapObj Φ hP Y) (D'' := comapObj Φ hP Z)
      (Φ.map f) (Φ.map g) (Φ.map h) ((Φ.map_comp f g).symm.trans (congrArg Φ.map w))
  mapComp_left {X Y Z f f'} α g {h h'} w w' x := by
    have hw := (Φ.map_comp f g).symm.trans (congrArg Φ.map w)
    have hw' := (Φ.map_comp f' g).symm.trans (congrArg Φ.map w')
    refine Eq.trans ?_ (F.mapComp_left (D := comapObj Φ hP X) (D' := comapObj Φ hP Y)
      (D'' := comapObj Φ hP Z) (α.map (hΦ X.1 Y.1)) (Φ.map g) hw hw' x)
    refine congrArg (· ≫ _) (Eq.trans (map_congr F _
      (pathPostcomp hC' (α.map (hΦ X.1 Y.1)) (Φ.map g) hw hw') rfl rfl
      (fun t => Φ.map_comp (α t) g) x) ?_)
    exact (Category.id_comp _).trans (Category.comp_id _)
  mapComp_right {X Y Z} f {g g'} β {h h'} w w' x := by
    have hw := (Φ.map_comp f g).symm.trans (congrArg Φ.map w)
    have hw' := (Φ.map_comp f g').symm.trans (congrArg Φ.map w')
    refine Eq.trans ?_ (F.mapComp_right (D := comapObj Φ hP X) (D' := comapObj Φ hP Y)
      (D'' := comapObj Φ hP Z) (Φ.map f) (β.map (hΦ Y.1 Z.1)) hw hw' x)
    refine congrArg (· ≫ _) (Eq.trans (map_congr F _
      (pathPrecomp hC' (Φ.map f) (β.map (hΦ Y.1 Z.1)) hw hw') rfl rfl
      (fun t => Φ.map_comp f (β t)) x) ?_)
    exact (Category.id_comp _).trans (Category.comp_id _)
  mapComp_assoc f g l fg gl e h₁ h₂ h₃ h₄ x := F.mapComp_assoc _ _ _ _ _ _ _ _ _ _ x
  mapId_comp {X Y} g x := by
    exact LinearStructure.mapId_comp_of_eq (F := F) (D := comapObj Φ hP X)
      (D' := comapObj Φ hP Y) (Φ.map_id X.1) (Φ.map g)
      ((Φ.map_comp _ _).symm.trans (congrArg Φ.map (Category.id_comp g))) x
  mapComp_id {X Y} f x :=
    LinearStructure.mapComp_id_of_eq (F := F) (D := comapObj Φ hP X)
      (D' := comapObj Φ hP Y) (Φ.map_id Y.1) (Φ.map f)
      ((Φ.map_comp _ _).symm.trans (congrArg Φ.map (Category.comp_id f))) x

/-- The restriction of a functor that is strict on identities is strict on identities. -/
theorem IsStrictId.comap (hF : F.IsStrictId) : (F.comap (hC := hC) Φ hΦ hP).IsStrictId where
  map_id X := (congrArg (fun a => (F.map (comapObj Φ hP X) (comapObj Φ hP X)).obj ⟨a⟩)
    (Φ.map_id X.1)).trans (hF.map_id _)
  mapId_eq X := (congrArg (eqToIso _ ≪≫ ·) (hF.mapId_eq (comapObj Φ hP X))).trans
    (eqToIso_trans _ _)

end Comap

section Conj

theorem map_of_comp_eq_id {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] {i : A ⥤ B}
    {e : B ⥤ A} (h : e ⋙ i = 𝟭 B) {a b : B} (m : a ⟶ b) :
    i.map (e.map m) = eqToHom (Functor.congr_obj h a) ≫ m ≫ eqToHom (Functor.congr_obj h b).symm :=
  Functor.congr_hom h m

theorem obj_of_comp_eq_id {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] {i : A ⥤ B}
    {e : B ⥤ A} (h : e ⋙ i = 𝟭 B) (b : B) : i.obj (e.obj b) = b :=
  Functor.congr_obj h b

theorem isoWhisker_eqToIso {A B B' A' : Type*} [Category A] [Category B] [Category B']
    [Category A'] (i : A ⥤ B) (e : B' ⥤ A') {G G' : B ⥤ B'} (h : G = G') :
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft i (eqToIso h)) e =
      eqToIso (congrArg (fun Φ => (i ⋙ Φ) ⋙ e) h) := by
  subst h
  ext x
  simp

theorem app_of_eq {A B : Type*} [Category A] [Category B] {G G' : A ⥤ B} (β : G ⟶ G') {a b : A}
    (h : a = b) : β.app a = eqToHom (congrArg G.obj h) ≫ β.app b ≫
      eqToHom (congrArg G'.obj h).symm := by
  subst h
  simp

variable (F : DiskFunctor.{w, w + 1} hC P) (V : {X : C // P X} → Cat.{w, w + 1})
  (i : ∀ X, V X ⥤ F.obj X) (e : ∀ X, F.obj X ⥤ V X) (hie : ∀ X, i X ⋙ e X = 𝟭 (V X))
  (hei : ∀ X, e X ⋙ i X = 𝟭 (F.obj X))

/-- The functor of a morphism on categories isomorphic to the values. -/
abbrev conjMap (X Y : {X : C // P X}) : FundamentalGroupoid (X.1 ⟶ Y.1) ⥤ (V X ⥤ V Y) :=
  F.map X Y ⋙ (Functor.whiskeringLeft (V X) (F.obj X) (F.obj Y)).obj (i X) ⋙
    (Functor.whiskeringRight (V X) (F.obj Y) (V Y)).obj (e Y)

/-- A functor on disks carried along isomorphisms of its values. -/
def conj : DiskFunctor.{w, w + 1} hC P where
  obj := V
  map := conjMap F V i e
  mapId X := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (i X) (F.mapId X)) (e X) ≪≫
    eqToIso (show (i X ⋙ 𝟭 _) ⋙ e X = 𝟭 _ from hie X)
  mapComp {X Y Z} f g h w :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (i X) (F.mapComp f g h w)) (e Z) ≪≫
      eqToIso (congrArg (fun Φ => ((i X ⋙ (F.map X Y).obj ⟨f⟩) ⋙ Φ) ⋙ (F.map Y Z).obj ⟨g⟩ ⋙ e Z)
        (hei Y).symm)
  mapComp_left {X Y Z f f'} α g {h h'} w w' x := by
    have key := congrArg (e Z).map (F.mapComp_left α g w w' ((i X).obj x))
    simp only [Functor.map_comp] at key
    simp [map_of_comp_eq_id (hei Y), eqToHom_map, reassoc_of% key]
  mapComp_right {X Y Z} f {g g'} β {h h'} w w' x := by
    have key := congrArg (e Z).map (F.mapComp_right f β w w' ((i X).obj x))
    simp only [Functor.map_comp] at key
    simp [app_of_eq ((F.map Y Z).map (X := ⟨g⟩) (Y := ⟨g'⟩) (Path.Homotopic.Quotient.mk β))
      (obj_of_comp_eq_id (hei Y) (((F.map X Y).obj ⟨f⟩).obj ((i X).obj x))), eqToHom_map,
      reassoc_of% key]
  mapComp_assoc {X Y Z T} f g l fg gl e' h₁ h₂ h₃ h₄ x := by
    have key := congrArg (e T).map (F.mapComp_assoc f g l fg gl e' h₁ h₂ h₃ h₄ ((i X).obj x))
    simp only [Functor.map_comp] at key
    simp [map_of_comp_eq_id (hei Z), app_of_eq (F.mapComp g l gl h₂).hom
      (obj_of_comp_eq_id (hei Y) (((F.map X Y).obj ⟨f⟩).obj ((i X).obj x))), eqToHom_map,
      reassoc_of% key]
  mapId_comp {X Y} g x := by
    have key := congrArg (e Y).map (F.mapId_comp g ((i X).obj x))
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at key
    simp [map_of_comp_eq_id (hei X), eqToHom_map, key]
  mapComp_id {X Y} f x := by
    have key := congrArg (e Y).map (F.mapComp_id f ((i X).obj x))
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at key
    simp [app_of_eq (F.mapId Y).hom
      (obj_of_comp_eq_id (hei Y) (((F.map X Y).obj ⟨f⟩).obj ((i X).obj x))), eqToHom_map]
    exact key

include hie in
/-- Transport preserves strictness on identities. -/
theorem IsStrictId.conj (hF : F.IsStrictId) : (F.conj V i e hie hei).IsStrictId where
  map_id X := (congrArg (fun Φ => (i X ⋙ Φ) ⋙ e X) (hF.map_id X)).trans (hie X)
  mapId_eq X := (congrArg
    (fun j => Functor.isoWhiskerRight (Functor.isoWhiskerLeft (i X) j) (e X) ≪≫
      eqToIso (show (i X ⋙ 𝟭 _) ⋙ e X = 𝟭 _ from hie X)) (hF.mapId_eq X)).trans
    ((congrArg (· ≪≫ eqToIso (show (i X ⋙ 𝟭 _) ⋙ e X = 𝟭 _ from hie X))
      (isoWhisker_eqToIso (i X) (e X) (hF.map_id X))).trans (eqToIso_trans _ _))

end Conj

end FactorizationHomology.Bridge.DiskFunctor

end
