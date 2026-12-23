/-
Functors on disks and their isotopies, and cocones under a fixed object.
-/
import Canon.Lemmas.InfinityCat.PathComposition
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Whiskering

/-!
# Functors on objects and isotopies

Let `C` be a category with spaces of morphisms and continuous composition and `P` a property of
its objects, for instance surfaces and the disjoint unions of disks.

* `FactorizationHomology.Bridge.DiskFunctor`: categories for the objects with the property `P`,
  functors for the morphisms, natural isomorphisms for the classes of paths of morphisms, and
  coherent comparisons for composites and identities.
* `FactorizationHomology.Bridge.DiskFunctor.SliceCocone`: a cocone with vertex a category on the
  objects over a fixed object `M`, for the strict factorisations of maps to `M`.
* `DiskFunctor.SliceCocone.act`: the isomorphism of legs that a path of factorisations gives.
* `DiskFunctor.SliceCocone.push`: a map of legs, composed with a morphism.
* `DiskFunctor.SliceCocone.Hom`: the maps of cocones, the morphisms of a category.
* `DiskFunctor.SliceCocone.PathAction`: an action on the legs of the path classes of maps to
  `M`, compatible with both.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge

universe vE uE v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

set_option linter.checkUnivs false in
/-- Categories for the objects with a property, functors for their morphisms and natural
isomorphisms for the path classes of morphisms, with coherent comparisons for composition. -/
structure DiskFunctor (hC : ContinuousComp C) (P : C → Prop) where
  /-- The category of an object. -/
  obj : {D : C // P D} → Cat.{v, u}
  /-- The functors of the morphisms and the natural transformations of their path classes. -/
  map : ∀ D D' : {D : C // P D}, FundamentalGroupoid (D.1 ⟶ D'.1) ⥤ (obj D ⥤ obj D')
  /-- The functor of an identity. -/
  mapId : ∀ D : {D : C // P D}, (map D D).obj ⟨𝟙 D.1⟩ ≅ 𝟭 (obj D)
  /-- The functor of a composite. -/
  mapComp : ∀ {D D' D'' : {D : C // P D}} (f : D.1 ⟶ D'.1) (g : D'.1 ⟶ D''.1)
    (h : D.1 ⟶ D''.1), f ≫ g = h →
    ((map D D'').obj ⟨h⟩ ≅ (map D D').obj ⟨f⟩ ⋙ (map D' D'').obj ⟨g⟩)
  mapComp_left : ∀ {D D' D'' : {D : C // P D}} {f f' : D.1 ⟶ D'.1} (α : Path f f')
    (g : D'.1 ⟶ D''.1) {h h' : D.1 ⟶ D''.1} (w : f ≫ g = h) (w' : f' ≫ g = h') (x : obj D),
    ((map D D'').map (X := ⟨h⟩) (Y := ⟨h'⟩)
        (Path.Homotopic.Quotient.mk (pathPostcomp hC α g w w'))).app x ≫
        (mapComp f' g h' w').hom.app x =
      (mapComp f g h w).hom.app x ≫ ((map D' D'').obj ⟨g⟩).map
        (((map D D').map (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk α)).app x)
  mapComp_right : ∀ {D D' D'' : {D : C // P D}} (f : D.1 ⟶ D'.1) {g g' : D'.1 ⟶ D''.1}
    (β : Path g g') {h h' : D.1 ⟶ D''.1} (w : f ≫ g = h) (w' : f ≫ g' = h') (x : obj D),
    ((map D D'').map (X := ⟨h⟩) (Y := ⟨h'⟩)
        (Path.Homotopic.Quotient.mk (pathPrecomp hC f β w w'))).app x ≫
        (mapComp f g' h' w').hom.app x =
      (mapComp f g h w).hom.app x ≫
        ((map D' D'').map (X := ⟨g⟩) (Y := ⟨g'⟩) (Path.Homotopic.Quotient.mk β)).app
          (((map D D').obj ⟨f⟩).obj x)
  mapComp_assoc : ∀ {D₀ D₁ D₂ D₃ : {D : C // P D}} (f : D₀.1 ⟶ D₁.1) (g : D₁.1 ⟶ D₂.1)
    (h : D₂.1 ⟶ D₃.1) (fg : D₀.1 ⟶ D₂.1) (gh : D₁.1 ⟶ D₃.1) (e : D₀.1 ⟶ D₃.1)
    (h₁ : f ≫ g = fg) (h₂ : g ≫ h = gh) (h₃ : fg ≫ h = e) (h₄ : f ≫ gh = e) (x : obj D₀),
    (mapComp fg h e h₃).hom.app x ≫
        ((map D₂ D₃).obj ⟨h⟩).map ((mapComp f g fg h₁).hom.app x) =
      (mapComp f gh e h₄).hom.app x ≫
        (mapComp g h gh h₂).hom.app (((map D₀ D₁).obj ⟨f⟩).obj x)
  mapId_comp : ∀ {D D' : {D : C // P D}} (g : D.1 ⟶ D'.1) (x : obj D),
    (mapComp (𝟙 D.1) g g (Category.id_comp g)).hom.app x ≫
      ((map D D').obj ⟨g⟩).map ((mapId D).hom.app x) = 𝟙 _
  mapComp_id : ∀ {D D' : {D : C // P D}} (f : D.1 ⟶ D'.1) (x : obj D),
    (mapComp f (𝟙 D'.1) f (Category.comp_id f)).hom.app x ≫
      (mapId D').hom.app (((map D D').obj ⟨f⟩).obj x) = 𝟙 _

namespace DiskFunctor

attribute [reassoc] mapComp_left mapComp_right

variable {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{v, u} hC P) (M : C)

/-- A cocone with vertex `E` on the objects over `M`, for strict factorisations. -/
structure SliceCocone (E : Type uE) [Category.{vE} E] where
  /-- The leg at an object over `M`. -/
  leg : ∀ D : {D : C // P D}, (D.1 ⟶ M) → (F.obj D ⥤ E)
  /-- The comparison at a factorisation. -/
  cell : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M),
    a ≫ f' = f → (leg D f ≅ (F.map D D').obj ⟨a⟩ ⋙ leg D' f')
  cell_comp : ∀ {D D' D'' : {D : C // P D}} (a : D.1 ⟶ D'.1) (b : D'.1 ⟶ D''.1)
    (c : D.1 ⟶ D''.1) (f'' : D''.1 ⟶ M) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M) (hc : a ≫ b = c)
    (h' : b ≫ f'' = f') (h : a ≫ f' = f) (h'' : c ≫ f'' = f) (x : F.obj D),
    (cell a f' f h).hom.app x ≫ (cell b f'' f' h').hom.app (((F.map D D').obj ⟨a⟩).obj x) =
      (cell c f'' f h'').hom.app x ≫ (leg D'' f'').map ((F.mapComp a b c hc).hom.app x)

namespace SliceCocone

attribute [reassoc] cell_comp

variable {F} {M} {E : Type uE} [Category.{vE} E] (G : F.SliceCocone M E)

/-- The comparisons of a composite factorisation, inverted. -/
@[reassoc]
theorem cell_comp_inv {D D' D'' : {D : C // P D}} (a : D.1 ⟶ D'.1) (b : D'.1 ⟶ D''.1)
    (c : D.1 ⟶ D''.1) (f'' : D''.1 ⟶ M) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M) (hc : a ≫ b = c)
    (h' : b ≫ f'' = f') (h : a ≫ f' = f) (h'' : c ≫ f'' = f) (x : F.obj D) :
    (G.cell b f'' f' h').inv.app (((F.map D D').obj ⟨a⟩).obj x) ≫ (G.cell a f' f h).inv.app x =
      (G.leg D'' f'').map ((F.mapComp a b c hc).inv.app x) ≫ (G.cell c f'' f h'').inv.app x := by
  refine (cancel_mono ((G.cell a f' f h).hom.app x ≫
    (G.cell b f'' f' h').hom.app (((F.map D D').obj ⟨a⟩).obj x))).1 ?_
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  rw [G.cell_comp a b c f'' f' f hc h' h h'' x, Iso.inv_hom_id_app_assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rfl

/-- The map of legs that a path of factorisations through a fixed map gives. -/
def act {X D : {D : C // P D}} {a a' : X.1 ⟶ D.1} (α : Path a a') (f : D.1 ⟶ M)
    {h h' : X.1 ⟶ M} (w : a ≫ f = h) (w' : a' ≫ f = h') : G.leg X h ⟶ G.leg X h' :=
  (G.cell a f h w).hom ≫ Functor.whiskerRight
    ((F.map X D).map (X := ⟨a⟩) (Y := ⟨a'⟩) (Path.Homotopic.Quotient.mk α)) (G.leg D f) ≫
    (G.cell a' f h' w').inv

theorem act_app {X D : {D : C // P D}} {a a' : X.1 ⟶ D.1} (α : Path a a') (f : D.1 ⟶ M)
    {h h' : X.1 ⟶ M} (w : a ≫ f = h) (w' : a' ≫ f = h') (x : F.obj X) :
    (G.act α f w w').app x = (G.cell a f h w).hom.app x ≫ (G.leg D f).map
      (((F.map X D).map (X := ⟨a⟩) (Y := ⟨a'⟩) (Path.Homotopic.Quotient.mk α)).app x) ≫
        (G.cell a' f h' w').inv.app x :=
  rfl

/-- A constant path of factorisations acts trivially. -/
theorem act_refl {X D : {D : C // P D}} (a : X.1 ⟶ D.1) (f : D.1 ⟶ M) {h : X.1 ⟶ M}
    (w : a ≫ f = h) : G.act (Path.refl a) f w w = 𝟙 _ := by
  rw [act, show Path.Homotopic.Quotient.mk (Path.refl a) =
    𝟙 (⟨a⟩ : FundamentalGroupoid (X.1 ⟶ D.1)) from rfl, CategoryTheory.Functor.map_id]
  simp

/-- The action of a composite path is the composite of the actions. -/
theorem act_trans {X D : {D : C // P D}} {a a' a'' : X.1 ⟶ D.1} (α : Path a a')
    (α' : Path a' a'') (f : D.1 ⟶ M) {h h' h'' : X.1 ⟶ M} (w : a ≫ f = h) (w' : a' ≫ f = h')
    (w'' : a'' ≫ f = h'') :
    G.act (α.trans α') f w w'' = G.act α f w w' ≫ G.act α' f w' w'' := by
  ext x
  rw [NatTrans.comp_app, act_app, act_app, act_app,
    show Path.Homotopic.Quotient.mk (α.trans α') =
      CategoryStruct.comp (obj := FundamentalGroupoid (X.1 ⟶ D.1)) (X := ⟨a⟩) (Y := ⟨a'⟩)
        (Z := ⟨a''⟩) (Path.Homotopic.Quotient.mk α) (Path.Homotopic.Quotient.mk α') from
      Path.Homotopic.Quotient.mk_trans α α', Functor.map_comp]
  simp

/-- Homotopic paths of factorisations act equally. -/
theorem act_congr {X D : {D : C // P D}} {a a' : X.1 ⟶ D.1} {α β : Path a a'}
    (hαβ : Path.Homotopic α β) (f : D.1 ⟶ M) {h h' : X.1 ⟶ M} (w : a ≫ f = h)
    (w' : a' ≫ f = h') : G.act α f w w' = G.act β f w w' := by
  unfold act
  rw [Path.Homotopic.Quotient.eq.2 hαβ]

/-- The action does not see through which further factorisation it is computed. -/
theorem act_postcomp {X D D' : {D : C // P D}} {a a' : X.1 ⟶ D.1} (α : Path a a')
    (b : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M) (hb : b ≫ f' = f) {c c' : X.1 ⟶ D'.1}
    (hc : a ≫ b = c) (hc' : a' ≫ b = c') {h h' : X.1 ⟶ M} (w : a ≫ f = h) (w' : a' ≫ f = h')
    (v : c ≫ f' = h) (v' : c' ≫ f' = h') :
    G.act (pathPostcomp hC α b hc hc') f' v v' = G.act α f w w' := by
  ext x
  rw [act_app, act_app]
  have hbw : (G.cell b f' f hb).hom.app (((F.map X D).obj ⟨a'⟩).obj x) ≫
      (G.cell b f' f hb).inv.app (((F.map X D).obj ⟨a'⟩).obj x) =
        𝟙 (((F.map X D).obj ⟨a'⟩ ⋙ G.leg D f).obj x) :=
    Iso.hom_inv_id_app _ _
  rw [← Category.id_comp ((G.cell a' f h' w').inv.app x), ← hbw, Category.assoc,
    G.cell_comp_inv a' b c' f' f h' hc' hb w' v' x,
    ← Category.assoc ((G.leg D f).map _) ((G.cell b f' f hb).hom.app _)]
  erw [(G.cell b f' f hb).hom.naturality]
  simp only [Category.assoc, Functor.comp_map]
  rw [G.cell_comp_assoc a b c f' f h hc hb w v x, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← F.mapComp_left α b hc hc' x, Category.assoc,
    Iso.hom_inv_id_app]
  simp

/-- A map between the legs at two maps to `M`, composed with a morphism `r`. -/
def push {X D : {D : C // P D}} (r : X.1 ⟶ D.1) {e e' : D.1 ⟶ M} (φ : G.leg D e ⟶ G.leg D e')
    {h h' : X.1 ⟶ M} (w : r ≫ e = h) (w' : r ≫ e' = h') : G.leg X h ⟶ G.leg X h' :=
  (G.cell r e h w).hom ≫ Functor.whiskerLeft ((F.map X D).obj ⟨r⟩) φ ≫ (G.cell r e' h' w').inv

theorem push_app {X D : {D : C // P D}} (r : X.1 ⟶ D.1) {e e' : D.1 ⟶ M}
    (φ : G.leg D e ⟶ G.leg D e') {h h' : X.1 ⟶ M} (w : r ≫ e = h) (w' : r ≫ e' = h')
    (x : F.obj X) :
    (G.push r φ w w').app x = (G.cell r e h w).hom.app x ≫
      φ.app (((F.map X D).obj ⟨r⟩).obj x) ≫ (G.cell r e' h' w').inv.app x :=
  rfl

theorem push_id {X D : {D : C // P D}} (r : X.1 ⟶ D.1) (e : D.1 ⟶ M) {h : X.1 ⟶ M}
    (w : r ≫ e = h) : G.push r (𝟙 (G.leg D e)) w w = 𝟙 _ := by
  simp [push]

theorem push_comp {X D : {D : C // P D}} (r : X.1 ⟶ D.1) {e e' e'' : D.1 ⟶ M}
    (φ : G.leg D e ⟶ G.leg D e') (ψ : G.leg D e' ⟶ G.leg D e'') {h h' h'' : X.1 ⟶ M}
    (w : r ≫ e = h) (w' : r ≫ e' = h') (w'' : r ≫ e'' = h'') :
    G.push r (φ ≫ ψ) w w'' = G.push r φ w w' ≫ G.push r ψ w' w'' := by
  ext x
  simp [push_app]

/-- Pushing along two morphisms in turn is pushing along their composite. -/
theorem push_push {Y X D : {D : C // P D}} (q : Y.1 ⟶ X.1) (r : X.1 ⟶ D.1) (p : Y.1 ⟶ D.1)
    (hp : q ≫ r = p) {e e' : D.1 ⟶ M} (φ : G.leg D e ⟶ G.leg D e') {h h' : X.1 ⟶ M}
    (w : r ≫ e = h) (w' : r ≫ e' = h') {g g' : Y.1 ⟶ M} (v : q ≫ h = g) (v' : q ≫ h' = g')
    (u₀ : p ≫ e = g) (u₁ : p ≫ e' = g') :
    G.push q (G.push r φ w w') v v' = G.push p φ u₀ u₁ := by
  ext y
  simp only [push_app, Category.assoc]
  rw [G.cell_comp_inv q r p e' h' g' hp w' v' u₁ y, G.cell_comp_assoc q r p e h g hp w v u₀ y,
    φ.naturality_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  simp

/-- Pushing the action of a path is the action of the composed path. -/
theorem push_act {X D D' : {D : C // P D}} (r : X.1 ⟶ D.1) {a a' : D.1 ⟶ D'.1}
    (α : Path a a') (f : D'.1 ⟶ M) {e e' : D.1 ⟶ M} (w : a ≫ f = e) (w' : a' ≫ f = e')
    {c c' : X.1 ⟶ D'.1} (hc : r ≫ a = c) (hc' : r ≫ a' = c') {h h' : X.1 ⟶ M}
    (v : r ≫ e = h) (v' : r ≫ e' = h') (u₀ : c ≫ f = h) (u₁ : c' ≫ f = h') :
    G.push r (G.act α f w w') v v' = G.act (pathPrecomp hC r α hc hc') f u₀ u₁ := by
  ext x
  simp only [push_app, act_app, Category.assoc]
  rw [G.cell_comp_inv r a' c' f e' h' hc' w' v' u₁ x,
    G.cell_comp_assoc r a c f e h hc w v u₀ x, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← F.mapComp_right r α hc hc' x, Category.assoc, Iso.hom_inv_id_app]
  simp

/-- An action of the path classes of maps to `M` on the legs, which on the paths of
factorisations through a fixed map is `act` and commutes with `push`. -/
structure PathAction where
  /-- The action. -/
  move : ∀ (D : {D : C // P D}) {f g : D.1 ⟶ M}, Path f g → (G.leg D f ⟶ G.leg D g)
  move_congr : ∀ (D : {D : C // P D}) {f g : D.1 ⟶ M} {γ γ' : Path f g},
    Path.Homotopic γ γ' → move D γ = move D γ'
  move_refl : ∀ (D : {D : C // P D}) (f : D.1 ⟶ M), move D (Path.refl f) = 𝟙 _
  move_trans : ∀ (D : {D : C // P D}) {f g h : D.1 ⟶ M} (γ : Path f g) (γ' : Path g h),
    move D (γ.trans γ') = move D γ ≫ move D γ'
  move_postcomp : ∀ {X D : {D : C // P D}} {a a' : X.1 ⟶ D.1} (α : Path a a') (f : D.1 ⟶ M)
    {h h' : X.1 ⟶ M} (w : a ≫ f = h) (w' : a' ≫ f = h'),
    move X (pathPostcomp hC α f w w') = G.act α f w w'
  move_precomp : ∀ {X D : {D : C // P D}} (a : X.1 ⟶ D.1) {f f' : D.1 ⟶ M} (γ : Path f f')
    {h h' : X.1 ⟶ M} (w : a ≫ f = h) (w' : a ≫ f' = h'),
    move X (pathPrecomp hC a γ w w') = G.push a (move D γ) w w'

/-- A map of cocones: maps of the legs that commute with the comparisons. -/
@[ext]
structure Hom (G G' : F.SliceCocone M E) where
  /-- The map of legs. -/
  app : ∀ (D : {D : C // P D}) (f : D.1 ⟶ M), G.leg D f ⟶ G'.leg D f
  comm : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M)
    (w : a ≫ f' = f), app D f ≫ (G'.cell a f' f w).hom =
      (G.cell a f' f w).hom ≫ Functor.whiskerLeft ((F.map D D').obj ⟨a⟩) (app D' f')

attribute [reassoc] Hom.comm

/-- The maps of cocones form a category. -/
instance : Category (F.SliceCocone M E) where
  Hom := Hom
  id G := ⟨fun D f => 𝟙 _, fun a f' f w => by simp⟩
  comp m m' := ⟨fun D f => m.app D f ≫ m'.app D f, fun a f' f w => by
    rw [Category.assoc, m'.comm, m.comm_assoc, Functor.whiskerLeft_comp]⟩

@[ext]
theorem hom_ext {G G' : F.SliceCocone M E} {m m' : G ⟶ G'}
    (h : ∀ D f, m.app D f = m'.app D f) : m = m' :=
  Hom.ext (funext fun D => funext fun f => h D f)

@[simp]
theorem id_app (G : F.SliceCocone M E) (D : {D : C // P D}) (f : D.1 ⟶ M) :
    (𝟙 G : G ⟶ G).app D f = 𝟙 _ :=
  rfl

@[simp]
theorem comp_app {G G' G'' : F.SliceCocone M E} (m : G ⟶ G') (m' : G' ⟶ G'')
    (D : {D : C // P D}) (f : D.1 ⟶ M) : (m ≫ m').app D f = m.app D f ≫ m'.app D f :=
  rfl

end SliceCocone

end DiskFunctor

end FactorizationHomology.Bridge

end
