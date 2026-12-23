import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ChainsMap
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ChainDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Cocones
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Diagrams of values of a functor of two variables

Let `Φ` be a normal pseudofunctor of two variables, an object of a bicategory `B` and an object of a
category `C`.  A diagram of chains of 2-cells in `B` and a map to the nerve of `C`, of the same
shape, give a diagram of chains of the values of `Φ`.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.TwoVariableCore.functor`: normal pseudofunctors of two variables.
* `ComparisonTheorems.TCPresentation.pairDiagram`: the diagram of pairs.
* `ComparisonTheorems.TCPresentation.valueDiagram`: the diagram of values.
* `ComparisonTheorems.TCPresentation.IsBaseChange.valueDiagram_eq`: its base change.
-/

universe u w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

section Core

variable (B : Type u₁) [Bicategory.{w₁, v₁} B] (C : Type u) [Category.{0} C] (D : Type u₂)
  [Bicategory.{w₂, v₂} D]

/-- Functors from the categories of 1-cells of a bicategory `B`, one for every morphism of a
category `C`, to those of a bicategory `D`, that are compatible with composites and identities. -/
structure TwoVariableCore where
  /-- The objects. -/
  obj : B → C → D
  /-- The functor of a morphism of the category. -/
  map (x y : B) {p q : C} (u : p ⟶ q) : (x ⟶ y) ⥤ (obj x p ⟶ obj y q)
  /-- The comparison of composites. -/
  comp {x y z : B} (f : x ⟶ y) (g : y ⟶ z) {p q r : C} (u : p ⟶ q) (v : q ⟶ r) :
    (map x z (u ≫ v)).obj (f ≫ g) ≅ (map x y u).obj f ≫ (map y z v).obj g
  map_id (x : B) (p : C) : (map x x (𝟙 p)).obj (𝟙 x) = 𝟙 (obj x p)
  map_whiskerLeft {x y z : B} (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) {p q r : C} (u : p ⟶ q)
    (v : q ⟶ r) : (map x z (u ≫ v)).map (f ◁ η) =
      (comp f g u v).hom ≫ (map x y u).obj f ◁ (map y z v).map η ≫ (comp f h u v).inv
  map_whiskerRight {x y z : B} {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) {p q r : C} (u : p ⟶ q)
    (v : q ⟶ r) : (map x z (u ≫ v)).map (η ▷ h) =
      (comp f h u v).hom ≫ (map x y u).map η ▷ (map y z v).obj h ≫ (comp g h u v).inv
  map_leftUnitor {x y : B} (f : x ⟶ y) {p q : C} (u : p ⟶ q) :
    (map x y (𝟙 p ≫ u)).map (λ_ f).hom ≫
        eqToHom (congrArg (fun u => (map x y u).obj f) (Category.id_comp u)) =
      (comp (𝟙 x) f (𝟙 p) u).hom ≫ eqToHom (congrArg (· ≫ (map x y u).obj f) (map_id x p)) ≫
        (λ_ ((map x y u).obj f)).hom
  map_rightUnitor {x y : B} (f : x ⟶ y) {p q : C} (u : p ⟶ q) :
    (map x y (u ≫ 𝟙 q)).map (ρ_ f).hom ≫
        eqToHom (congrArg (fun u => (map x y u).obj f) (Category.comp_id u)) =
      (comp f (𝟙 y) u (𝟙 q)).hom ≫ eqToHom (congrArg ((map x y u).obj f ≫ ·) (map_id y q)) ≫
        (ρ_ ((map x y u).obj f)).hom
  map_associator {x y z t : B} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) {p q r s : C} (u : p ⟶ q)
    (v : q ⟶ r) (w : r ⟶ s) : (map x t ((u ≫ v) ≫ w)).map (α_ f g h).hom ≫
        eqToHom (congrArg (fun u => (map x t u).obj (f ≫ g ≫ h)) (Category.assoc u v w)) =
      (comp (f ≫ g) h (u ≫ v) w).hom ≫ (comp f g u v).hom ▷ (map z t w).obj h ≫
        (α_ _ _ _).hom ≫ (map x y u).obj f ◁ (comp g h v w).inv ≫ (comp f (g ≫ h) u (v ≫ w)).inv

variable {B C D}

/-- The functor of two variables given by functors in the first variable. -/
def TwoVariableCore.functor (S : TwoVariableCore B C D) :
    StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D :=
  StrictlyUnitaryPseudofunctor.mk'
    { obj := fun x => S.obj x.1 x.2.as
      map := fun {x y} f => (S.map x.1 y.1 f.2.as).obj f.1
      map_id := fun x => S.map_id x.1 x.2.as
      map₂ := fun {x y f g} η => (S.map x.1 y.1 f.2.as).map η.1 ≫
        eqToHom (congrArg (fun u => (S.map x.1 y.1 u).obj g.1) (Discrete.eq_of_hom η.2))
      map₂_id := fun f => by simp
      map₂_comp := fun {x y f g h} η θ => by
        obtain ⟨f, ⟨u⟩⟩ := f
        obtain ⟨g, ⟨v⟩⟩ := g
        obtain ⟨h, ⟨w⟩⟩ := h
        obtain rfl : u = v := Discrete.eq_of_hom η.2
        obtain rfl : u = w := Discrete.eq_of_hom θ.2
        simp
      mapComp := fun f g => S.comp f.1 g.1 f.2.as g.2.as
      map₂_whisker_left := fun {x y z} f {g h} η => by
        obtain ⟨g, ⟨v⟩⟩ := g
        obtain ⟨h, ⟨v'⟩⟩ := h
        obtain rfl : v = v' := Discrete.eq_of_hom η.2
        have := S.map_whiskerLeft f.1 η.1 f.2.as v
        simpa using this
      map₂_whisker_right := fun {x y z f g} η h => by
        obtain ⟨f, ⟨u⟩⟩ := f
        obtain ⟨g, ⟨u'⟩⟩ := g
        obtain rfl : u = u' := Discrete.eq_of_hom η.2
        have := S.map_whiskerRight η.1 h.1 u h.2.as
        simpa using this
      map₂_left_unitor := fun f => S.map_leftUnitor f.1 f.2.as
      map₂_right_unitor := fun f => S.map_rightUnitor f.1 f.2.as
      map₂_associator := fun f g h => S.map_associator f.1 g.1 h.1 f.2.as g.2.as h.2.as }

end Core

variable {K : SSet.{u}} {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u} [Category.{0} C]

/-- 2-cells of a product with a category are equal if their components in the bicategory are. -/
theorem hom₂_eq_of_fst {x y : B × LocallyDiscrete C} {f g h : x ⟶ y} (e : f = g) {α : f ⟶ h}
    {β : g ⟶ h} (H : α.1 = eqToHom (congrArg Prod.fst e) ≫ β.1) : α = eqToHom e ≫ β := by
  subst e
  exact Prod.ext H (Subsingleton.elim _ _)

/-- A diagram in a bicategory and a map to the nerve of a category, as a diagram in the product. -/
@[simps]
def pairDiagram (X : Diagram K B) (P : K ⟶ nerve C) : Diagram K (B × LocallyDiscrete C) where
  obj s := (X.obj s, ⟨nerveEquiv (P.app _ s)⟩)
  map e := (X.map e, ⟨nerve.homEquiv (e.map P)⟩)
  comp t := Iso.prod (X.comp t) (eqToIso (Discrete.ext (nerve.homEquiv_comp (t.map P))))
  map_id s := Prod.ext (X.map_id s)
    (Discrete.ext ((congrArg nerve.homEquiv (Edge.map_id s P)).trans (nerve.homEquiv_id _)))
  comp_idComp e := hom₂_eq_of_fst _ (X.comp_idComp e)
  comp_compId e := hom₂_eq_of_fst _ (X.comp_compId e)
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ :=
    Prod.ext (X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃) (Subsingleton.elim _ _)

section Values

variable {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D) {l : SimplexCategory}

/-- The comparison of composites is natural for horizontal composites of 2-cells. -/
theorem map₂_hcomp {E : Type*} [Bicategory E] (F : StrictlyUnitaryPseudofunctor E D) {x y z : E}
    {f f' : x ⟶ y} {g g' : y ⟶ z} (α : f ⟶ f') (β : g ⟶ g') :
    F.map₂ (α ▷ g ≫ f' ◁ β) ≫ (F.mapComp f' g').hom =
      (F.mapComp f g).hom ≫ F.map₂ α ▷ F.map g ≫ F.map f' ◁ F.map₂ β := by
  simp

/-- A chain of 2-cells with a constant 1-cell of a category. -/
abbrev pairChain {x y : Chains B l × LocallyDiscrete C} (f : x ⟶ y) :
    Fin (l.len + 1) ⥤ ((x.1.as, x.2) ⟶ (y.1.as, y.2)) :=
  Functor.prod' f.1 ((Functor.const _).obj f.2)

/-- A transformation of chains of 2-cells with constant 1-cells of a category. -/
abbrev pairChainMap {x y : Chains B l × LocallyDiscrete C} {f g : x ⟶ y} (η : f ⟶ g) :
    pairChain f ⟶ pairChain g :=
  NatTrans.prod' η.1 ((Functor.const _).map η.2)

variable (l) in
/-- The chains of values of a functor of two variables: a normal pseudofunctor of a chain and an
object of a category. -/
def valueChains : StrictlyUnitaryPseudofunctor (Chains B l × LocallyDiscrete C) (Chains D l) :=
  StrictlyUnitaryPseudofunctor.mk'
    { obj := fun x => Φ.obj (x.1.as, x.2)
      map := fun {x y} f => pairChain f ⋙ Φ.mapFunctor (x.1.as, x.2) (y.1.as, y.2)
      map_id := fun x => CategoryTheory.Functor.hext (fun _ => Φ.map_id _) fun _ _ _ =>
        (heq_of_eq (Φ.map₂_id _)).trans (congr_arg_heq (fun f => 𝟙 f) (Φ.map_id _))
      map₂ := fun {x y _ _} η =>
        Functor.whiskerRight (pairChainMap η) (Φ.mapFunctor (x.1.as, x.2) (y.1.as, y.2))
      map₂_id := fun _ => NatTrans.ext (funext fun _ => Φ.map₂_id _)
      map₂_comp := fun η θ => NatTrans.ext (funext fun i =>
        Φ.map₂_comp ((pairChainMap η).app i) ((pairChainMap θ).app i))
      mapComp := fun f g => NatIso.ofComponents
        (fun i => Φ.mapComp ((pairChain f).obj i) ((pairChain g).obj i)) fun {i j} u => by
          have h : (pairChain (f ≫ g)).map u = (pairChain f).map u ▷ (pairChain g).obj i ≫
              (pairChain f).obj j ◁ (pairChain g).map u :=
            Prod.ext rfl (Subsingleton.elim _ _)
          exact (congrArg (fun t => Φ.map₂ t ≫ _) h).trans (map₂_hcomp Φ _ _)
      map₂_whisker_left := fun f _ _ η => NatTrans.ext (funext fun i =>
        Φ.map₂_whisker_left ((pairChain f).obj i) ((pairChainMap η).app i))
      map₂_whisker_right := fun η f => NatTrans.ext (funext fun i =>
        Φ.map₂_whisker_right ((pairChainMap η).app i) ((pairChain f).obj i))
      map₂_left_unitor := fun f => NatTrans.ext (funext fun i => by
        refine (Φ.map₂_left_unitor ((pairChain f).obj i)).trans (congrArg (fun t => _ ≫ t ≫ _) ?_)
        rw [Φ.mapId_eq_eqToIso, eqToIso.hom, eqToHom_whiskerRight]
        symm
        apply Chains.eqToHom_app_chain)
      map₂_right_unitor := fun f => NatTrans.ext (funext fun i => by
        refine (Φ.map₂_right_unitor ((pairChain f).obj i)).trans (congrArg (fun t => _ ≫ t ≫ _) ?_)
        rw [Φ.mapId_eq_eqToIso, eqToIso.hom, whiskerLeft_eqToHom]
        symm
        apply Chains.eqToHom_app_chain)
      map₂_associator := fun f g h => NatTrans.ext (funext fun i =>
        Φ.map₂_associator ((pairChain f).obj i) ((pairChain g).obj i) ((pairChain h).obj i)) }

/-- The value at an object of the bicategory and an object of the category. -/
abbrev valueAt (x : B) (p : C) : D :=
  Φ.obj (x, ⟨p⟩)

/-- The 1-cells of values over a morphism of the category. -/
def valueMap (x y : B) {p q : C} (u : p ⟶ q) : (x ⟶ y) ⥤ (valueAt Φ x p ⟶ valueAt Φ y q) :=
  CategoryTheory.Prod.sectL (x ⟶ y) (Discrete.mk u) ⋙ Φ.mapFunctor (x, ⟨p⟩) (y, ⟨q⟩)

variable {x y z t : B} {p q r s : C} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} {u : p ⟶ q} {v : q ⟶ r}
  {w : p ⟶ r}

/-- The 2-cell between values of a composite in both variables. -/
def valueComp (c : f ≫ g ≅ h) (e : u ≫ v = w) :
    (valueMap Φ x y u).obj f ≫ (valueMap Φ y z v).obj g ≅ (valueMap Φ x z w).obj h :=
  (Φ.mapComp (a := (x, ⟨p⟩)) (b := (y, ⟨q⟩)) (c := (z, ⟨r⟩)) (f, ⟨u⟩) (g, ⟨v⟩)).symm ≪≫
    Φ.map₂Iso (Iso.prod c (eqToIso (Discrete.ext e)))

/-- The diagram of chains of values of a diagram of chains and a map to the nerve of a category. -/
def valueDiagram (X : Diagram K (Chains B l)) (P : K ⟶ nerve C) : Diagram K (Chains D l) :=
  mapDiagram (valueChains Φ l) (pairDiagram X P)

theorem valueDiagram_map (X : Diagram K (Chains B l)) (P : K ⟶ nerve C) {s t : K _⦋0⦌}
    (e : Edge s t) : (valueDiagram Φ X P).map e =
      X.map e ⋙ valueMap Φ _ _ (nerve.homEquiv (e.map P)) :=
  rfl

theorem valueDiagram_comp_app (X : Diagram K (Chains B l)) (P : K ⟶ nerve C) {s t r : K _⦋0⦌}
    {e : Edge s t} {f : Edge t r} {g : Edge s r} (T : Edge.CompStruct e f g) (i : Fin (l.len + 1)) :
    ((valueDiagram Φ X P).comp T).app i =
      valueComp Φ ((X.comp T).app i) (nerve.homEquiv_comp (T.map P)) :=
  rfl

end Values

section Constants

variable {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D) {l : SimplexCategory}

section

variable {L : SSet.{u}} (X : Diagram L B) {v : L _⦋0⦌}

/-- The 1-cell of a diagram on an edge that is degenerate up to equality. -/
theorem map_heq_id {a b : L _⦋0⦌} (E : Edge a b) (ha : a = v) (hb : b = v)
    (hE : E.edge = L.σ 0 v) : X.map E ≍ 𝟙 (X.obj v) := by
  subst ha hb
  obtain rfl : E = .id _ := Edge.ext hE
  exact heq_of_eq (X.map_id _)

/-- The 2-cell of a diagram on a triangle that is degenerate up to equality. -/
theorem comp_heq_unitor {a b c : L _⦋0⦌} {E : Edge a b} {F : Edge b c} {G : Edge a c}
    (T : Edge.CompStruct E F G) (ha : a = v) (hb : b = v) (hc : c = v) (hE : E.edge = L.σ 0 v)
    (hF : F.edge = L.σ 0 v) (hG : G.edge = L.σ 0 v) (hT : T.simplex = L.σ 0 (L.σ 0 v)) :
    X.comp T ≍ λ_ (𝟙 (X.obj v)) := by
  subst ha hb hc
  obtain rfl : E = .id _ := Edge.ext hE
  obtain rfl : F = .id _ := Edge.ext hF
  obtain rfl : G = .id _ := Edge.ext hG
  obtain rfl : T = .idComp (.id _) := Edge.CompStruct.ext hT
  have key {i : X.obj c ⟶ X.obj c} (hi : i = 𝟙 _) {θ : i ≫ i ≅ i} (h : i ≫ i = 𝟙 _ ≫ i)
      (hθ : θ.hom = eqToHom h ≫ (λ_ i).hom) : θ ≍ λ_ (𝟙 (X.obj c)) := by
    subst hi
    exact heq_of_eq (Iso.ext (hθ.trans (Category.id_comp _)))
  exact key (X.map_id _) _ (X.comp_idComp _)

/-- The restriction of a diagram along a constant map is constant. -/
theorem comap_const (v : L _⦋0⦌) :
    X.comap (SSet.const v : K ⟶ L) = (Diagrams.const K (X.obj v)).as := by
  have key {n : ℕ} (s : K _⦋n⦌) (f : ⦋n⦌ ⟶ ⦋0⦌) :
      (SSet.const v : K ⟶ L).app _ s = L.map f.op v :=
    congrArg (fun f : ⦋n⦌ ⟶ ⦋0⦌ => L.map f.op v) (SimplexCategory.isTerminalZero.hom_ext _ _)
  have h₀ (s : K _⦋0⦌) : (SSet.const v : K ⟶ L).app _ s = v :=
    (key s (𝟙 _)).trans (Functor.map_id_apply L _ _)
  have h₁ (s : K _⦋1⦌) : (SSet.const v : K ⟶ L).app _ s = L.σ 0 v :=
    key s (SimplexCategory.σ 0)
  have h₂ (s : K _⦋2⦌) : (SSet.const v : K ⟶ L).app _ s = L.σ 0 (L.σ 0 v) :=
    (key s (SimplexCategory.σ 0 ≫ SimplexCategory.σ 0)).trans (Functor.map_comp_apply L _ _ _)
  exact Diagram.ext_heq (fun s => congrArg X.obj (h₀ s))
    (fun e => map_heq_id X _ (h₀ _) (h₀ _) (h₁ _))
    fun T => comp_heq_unitor X _ (h₀ _) (h₀ _) (h₀ _) (h₁ _) (h₁ _) (h₁ _) (h₂ _)

end

/-- The values of a diagram of constant chains. -/
theorem valueDiagram_constDiagram (Y : Diagram K B) (P : K ⟶ nerve C) :
    valueDiagram Φ (Chains.constDiagram l Y) P =
      Chains.constDiagram l (mapDiagram Φ (pairDiagram Y P)) := by
  have hmap {s t : K _⦋0⦌} (e : Edge s t) : (valueDiagram Φ (Chains.constDiagram l Y) P).map e =
      (Chains.constDiagram l (mapDiagram Φ (pairDiagram Y P))).map e :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
      heq_of_eq ((valueMap Φ _ _ _).map_id (Y.map e))
  exact Diagram.ext_heq (fun _ => rfl) (fun e => heq_of_eq (hmap e)) fun {_ _ _ e f g} T =>
    Chains.comp_heq_of_app rfl rfl rfl (heq_of_eq (hmap e)) (heq_of_eq (hmap f))
      (heq_of_eq (hmap g)) fun i => heq_of_eq (Iso.ext rfl)

/-- The values of a constant diagram of chains. -/
theorem valueDiagram_const (x : B) (P : K ⟶ nerve C) :
    valueDiagram Φ (Diagrams.const K (show Chains B l from x)).as P =
      Chains.constDiagram l (mapDiagram Φ (pairDiagram (Diagrams.const K x).as P)) :=
  valueDiagram_constDiagram Φ (Diagrams.const K x).as P

end Constants

section BaseChange

universe w₃ v₃ u₃

variable {B' : Type u₃} [Bicategory.{w₃, v₃} B'] {C' : Type u} [Category.{0} C'] {D : Type u₂}
  [Bicategory.{w₂, v₂} D]

/-- Two functors of two variables are compatible with functors between the first variables and
between the second ones, in the opposite direction, if they have the same values, 1-cells and
2-cells. -/
structure IsBaseChange (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D)
    (Φ' : StrictlyUnitaryPseudofunctor (B' × LocallyDiscrete C') D)
    (ρ : StrictlyUnitaryPseudofunctor B B') (β : C' ⥤ C) : Prop where
  obj_eq (x : B) (p : C') : valueAt Φ' (ρ.obj x) p = valueAt Φ x (β.obj p)
  map_heq (x y : B) {p q : C'} (u : p ⟶ q) :
    ρ.mapFunctor x y ⋙ valueMap Φ' (ρ.obj x) (ρ.obj y) u ≍ valueMap Φ x y (β.map u)
  comp_heq {x y z : B} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (c : f ≫ g ≅ h) {p q r : C'}
    {u : p ⟶ q} {v : q ⟶ r} {w : p ⟶ r} (e : u ≫ v = w) (e' : β.map u ≫ β.map v = β.map w) :
    valueComp Φ' ((ρ.mapComp f g).symm ≪≫ ρ.map₂Iso c) e ≍ valueComp Φ c e'

variable {Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D}
  {Φ' : StrictlyUnitaryPseudofunctor (B' × LocallyDiscrete C') D}
  {ρ : StrictlyUnitaryPseudofunctor B B'} {β : C' ⥤ C}

/-- Composites with equal functors to categories of 1-cells. -/
theorem comp_heq_comp {B C D : Type*} [Bicategory B] [Category C] [Category D] {X X' Y Y' : B}
    (hX : X = X') (hY : Y = Y') (G : D ⥤ C) {F : C ⥤ (X ⟶ Y)} {F' : C ⥤ (X' ⟶ Y')} (h : F ≍ F') :
    G ⋙ F ≍ G ⋙ F' := by
  subst hX hY h
  rfl

/-- The 1-cells of values are compatible with base change. -/
theorem IsBaseChange.map_obj_heq (H : IsBaseChange Φ Φ' ρ β) {x y : B} (f : x ⟶ y) {p q : C'}
    (u : p ⟶ q) : (valueMap Φ' (ρ.obj x) (ρ.obj y) u).obj (ρ.map f) ≍
      (valueMap Φ x y (β.map u)).obj f := by
  have key {a b a' b' : D} (ha : a = a') (hb : b = b') {A : (x ⟶ y) ⥤ (a ⟶ b)}
      {A' : (x ⟶ y) ⥤ (a' ⟶ b')} (hA : A ≍ A') : A.obj f ≍ A'.obj f := by
    subst ha hb hA
    rfl
  exact key (H.obj_eq x p) (H.obj_eq y q) (H.map_heq x y u)

/-- The 2-cells of values are compatible with base change. -/
theorem IsBaseChange.comp_heq' (H : IsBaseChange Φ Φ' ρ β) {x y z : B} {f : x ⟶ y} {g : y ⟶ z}
    {h : x ⟶ z} (c : f ≫ g ≅ h) {p q r : C'} {u : p ⟶ q} {v : q ⟶ r} {w : p ⟶ r} (e : u ≫ v = w)
    {u' : β.obj p ⟶ β.obj q} {v' : β.obj q ⟶ β.obj r} {w' : β.obj p ⟶ β.obj r} (hu : u' = β.map u)
    (hv : v' = β.map v) (hw : w' = β.map w) (e' : u' ≫ v' = w') :
    valueComp Φ' ((ρ.mapComp f g).symm ≪≫ ρ.map₂Iso c) e ≍ valueComp Φ c e' := by
  subst hu hv hw
  exact H.comp_heq c e e'

/-- The diagram of values is compatible with base change. -/
theorem IsBaseChange.valueDiagram_eq (h : IsBaseChange Φ Φ' ρ β) {l : SimplexCategory}
    (X : Diagram K (Chains B l)) (P : K ⟶ nerve C') :
    valueDiagram Φ' (mapDiagram (Chains.mapFunctor ρ l) X) P =
      valueDiagram Φ X (P ≫ nerveMap β) := by
  have key {s t : K _⦋0⦌} (e : Edge s t) :
      nerve.homEquiv (e.map (P ≫ nerveMap β)) = β.map (nerve.homEquiv (e.map P)) := by
    have h {x y : (nerve C') _⦋0⦌} (e : Edge x y) :
        nerve.homEquiv (e.map (nerveMap β)) = β.map (nerve.homEquiv e) := by
      obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
      obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
      obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
      exact (nerve.homEquiv_edgeMk_map_nerveMap f β).trans
        (congrArg β.map (nerve.homEquiv_edgeMk f)).symm
    exact h (e.map P)
  have hmap {s t : K _⦋0⦌} (e : Edge s t) :
      (valueDiagram Φ' (mapDiagram (Chains.mapFunctor ρ l) X) P).map e ≍
        (valueDiagram Φ X (P ≫ nerveMap β)).map e := by
    rw [valueDiagram_map, valueDiagram_map, key]
    exact comp_heq_comp (h.obj_eq _ _) (h.obj_eq _ _) (X.map e) (h.map_heq _ _ _)
  refine Diagram.ext_heq (fun s => h.obj_eq _ _) hmap fun {s t r e f g} T => ?_
  refine Chains.comp_heq_of_app (h.obj_eq _ _) (h.obj_eq _ _) (h.obj_eq _ _) (hmap e) (hmap f)
    (hmap g) fun i => ?_
  refine (heq_of_eq (valueDiagram_comp_app Φ' _ P T i)).trans
    (HEq.trans ?_ (heq_of_eq (valueDiagram_comp_app Φ X (P ≫ nerveMap β) T i)).symm)
  exact h.comp_heq' ((X.comp T).app i) _ (key e) (key f) (key g) _

section Comp

universe w₄ v₄ u₄

variable {E : Type u₄} [Bicategory.{w₄, v₄} E] (G : StrictlyUnitaryPseudofunctor D E)

/-- The 2-cells of the values of a composite. -/
theorem valueComp_comp {x y z : B} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (c : f ≫ g ≅ h) {p q r : C}
    {u : p ⟶ q} {v : q ⟶ r} {w : p ⟶ r} (e : u ≫ v = w) :
    valueComp (Φ.comp G) c e = (G.mapComp _ _).symm ≪≫ G.map₂Iso (valueComp Φ c e) :=
  Iso.ext ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (G.map₂_comp _ _).symm))

/-- Composites with a pseudofunctor are compatible with base change. -/
theorem IsBaseChange.comp (h : IsBaseChange Φ Φ' ρ β) :
    IsBaseChange (Φ.comp G) (Φ'.comp G) ρ β where
  obj_eq x p := congrArg G.obj (h.obj_eq x p)
  map_heq x y p q u := by
    have key {a b a' b' : D} (ha : a = a') (hb : b = b') {A : (x ⟶ y) ⥤ (a ⟶ b)}
        {A' : (x ⟶ y) ⥤ (a' ⟶ b')} (hA : A ≍ A') :
        A ⋙ G.mapFunctor a b ≍ A' ⋙ G.mapFunctor a' b' := by
      subst ha hb hA
      rfl
    exact key (h.obj_eq x p) (h.obj_eq y q) (h.map_heq x y u)
  comp_heq {x y z f g _} c {p q r u v w} e e' := by
    have key {a b d a' b' d' : D} (ha : a = a') (hb : b = b') (hd : d = d') {i : a ⟶ b}
        {j : b ⟶ d} {l : a ⟶ d} {i' : a' ⟶ b'} {j' : b' ⟶ d'} {l' : a' ⟶ d'} (hi : i ≍ i')
        (hj : j ≍ j') (hl : l ≍ l') {θ : i ≫ j ≅ l} {θ' : i' ≫ j' ≅ l'} (hθ : θ ≍ θ') :
        (G.mapComp i j).symm ≪≫ G.map₂Iso θ ≍ (G.mapComp i' j').symm ≪≫ G.map₂Iso θ' := by
      subst ha hb hd hi hj hl hθ
      rfl
    rw [valueComp_comp, valueComp_comp]
    exact key (h.obj_eq x p) (h.obj_eq y q) (h.obj_eq z r) (h.map_obj_heq f u) (h.map_obj_heq g v)
      (h.map_obj_heq _ w) (h.comp_heq c e e')

end Comp

end BaseChange

end ComparisonTheorems.TCPresentation
