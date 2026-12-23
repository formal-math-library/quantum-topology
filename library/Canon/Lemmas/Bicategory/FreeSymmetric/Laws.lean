/-
The laws of pseudofunctors, strong transformations and adjoint equivalences of pseudofunctors,
as predicates on their components.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Componentwise laws of pseudofunctors and of their adjoint equivalences

A pseudofunctor, a strong transformation and an adjoint equivalence in the bicategory of
pseudofunctors are each given by components and by laws on these components. This file states
the laws as predicates on the bare components, and builds the structures from them.

* `BicategoryLaws B wl wr α α' l l' ρ ρ'`: the laws of a bicategory, and `Bicategory.ofLaws`.
* `PseudofunctorLaws F mapId mapComp`: the laws of a pseudofunctor.
* `StrongTransLaws app nat`: the laws of a strong transformation.
* `mateNat nat u c`: the mate of a family of naturality cells.
* `AdjointEquivalenceLaws app nat app' nat' u c`: the laws of an adjoint equivalence of
  pseudofunctors, and `Equivalence.ofLaws`, the adjoint equivalence that they give.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

/-- The laws of a bicategory, for a type `B` with 1-cells and 2-cells, their identities and
compositions, whiskerings `wl` and `wr`, and 2-cells `α`, `l`, `ρ` (associator and unitors) with
`α'`, `l'`, `ρ'` (their inverses). -/
def BicategoryLaws (B : Type u₁) [CategoryStruct.{v₁} B] [∀ a b : B, CategoryStruct.{w₁} (a ⟶ b)]
    (wl : ∀ ⦃a b c : B⦄ (f : a ⟶ b) ⦃g h : b ⟶ c⦄, (g ⟶ h) → (f ≫ g ⟶ f ≫ h))
    (wr : ∀ ⦃a b c : B⦄ ⦃f g : a ⟶ b⦄, (f ⟶ g) → ∀ h : b ⟶ c, f ≫ h ⟶ g ≫ h)
    (α : ∀ ⦃a b c d : B⦄ (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d), (f ≫ g) ≫ h ⟶ f ≫ g ≫ h)
    (α' : ∀ ⦃a b c d : B⦄ (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d), f ≫ g ≫ h ⟶ (f ≫ g) ≫ h)
    (l : ∀ ⦃a b : B⦄ (f : a ⟶ b), 𝟙 a ≫ f ⟶ f) (l' : ∀ ⦃a b : B⦄ (f : a ⟶ b), f ⟶ 𝟙 a ≫ f)
    (ρ : ∀ ⦃a b : B⦄ (f : a ⟶ b), f ≫ 𝟙 b ⟶ f) (ρ' : ∀ ⦃a b : B⦄ (f : a ⟶ b), f ⟶ f ≫ 𝟙 b) :
    Prop :=
  (∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄ (η : f ⟶ g), 𝟙 f ≫ η = η ∧ η ≫ 𝟙 g = η) ∧
  (∀ ⦃a b : B⦄ ⦃f g h k : a ⟶ b⦄ (η : f ⟶ g) (θ : g ⟶ h) (κ : h ⟶ k),
    (η ≫ θ) ≫ κ = η ≫ θ ≫ κ) ∧
  (∀ ⦃a b c d : B⦄ (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    α f g h ≫ α' f g h = 𝟙 _ ∧ α' f g h ≫ α f g h = 𝟙 _) ∧
  (∀ ⦃a b : B⦄ (f : a ⟶ b),
    (l f ≫ l' f = 𝟙 _ ∧ l' f ≫ l f = 𝟙 _) ∧ ρ f ≫ ρ' f = 𝟙 _ ∧ ρ' f ≫ ρ f = 𝟙 _) ∧
  (∀ ⦃a b c : B⦄ (f : a ⟶ b) (g : b ⟶ c), wl f (𝟙 g) = 𝟙 (f ≫ g) ∧ wr (𝟙 f) g = 𝟙 (f ≫ g)) ∧
  (∀ ⦃a b c : B⦄ (f : a ⟶ b) ⦃g h i : b ⟶ c⦄ (η : g ⟶ h) (θ : h ⟶ i),
    wl f (η ≫ θ) = wl f η ≫ wl f θ) ∧
  (∀ ⦃a b c : B⦄ ⦃f g h : a ⟶ b⦄ (η : f ⟶ g) (θ : g ⟶ h) (i : b ⟶ c),
    wr (η ≫ θ) i = wr η i ≫ wr θ i) ∧
  (∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄ (η : f ⟶ g),
    wl (𝟙 a) η = l f ≫ η ≫ l' g ∧ wr η (𝟙 b) = ρ f ≫ η ≫ ρ' g) ∧
  (∀ ⦃a b c d : B⦄ (f : a ⟶ b) (g : b ⟶ c) ⦃h h' : c ⟶ d⦄ (η : h ⟶ h'),
    wl (f ≫ g) η = α f g h ≫ wl f (wl g η) ≫ α' f g h') ∧
  (∀ ⦃a b c d : B⦄ ⦃f f' : a ⟶ b⦄ (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d),
    wr η (g ≫ h) = α' f g h ≫ wr (wr η g) h ≫ α f' g h) ∧
  (∀ ⦃a b c d : B⦄ (f : a ⟶ b) ⦃g g' : b ⟶ c⦄ (η : g ⟶ g') (h : c ⟶ d),
    wr (wl f η) h = α f g h ≫ wl f (wr η h) ≫ α' f g' h) ∧
  (∀ ⦃a b c : B⦄ ⦃f g : a ⟶ b⦄ ⦃h i : b ⟶ c⦄ (η : f ⟶ g) (θ : h ⟶ i),
    wl f θ ≫ wr η i = wr η h ≫ wl g θ) ∧
  (∀ ⦃a b c d e : B⦄ (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e),
    wr (α f g h) i ≫ α f (g ≫ h) i ≫ wl f (α g h i) = α (f ≫ g) h i ≫ α f g (h ≫ i)) ∧
  ∀ ⦃a b c : B⦄ (f : a ⟶ b) (g : b ⟶ c), α f (𝟙 b) g ≫ wl f (l g) = wr (ρ f) g

section

variable {B : Type u₁} [CategoryStruct.{v₁} B] [∀ a b : B, CategoryStruct.{w₁} (a ⟶ b)]
  {wl : ∀ ⦃a b c : B⦄ (f : a ⟶ b) ⦃g h : b ⟶ c⦄, (g ⟶ h) → (f ≫ g ⟶ f ≫ h)}
  {wr : ∀ ⦃a b c : B⦄ ⦃f g : a ⟶ b⦄, (f ⟶ g) → ∀ h : b ⟶ c, f ≫ h ⟶ g ≫ h}
  {α : ∀ ⦃a b c d : B⦄ (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d), (f ≫ g) ≫ h ⟶ f ≫ g ≫ h}
  {α' : ∀ ⦃a b c d : B⦄ (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d), f ≫ g ≫ h ⟶ (f ≫ g) ≫ h}
  {l : ∀ ⦃a b : B⦄ (f : a ⟶ b), 𝟙 a ≫ f ⟶ f} {l' : ∀ ⦃a b : B⦄ (f : a ⟶ b), f ⟶ 𝟙 a ≫ f}
  {ρ : ∀ ⦃a b : B⦄ (f : a ⟶ b), f ≫ 𝟙 b ⟶ f} {ρ' : ∀ ⦃a b : B⦄ (f : a ⟶ b), f ⟶ f ≫ 𝟙 b}

/-- The categories of 1-cells and 2-cells of a bicategory given by its laws. -/
@[reducible]
def homCategoryOfLaws (h : BicategoryLaws B wl wr α α' l l' ρ ρ') (a b : B) :
    Category.{w₁} (a ⟶ b) where
  id_comp η := (h.1 η).1
  comp_id η := (h.1 η).2
  assoc η θ κ := h.2.1 η θ κ

/-- The bicategory with given compositions, whiskerings, associator and unitors, from its
laws. -/
@[reducible]
def ofLaws (h : BicategoryLaws B wl wr α α' l l' ρ ρ') : Bicategory.{w₁, v₁} B :=
  letI := homCategoryOfLaws h
  { homCategory := homCategoryOfLaws h
    whiskerLeft := fun f _ _ η => wl f η
    whiskerRight := fun η k => wr η k
    associator := fun f g k => ⟨α f g k, α' f g k, (h.2.2.1 f g k).1, (h.2.2.1 f g k).2⟩
    leftUnitor := fun f => ⟨l f, l' f, (h.2.2.2.1 f).1.1, (h.2.2.2.1 f).1.2⟩
    rightUnitor := fun f => ⟨ρ f, ρ' f, (h.2.2.2.1 f).2.1, (h.2.2.2.1 f).2.2⟩
    whiskerLeft_id := fun f g => (h.2.2.2.2.1 f g).1
    whiskerLeft_comp := fun f _ _ _ η θ => h.2.2.2.2.2.1 f η θ
    id_whiskerLeft := fun η => (h.2.2.2.2.2.2.2.1 η).1
    comp_whiskerLeft := fun f g _ _ η => h.2.2.2.2.2.2.2.2.1 f g η
    id_whiskerRight := fun f g => (h.2.2.2.2.1 f g).2
    comp_whiskerRight := fun η θ i => h.2.2.2.2.2.2.1 η θ i
    whiskerRight_id := fun η => (h.2.2.2.2.2.2.2.1 η).2
    whiskerRight_comp := fun η g k => h.2.2.2.2.2.2.2.2.2.1 η g k
    whisker_assoc := fun f _ _ η k => h.2.2.2.2.2.2.2.2.2.2.1 f η k
    whisker_exchange := fun η θ => h.2.2.2.2.2.2.2.2.2.2.2.1 η θ
    pentagon := fun f g k i => h.2.2.2.2.2.2.2.2.2.2.2.2.1 f g k i
    triangle := fun f g => h.2.2.2.2.2.2.2.2.2.2.2.2.2 f g }

end

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The laws of a pseudofunctor, for maps `F` on objects, 1-cells and 2-cells with comparison
cells `mapId` and `mapComp`. -/
def PseudofunctorLaws (F : PrelaxFunctorStruct B C) (mapId : ∀ a : B, F.map (𝟙 a) ≅ 𝟙 (F.obj a))
    (mapComp : ∀ ⦃a b c : B⦄ (f : a ⟶ b) (g : b ⟶ c), F.map (f ≫ g) ≅ F.map f ≫ F.map g) :
    Prop :=
  (∀ ⦃a b : B⦄ (f : a ⟶ b), F.map₂ (𝟙 f) = 𝟙 (F.map f)) ∧
  (∀ ⦃a b : B⦄ ⦃f g h : a ⟶ b⦄ (η : f ⟶ g) (θ : g ⟶ h), F.map₂ (η ≫ θ) = F.map₂ η ≫ F.map₂ θ) ∧
  (∀ ⦃a b c : B⦄ (f : a ⟶ b) ⦃g h : b ⟶ c⦄ (η : g ⟶ h),
    F.map₂ (f ◁ η) = (mapComp f g).hom ≫ F.map f ◁ F.map₂ η ≫ (mapComp f h).inv) ∧
  (∀ ⦃a b c : B⦄ ⦃f g : a ⟶ b⦄ (η : f ⟶ g) (h : b ⟶ c),
    F.map₂ (η ▷ h) = (mapComp f h).hom ≫ F.map₂ η ▷ F.map h ≫ (mapComp g h).inv) ∧
  (∀ ⦃a b c d : B⦄ (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    F.map₂ (α_ f g h).hom = (mapComp (f ≫ g) h).hom ≫ (mapComp f g).hom ▷ F.map h ≫
      (α_ (F.map f) (F.map g) (F.map h)).hom ≫ F.map f ◁ (mapComp g h).inv ≫
      (mapComp f (g ≫ h)).inv) ∧
  (∀ ⦃a b : B⦄ (f : a ⟶ b),
    F.map₂ (λ_ f).hom = (mapComp (𝟙 a) f).hom ≫ (mapId a).hom ▷ F.map f ≫ (λ_ (F.map f)).hom) ∧
  ∀ ⦃a b : B⦄ (f : a ⟶ b),
    F.map₂ (ρ_ f).hom = (mapComp f (𝟙 b)).hom ≫ F.map f ◁ (mapId b).hom ≫ (ρ_ (F.map f)).hom

variable {F G : B ⥤ᵖ C}

/-- The laws of a strong transformation `F ⟶ G`, for components `app` with naturality cells
`nat`. -/
def StrongTransLaws (app : ∀ a : B, F.obj a ⟶ G.obj a)
    (nat : ∀ ⦃a b : B⦄ (f : a ⟶ b), F.map f ≫ app b ≅ app a ≫ G.map f) : Prop :=
  (∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄ (η : f ⟶ g),
    F.map₂ η ▷ app b ≫ (nat g).hom = (nat f).hom ≫ app a ◁ G.map₂ η) ∧
  (∀ a : B, (nat (𝟙 a)).hom ≫ app a ◁ (G.mapId a).hom =
    (F.mapId a).hom ▷ app a ≫ (λ_ (app a)).hom ≫ (ρ_ (app a)).inv) ∧
  ∀ ⦃a b c : B⦄ (f : a ⟶ b) (g : b ⟶ c), (nat (f ≫ g)).hom ≫ app a ◁ (G.mapComp f g).hom =
    (F.mapComp f g).hom ▷ app c ≫ (α_ _ _ _).hom ≫ F.map f ◁ (nat g).hom ≫ (α_ _ _ _).inv ≫
      (nat f).hom ▷ G.map g ≫ (α_ _ _ _).hom

/-- The mate of the naturality cells `nat` of components `app` along units `u` and counits `c`:
naturality cells for the inverse components `app'`. -/
def mateNat {app : ∀ a : B, F.obj a ⟶ G.obj a} {app' : ∀ a : B, G.obj a ⟶ F.obj a}
    (nat : ∀ ⦃a b : B⦄ (f : a ⟶ b), F.map f ≫ app b ≅ app a ≫ G.map f)
    (u : ∀ a : B, 𝟙 (F.obj a) ≅ app a ≫ app' a) (c : ∀ a : B, app' a ≫ app a ≅ 𝟙 (G.obj a))
    ⦃a b : B⦄ (f : a ⟶ b) : G.map f ≫ app' b ≅ app' a ≫ F.map f :=
  (λ_ _).symm ≪≫ whiskerRightIso (c a).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (app' a) ((α_ _ _ _).symm ≪≫ whiskerRightIso (nat f).symm (app' b) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso (F.map f) (u b).symm ≪≫ ρ_ _)

/-- The laws of an adjoint equivalence `F ≌ G` of pseudofunctors, for components `app`, `app'`
with naturality cells `nat`, `nat'`, units `u` and counits `c`: both families are strong
transformations, the units and the counits are modifications, and the triangle identity holds
at each object. -/
def AdjointEquivalenceLaws (app : ∀ a : B, F.obj a ⟶ G.obj a)
    (nat : ∀ ⦃a b : B⦄ (f : a ⟶ b), F.map f ≫ app b ≅ app a ≫ G.map f)
    (app' : ∀ a : B, G.obj a ⟶ F.obj a)
    (nat' : ∀ ⦃a b : B⦄ (f : a ⟶ b), G.map f ≫ app' b ≅ app' a ≫ F.map f)
    (u : ∀ a : B, 𝟙 (F.obj a) ≅ app a ≫ app' a) (c : ∀ a : B, app' a ≫ app a ≅ 𝟙 (G.obj a)) :
    Prop :=
  StrongTransLaws app nat ∧ StrongTransLaws app' nat' ∧
  (∀ ⦃a b : B⦄ (f : a ⟶ b), F.map f ◁ (u b).hom ≫ (pasteNat (nat f) (nat' f)).hom =
    (idNat (F.map f)).hom ≫ (u a).hom ▷ F.map f) ∧
  (∀ ⦃a b : B⦄ (f : a ⟶ b), G.map f ◁ (c b).hom ≫ (idNat (G.map f)).hom =
    (pasteNat (nat' f) (nat f)).hom ≫ (c a).hom ▷ G.map f) ∧
  ∀ a : B, leftZigzagIso (u a) (c a) = λ_ (app a) ≪≫ (ρ_ (app a)).symm

/-- The adjoint equivalence of pseudofunctors with given components, from its laws. -/
def Equivalence.ofLaws {app : ∀ a : B, F.obj a ⟶ G.obj a}
    {nat : ∀ ⦃a b : B⦄ (f : a ⟶ b), F.map f ≫ app b ≅ app a ≫ G.map f}
    {app' : ∀ a : B, G.obj a ⟶ F.obj a}
    {nat' : ∀ ⦃a b : B⦄ (f : a ⟶ b), G.map f ≫ app' b ≅ app' a ≫ F.map f}
    {u : ∀ a : B, 𝟙 (F.obj a) ≅ app a ≫ app' a} {c : ∀ a : B, app' a ≫ app a ≅ 𝟙 (G.obj a)}
    (h : AdjointEquivalenceLaws app nat app' nat' u c) : F ≌ G where
  hom := ⟨app, @nat, @h.1.1, h.1.2.1, @h.1.2.2⟩
  inv := ⟨app', @nat', @h.2.1.1, h.2.1.2.1, @h.2.1.2.2⟩
  unit := Pseudofunctor.StrongTrans.isoMk u @h.2.2.1
  counit := Pseudofunctor.StrongTrans.isoMk c @h.2.2.2.1
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun a =>
    congrArg Iso.hom (h.2.2.2.2 a))

/-- The adjoint equivalence `b ≌ a` with the 1-cells of `e : a ≌ b` exchanged and its unit and
counit inverted. -/
def Equivalence.reverse {a b : B} (e : a ≌ b) : b ≌ a where
  hom := e.inv
  inv := e.hom
  unit := e.counit.symm
  counit := e.unit.symm
  left_triangle := by rw [← rightZigzagIso_symm, e.right_triangle]; rfl

/-- From `m : r ≫ x ≅ 𝟙` and `e : 𝟙 ≅ y ≫ r`, the 2-isomorphism `x ≅ y`. -/
def isoOfLeftInverse {a b : B} {r : a ⟶ b} {x y : b ⟶ a} (m : r ≫ x ≅ 𝟙 a) (e : 𝟙 b ≅ y ≫ r) :
    x ≅ y :=
  (λ_ x).symm ≪≫ whiskerRightIso e x ≪≫ α_ y r x ≪≫ whiskerLeftIso y m ≪≫ ρ_ y

/-- From `m : x ≫ r ≅ 𝟙` and `e : 𝟙 ≅ r ≫ y`, the 2-isomorphism `x ≅ y`. -/
def isoOfRightInverse {a b : B} {r : b ⟶ a} {x y : a ⟶ b} (m : x ≫ r ≅ 𝟙 a) (e : 𝟙 b ≅ r ≫ y) :
    x ≅ y :=
  (ρ_ x).symm ≪≫ whiskerLeftIso x e ≪≫ (α_ x r y).symm ≪≫ whiskerRightIso m y ≪≫ λ_ y

end CategoryTheory.Bicategory
