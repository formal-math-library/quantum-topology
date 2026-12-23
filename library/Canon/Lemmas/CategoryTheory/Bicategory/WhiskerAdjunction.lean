/-
Composition with an adjoint 1-morphism of a bicategory is an adjoint functor.
-/
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Composing with a pair of adjoint 1-morphisms

Let `f ⊣ g` be an adjunction in a bicategory, with `f : x ⟶ y` and `g : y ⟶ x`.  Then for every
object `z` the functor `h ↦ h ≫ f` from `z ⟶ x` to `z ⟶ y` is left adjoint to `k ↦ k ≫ g`, and
for every object `w` the functor `k ↦ g ≫ k` from `x ⟶ w` to `y ⟶ w` is left adjoint to
`h ↦ f ≫ h`.  The units and counits are those of `f ⊣ g`, whiskered.

## Main definitions

* `CategoryTheory.Bicategory.Adjunction.postcompAdj`: `postcomp z f ⊣ postcomp z g`.
* `CategoryTheory.Bicategory.Adjunction.precompAdj`: `precomp w g ⊣ precomp w f`.

## Main results

* `CategoryTheory.Bicategory.isLeftAdjoint_postcomp`,
  `CategoryTheory.Bicategory.isLeftAdjoint_precomp`: composing on the right with a left adjoint,
  or on the left with a right adjoint, is a left adjoint functor.
* `CategoryTheory.Bicategory.Adjunction.existsUnique_whiskerRight_comp_counit`,
  `CategoryTheory.Bicategory.Adjunction.existsUnique_whiskerLeft_comp_counit`: the universal
  properties of the whiskered counits.
* `CategoryTheory.Bicategory.Adjunction.unit_whiskerRight_comp_counit` and the three lemmas after
  it: the unit of `f ⊣ g` and the counit on the middle factor act on `f` and on `g` through the
  whiskered counit.
* `CategoryTheory.Bicategory.Adjunction.comp_eq_unit_of_whiskerRight` and the three lemmas after
  it: a unit and a product which act in this way are the unit of `f ⊣ g` and the counit on the
  middle factor.
* `CategoryTheory.Bicategory.existsUnique_iso_of_universal_whiskerRight`,
  `CategoryTheory.Bicategory.existsUnique_iso_of_universal_whiskerLeft`: a universal 2-morphism
  `A ≫ f ⟶ k`, or `f ≫ A ⟶ k`, determines `A` up to a unique isomorphism.
-/

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {x y : B} {f : x ⟶ y} {g : y ⟶ x}

/-- Composing on the right with a left adjoint `f` is left adjoint to composing on the right
with its right adjoint `g`.  The unit at `h` is `h ⟶ h ≫ 𝟙 ⟶ h ≫ f ≫ g`, and the counit at `k`
is `k ≫ g ≫ f ⟶ k ≫ 𝟙 ⟶ k`. -/
def postcompAdj (adj : f ⊣ g) (z : B) : postcomp z f ⊣ postcomp z g where
  unit :=
    { app := fun h => (ρ_ h).inv ≫ h ◁ adj.unit ≫ (α_ h f g).inv
      naturality := fun h h' φ => by
        change φ ≫ _ = _ ≫ (φ ▷ f) ▷ g
        calc _ = 𝟙 _ ⊗≫ (φ ▷ 𝟙 x ≫ h' ◁ adj.unit) ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 _ ⊗≫ (h ◁ adj.unit ≫ φ ▷ (f ≫ g)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
          _ = _ := by bicategory }
  counit :=
    { app := fun k => (α_ k g f).hom ≫ k ◁ adj.counit ≫ (ρ_ k).hom
      naturality := fun k k' φ => by
        change (φ ▷ g) ▷ f ≫ _ = _ ≫ φ
        calc _ = 𝟙 _ ⊗≫ (φ ▷ (g ≫ f) ≫ k' ◁ adj.counit) ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 _ ⊗≫ (k ◁ adj.counit ≫ φ ▷ 𝟙 y) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
          _ = _ := by bicategory }
  left_triangle_components := fun h => by
    change ((ρ_ h).inv ≫ h ◁ adj.unit ≫ (α_ h f g).inv) ▷ f ≫
      (α_ (h ≫ f) g f).hom ≫ (h ≫ f) ◁ adj.counit ≫ (ρ_ (h ≫ f)).hom = 𝟙 (h ≫ f)
    calc _ = 𝟙 _ ⊗≫ h ◁ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
          simp only [leftZigzag]; bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory
  right_triangle_components := fun k => by
    change ((ρ_ (k ≫ g)).inv ≫ (k ≫ g) ◁ adj.unit ≫ (α_ (k ≫ g) f g).inv) ≫
      ((α_ k g f).hom ≫ k ◁ adj.counit ≫ (ρ_ k).hom) ▷ g = 𝟙 (k ≫ g)
    calc _ = 𝟙 _ ⊗≫ k ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
          simp only [rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory

/-- The counit of `postcompAdj` at `k` is the counit of `f ⊣ g` whiskered by `k`. -/
theorem postcompAdj_counit_app (adj : f ⊣ g) (z : B) (k : z ⟶ y) :
    (adj.postcompAdj z).counit.app k = (α_ k g f).hom ≫ k ◁ adj.counit ≫ (ρ_ k).hom :=
  rfl

/-- The unit of `postcompAdj` at `h` is the unit of `f ⊣ g` whiskered by `h`. -/
theorem postcompAdj_unit_app (adj : f ⊣ g) (z : B) (h : z ⟶ x) :
    (adj.postcompAdj z).unit.app h = (ρ_ h).inv ≫ h ◁ adj.unit ≫ (α_ h f g).inv :=
  rfl

/-- Composing on the left with a right adjoint `g` is left adjoint to composing on the left
with its left adjoint `f`.  The unit at `k` is `k ⟶ 𝟙 ≫ k ⟶ f ≫ g ≫ k`, and the counit at `h`
is `g ≫ f ≫ h ⟶ 𝟙 ≫ h ⟶ h`. -/
def precompAdj (adj : f ⊣ g) (w : B) : precomp w g ⊣ precomp w f where
  unit :=
    { app := fun k => (λ_ k).inv ≫ adj.unit ▷ k ≫ (α_ f g k).hom
      naturality := fun k k' φ => by
        change φ ≫ _ = _ ≫ f ◁ g ◁ φ
        calc _ = 𝟙 _ ⊗≫ (𝟙 x ◁ φ ≫ adj.unit ▷ k') ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 _ ⊗≫ (adj.unit ▷ k ≫ (f ≫ g) ◁ φ) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
          _ = _ := by bicategory }
  counit :=
    { app := fun h => (α_ g f h).inv ≫ adj.counit ▷ h ≫ (λ_ h).hom
      naturality := fun h h' φ => by
        change g ◁ f ◁ φ ≫ _ = _ ≫ φ
        calc _ = 𝟙 _ ⊗≫ ((g ≫ f) ◁ φ ≫ adj.counit ▷ h') ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 _ ⊗≫ (adj.counit ▷ h ≫ 𝟙 y ◁ φ) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
          _ = _ := by bicategory }
  left_triangle_components := fun k => by
    change g ◁ ((λ_ k).inv ≫ adj.unit ▷ k ≫ (α_ f g k).hom) ≫
      (α_ g f (g ≫ k)).inv ≫ adj.counit ▷ (g ≫ k) ≫ (λ_ (g ≫ k)).hom = 𝟙 (g ≫ k)
    calc _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ k ⊗≫ 𝟙 _ := by
          simp only [rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory
  right_triangle_components := fun h => by
    change ((λ_ (f ≫ h)).inv ≫ adj.unit ▷ (f ≫ h) ≫ (α_ f g (f ≫ h)).hom) ≫
      f ◁ ((α_ g f h).inv ≫ adj.counit ▷ h ≫ (λ_ h).hom) = 𝟙 (f ≫ h)
    calc _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ▷ h ⊗≫ 𝟙 _ := by
          simp only [leftZigzag]; bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory

/-- The counit of `precompAdj` at `h` is the counit of `f ⊣ g` whiskered by `h`. -/
theorem precompAdj_counit_app (adj : f ⊣ g) (w : B) (h : y ⟶ w) :
    (adj.precompAdj w).counit.app h = (α_ g f h).inv ≫ adj.counit ▷ h ≫ (λ_ h).hom :=
  rfl

/-- The unit of `precompAdj` at `k` is the unit of `f ⊣ g` whiskered by `k`. -/
theorem precompAdj_unit_app (adj : f ⊣ g) (w : B) (k : x ⟶ w) :
    (adj.precompAdj w).unit.app k = (λ_ k).inv ≫ adj.unit ▷ k ≫ (α_ f g k).hom :=
  rfl

/-- The universal property of the counit of `f ⊣ g` whiskered on the left: a 2-morphism
`a ≫ f ⟶ k` is `ψ ▷ f` followed by `k ≫ g ≫ f ⟶ k`, for one 2-morphism `ψ : a ⟶ k ≫ g`. -/
theorem existsUnique_whiskerRight_comp_counit (adj : f ⊣ g) {z : B} {a : z ⟶ x} {k : z ⟶ y}
    (φ : a ≫ f ⟶ k) :
    ∃! ψ : a ⟶ k ≫ g, ψ ▷ f ≫ (α_ k g f).hom ≫ k ◁ adj.counit ≫ (ρ_ k).hom = φ := by
  refine ⟨(adj.postcompAdj z).homEquiv a k φ, ?_, fun ψ hψ => ?_⟩
  · have h := ((adj.postcompAdj z).homEquiv a k).symm_apply_apply φ
    rwa [CategoryTheory.Adjunction.homEquiv_counit] at h
  · exact ((adj.postcompAdj z).eq_homEquiv_apply φ ψ).2
      (((adj.postcompAdj z).homEquiv_counit (g := ψ)).trans hψ)

/-- The universal property of the counit of `f ⊣ g` whiskered on the right: a 2-morphism
`g ≫ a ⟶ h` is `g ◁ ψ` followed by `g ≫ f ≫ h ⟶ h`, for one 2-morphism `ψ : a ⟶ f ≫ h`. -/
theorem existsUnique_whiskerLeft_comp_counit (adj : f ⊣ g) {w : B} {a : x ⟶ w} {h : y ⟶ w}
    (φ : g ≫ a ⟶ h) :
    ∃! ψ : a ⟶ f ≫ h, g ◁ ψ ≫ (α_ g f h).inv ≫ adj.counit ▷ h ≫ (λ_ h).hom = φ := by
  refine ⟨(adj.precompAdj w).homEquiv a h φ, ?_, fun ψ hψ => ?_⟩
  · have e := ((adj.precompAdj w).homEquiv a h).symm_apply_apply φ
    rwa [CategoryTheory.Adjunction.homEquiv_counit] at e
  · exact ((adj.precompAdj w).eq_homEquiv_apply φ ψ).2
      (((adj.precompAdj w).homEquiv_counit (g := ψ)).trans hψ)

/-- The unit of `f ⊣ g` acts on `f` as the identity: `𝟙 ≫ f ⟶ f ≫ g ≫ f ⟶ f` is the unitor. -/
theorem unit_whiskerRight_comp_counit (adj : f ⊣ g) :
    adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom = (λ_ f).hom := by
  calc _ = leftZigzag adj.unit adj.counit ≫ (ρ_ f).hom := by
        simp only [leftZigzag]; bicategory
    _ = _ := by rw [adj.left_triangle]; simp

/-- The unit of `f ⊣ g` acts on `g` as the identity: `g ≫ 𝟙 ⟶ g ≫ f ≫ g ⟶ g` is the unitor. -/
theorem whiskerLeft_unit_comp_counit (adj : f ⊣ g) :
    g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom = (ρ_ g).hom := by
  calc _ = rightZigzag adj.unit adj.counit ≫ (λ_ g).hom := by
        simp only [rightZigzag]; bicategory
    _ = _ := by rw [adj.right_triangle]; simp

/-- The counit on the middle factor of `(f ≫ g) ≫ (f ≫ g)` acts on `f` through the whiskered
counit: acting with the product is acting twice. -/
theorem counit_middle_whiskerRight_comp_counit (adj : f ⊣ g) :
    ((α_ f g (f ≫ g)).hom ≫ f ◁ (α_ g f g).inv ≫ f ◁ adj.counit ▷ g ≫ f ◁ (λ_ g).hom) ▷ f ≫
        (α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom =
      (α_ (f ≫ g) (f ≫ g) f).hom ≫
        (f ≫ g) ◁ ((α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom) ≫
          (α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom := by
  calc _ = 𝟙 _ ⊗≫ f ◁ (adj.counit ▷ (g ≫ f) ≫ 𝟙 y ◁ adj.counit) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ ((g ≫ f) ◁ adj.counit ≫ adj.counit ▷ 𝟙 y) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- The counit on the middle factor of `(f ≫ g) ≫ (f ≫ g)` acts on `g` through the whiskered
counit: acting with the product is acting twice. -/
theorem whiskerLeft_counit_middle_comp_counit (adj : f ⊣ g) :
    g ◁ ((α_ f g (f ≫ g)).hom ≫ f ◁ (α_ g f g).inv ≫ f ◁ adj.counit ▷ g ≫ f ◁ (λ_ g).hom) ≫
        (α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom =
      (α_ g (f ≫ g) (f ≫ g)).inv ≫
        ((α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom) ▷ (f ≫ g) ≫
          (α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom := by
  calc _ = 𝟙 _ ⊗≫ ((g ≫ f) ◁ adj.counit ≫ adj.counit ▷ 𝟙 y) ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (adj.counit ▷ (g ≫ f) ≫ 𝟙 y ◁ adj.counit) ▷ g ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- A 2-morphism `u : 𝟙 ⟶ E` which acts on `f` as the identity, through an action of `E` on `f`
which is the whiskered counit along `e : E ⟶ f ≫ g`, is carried by `e` to the unit of
`f ⊣ g`. -/
theorem comp_eq_unit_of_whiskerRight (adj : f ⊣ g) {E : x ⟶ x} {ev : E ≫ f ⟶ f}
    (e : E ⟶ f ≫ g) (he : e ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom = ev)
    {u : 𝟙 x ⟶ E} (hu : u ▷ f ≫ ev = (λ_ f).hom) : u ≫ e = adj.unit := by
  refine (adj.existsUnique_whiskerRight_comp_counit (λ_ f).hom).unique ?_
    adj.unit_whiskerRight_comp_counit
  rw [comp_whiskerRight, Category.assoc, he, hu]

/-- A 2-morphism `m : E ≫ E ⟶ E` which acts on `f` as two actions, for an action of `E` on `f`
which is the whiskered counit along `e : E ⟶ f ≫ g`, is carried by `e` to the counit on the
middle factor of `(f ≫ g) ≫ (f ≫ g)`. -/
theorem comp_eq_counit_middle_of_whiskerRight (adj : f ⊣ g) {E : x ⟶ x} {ev : E ≫ f ⟶ f}
    (e : E ⟶ f ≫ g) (he : e ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom = ev)
    {m : E ≫ E ⟶ E} (hm : m ▷ f ≫ ev = (α_ E E f).hom ≫ E ◁ ev ≫ ev) :
    m ≫ e = (e ▷ E ≫ (f ≫ g) ◁ e) ≫ (α_ f g (f ≫ g)).hom ≫ f ◁ (α_ g f g).inv ≫
      f ◁ adj.counit ▷ g ≫ f ◁ (λ_ g).hom := by
  refine (adj.existsUnique_whiskerRight_comp_counit
    ((α_ E E f).hom ≫ E ◁ ev ≫ ev)).unique ?_ ?_
  · rw [comp_whiskerRight, Category.assoc, he, hm]
  · rw [comp_whiskerRight, Category.assoc, adj.counit_middle_whiskerRight_comp_counit,
      comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      associator_naturality_left_assoc, ← whiskerLeft_comp_assoc, he, ← whisker_exchange_assoc,
      he]

/-- A 2-morphism `u : 𝟙 ⟶ E` which acts on `g` as the identity, through an action of `E` on `g`
which is the whiskered counit along `e : E ⟶ f ≫ g`, is carried by `e` to the unit of
`f ⊣ g`. -/
theorem comp_eq_unit_of_whiskerLeft (adj : f ⊣ g) {E : x ⟶ x} {ev : g ≫ E ⟶ g}
    (e : E ⟶ f ≫ g) (he : g ◁ e ≫ (α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom = ev)
    {u : 𝟙 x ⟶ E} (hu : g ◁ u ≫ ev = (ρ_ g).hom) : u ≫ e = adj.unit := by
  refine (adj.existsUnique_whiskerLeft_comp_counit (ρ_ g).hom).unique ?_
    adj.whiskerLeft_unit_comp_counit
  rw [whiskerLeft_comp, Category.assoc, he, hu]

/-- A 2-morphism `m : E ≫ E ⟶ E` which acts on `g` as two actions, for an action of `E` on `g`
which is the whiskered counit along `e : E ⟶ f ≫ g`, is carried by `e` to the counit on the
middle factor of `(f ≫ g) ≫ (f ≫ g)`. -/
theorem comp_eq_counit_middle_of_whiskerLeft (adj : f ⊣ g) {E : x ⟶ x} {ev : g ≫ E ⟶ g}
    (e : E ⟶ f ≫ g) (he : g ◁ e ≫ (α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom = ev)
    {m : E ≫ E ⟶ E} (hm : g ◁ m ≫ ev = (α_ g E E).inv ≫ ev ▷ E ≫ ev) :
    m ≫ e = (e ▷ E ≫ (f ≫ g) ◁ e) ≫ (α_ f g (f ≫ g)).hom ≫ f ◁ (α_ g f g).inv ≫
      f ◁ adj.counit ▷ g ≫ f ◁ (λ_ g).hom := by
  refine (adj.existsUnique_whiskerLeft_comp_counit
    ((α_ g E E).inv ≫ ev ▷ E ≫ ev)).unique ?_ ?_
  · rw [whiskerLeft_comp, Category.assoc, he, hm]
  · rw [whiskerLeft_comp, Category.assoc, adj.whiskerLeft_counit_middle_comp_counit,
      whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
      associator_inv_naturality_middle_assoc, whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, he]

end CategoryTheory.Bicategory.Adjunction

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {x y : B}

/-- Composing on the right with a 1-morphism which has a right adjoint is a left adjoint
functor. -/
instance isLeftAdjoint_postcomp (f : x ⟶ y) [IsLeftAdjoint f] (z : B) :
    (postcomp z f).IsLeftAdjoint :=
  ((Adjunction.ofIsLeftAdjoint f).postcompAdj z).isLeftAdjoint

/-- Composing on the left with a 1-morphism which has a left adjoint is a left adjoint
functor. -/
instance isLeftAdjoint_precomp (f : x ⟶ y) [IsRightAdjoint f] (w : B) :
    (precomp w f).IsLeftAdjoint :=
  ((Adjunction.ofIsRightAdjoint f).precompAdj w).isLeftAdjoint

/-- Two 2-morphisms `A ≫ f ⟶ k` and `A' ≫ f ⟶ k`, through each of which every 2-morphism
`a ≫ f ⟶ k` factors uniquely, differ by exactly one isomorphism `A ≅ A'`. -/
theorem existsUnique_iso_of_universal_whiskerRight {f : x ⟶ y} {z : B} {k : z ⟶ y}
    {A A' : z ⟶ x} (act : A ≫ f ⟶ k) (act' : A' ≫ f ⟶ k)
    (h : ∀ (a : z ⟶ x) (φ : a ≫ f ⟶ k), ∃! ψ : a ⟶ A, ψ ▷ f ≫ act = φ)
    (h' : ∀ (a : z ⟶ x) (φ : a ≫ f ⟶ k), ∃! ψ : a ⟶ A', ψ ▷ f ≫ act' = φ) :
    ∃! e : A ≅ A', e.hom ▷ f ≫ act' = act := by
  obtain ⟨p, hp, -⟩ := h' A act
  obtain ⟨q, hq, -⟩ := h A' act'
  have hpq : p ≫ q = 𝟙 A :=
    (h A act).unique (by rw [comp_whiskerRight, Category.assoc, hq, hp]) (by simp)
  have hqp : q ≫ p = 𝟙 A' :=
    (h' A' act').unique (by rw [comp_whiskerRight, Category.assoc, hp, hq]) (by simp)
  exact ⟨⟨p, q, hpq, hqp⟩, hp, fun e he => Iso.ext ((h' A act).unique he hp)⟩

/-- Two 2-morphisms `f ≫ A ⟶ k` and `f ≫ A' ⟶ k`, through each of which every 2-morphism
`f ≫ a ⟶ k` factors uniquely, differ by exactly one isomorphism `A ≅ A'`. -/
theorem existsUnique_iso_of_universal_whiskerLeft {f : x ⟶ y} {w : B} {k : x ⟶ w}
    {A A' : y ⟶ w} (act : f ≫ A ⟶ k) (act' : f ≫ A' ⟶ k)
    (h : ∀ (a : y ⟶ w) (φ : f ≫ a ⟶ k), ∃! ψ : a ⟶ A, f ◁ ψ ≫ act = φ)
    (h' : ∀ (a : y ⟶ w) (φ : f ≫ a ⟶ k), ∃! ψ : a ⟶ A', f ◁ ψ ≫ act' = φ) :
    ∃! e : A ≅ A', f ◁ e.hom ≫ act' = act := by
  obtain ⟨p, hp, -⟩ := h' A act
  obtain ⟨q, hq, -⟩ := h A' act'
  have hpq : p ≫ q = 𝟙 A :=
    (h A act).unique (by rw [whiskerLeft_comp, Category.assoc, hq, hp]) (by simp)
  have hqp : q ≫ p = 𝟙 A' :=
    (h' A' act').unique (by rw [whiskerLeft_comp, Category.assoc, hp, hq]) (by simp)
  exact ⟨⟨p, q, hpq, hqp⟩, hp, fun e he => Iso.ext ((h' A act).unique he hp)⟩

end CategoryTheory.Bicategory
