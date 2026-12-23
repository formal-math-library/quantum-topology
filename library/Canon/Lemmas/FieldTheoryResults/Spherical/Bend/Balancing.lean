/-
The functor of two variables by which a bend carries a right module category to the other side.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The bend of a right module category on generators

Let a monoidal category `C` act on `M` from the right. The functor `((m, b), x) ↦ m ⊙ᵣ (x ⊗ b)`
is balanced in two ways: in `(m ⊙ᵣ c) ⊙ᵣ (x ⊗ (d ⊗ b))` the pair `(c, d)` moves to the other
variable, giving `m ⊙ᵣ (((c ⊗ x) ⊗ d) ⊗ b)`. Read from left to right this is the balancing of
the product of `M` and `Cᵐᵒᵖ` with the evaluation, and from right to left that of the
coevaluation with the product of the transpose of `M` and `C`.

* `FieldTheoryResults.Spherical.bendFunctor`: the functor.
* `FieldTheoryResults.Spherical.bendIso`: the moves, with `bendIso_pentagon` and `bendIso_triangle`.
* `FieldTheoryResults.Spherical.bendActIso`: the move of an outer object, with its coherence.
-/

namespace FieldTheoryResults.Spherical

open CategoryTheory MonoidalCategory

open scoped MonoidalRightAction

open MonoidalRightAction

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u'} [Category.{v'} M] [MonoidalRightAction C M]

/-- A composite of morphisms of `C` acting on `m` is their action one after another. -/
theorem actionHomRight_congr (m : M) {x y y' z : C} {f : x ⟶ y} {g : y ⟶ z} {f' : x ⟶ y'}
    {g' : y' ⟶ z} (h : f ≫ g = f' ≫ g') : m ⊴ᵣ f ≫ m ⊴ᵣ g = m ⊴ᵣ f' ≫ m ⊴ᵣ g' := by
  rw [← actionHomRight_comp, h, actionHomRight_comp]

variable (C M) in
/-- The functor `((m, b), x) ↦ m ⊙ᵣ (x ⊗ b)`. -/
@[simps!]
def bendFunctor : M × C ⥤ C ⥤ M where
  obj i :=
    { obj := fun x => i.1 ⊙ᵣ (x ⊗ i.2)
      map := fun g => i.1 ⊴ᵣ (g ▷ i.2) }
  map {i i'} f :=
    { app := fun x => f.1 ⊙ᵣₘ (x ◁ f.2)
      naturality := fun x x' g => by
        change i.1 ⊴ᵣ (g ▷ i.2) ≫ (f.1 ⊙ᵣₘ (x' ◁ f.2)) =
          (f.1 ⊙ᵣₘ (x ◁ f.2)) ≫ i'.1 ⊴ᵣ (g ▷ i'.2)
        rw [← id_actionHom, ← id_actionHom, ← actionHom_comp, ← actionHom_comp,
          whisker_exchange, Category.id_comp, Category.comp_id] }
  map_id i := by
    ext x
    simp
  map_comp f f' := by
    ext x
    simp [← actionHom_comp]

/-- The move `(m ⊙ᵣ c) ⊙ᵣ (x ⊗ (d ⊗ b)) ≅ m ⊙ᵣ (((c ⊗ x) ⊗ d) ⊗ b)`. -/
def bendIso (m : M) (c x d b : C) :
    (m ⊙ᵣ c) ⊙ᵣ (x ⊗ (d ⊗ b)) ≅ m ⊙ᵣ (((c ⊗ x) ⊗ d) ⊗ b) :=
  (αᵣ m c (x ⊗ (d ⊗ b))).symm ≪≫ (actionLeft C m).mapIso ⊗𝟙

/-- The morphism of the move is a shift of brackets followed by a coherence morphism of `C`. -/
theorem bendIso_hom (m : M) (c x d b : C) :
    (bendIso m c x d b).hom = (αᵣ m c (x ⊗ (d ⊗ b))).inv ≫ m ⊴ᵣ (⊗𝟙 : _ ≅ _).hom :=
  rfl

/-- The move is natural in its five variables. -/
theorem bendIso_naturality {m m' : M} {c c' x x' d d' b b' : C} (f : m ⟶ m') (g : c ⟶ c')
    (h : x ⟶ x') (g' : d ⟶ d') (e : b ⟶ b') :
    ((f ⊙ᵣₘ g) ⊙ᵣₘ (h ⊗ₘ (g' ⊗ₘ e))) ≫ (bendIso m' c' x' d' b').hom =
      (bendIso m c x d b).hom ≫ (f ⊙ᵣₘ (((g ⊗ₘ h) ⊗ₘ g') ⊗ₘ e)) := by
  rw [bendIso_hom, bendIso_hom, actionAssocIso_inv_naturality_assoc, Category.assoc]
  congr 1
  rw [← id_actionHom, ← id_actionHom, ← actionHom_comp, ← actionHom_comp, Category.id_comp,
    Category.comp_id]
  congr 1
  monoidal

/-- A morphism acting after `c` is shifted to the right of `c`. -/
theorem actionHomRight_shift (m : M) (c : C) {x y : C} (f : x ⟶ y) :
    (m ⊙ᵣ c) ⊴ᵣ f ≫ (αᵣ m c y).inv = (αᵣ m c x).inv ≫ m ⊴ᵣ (c ◁ f) := by
  simp

/-- Two shifts of brackets make one. -/
theorem actionAssocIso_shift (m : M) (c c' x : C) :
    (αᵣ m c c').hom ⊵ᵣ x ≫ (αᵣ (m ⊙ᵣ c) c' x).inv ≫ (αᵣ m c (c' ⊗ x)).inv =
      (αᵣ m (c ⊗ c') x).inv ≫ m ⊴ᵣ (α_ c c' x).hom := by
  rw [Iso.eq_inv_comp, ← reassoc_of% (actionHom_associator c c' x m)]
  simp

/-- Moving `(c, d)` and then `(c', d')` is moving their product. -/
theorem bendIso_pentagon (m : M) (c c' x d d' b : C) :
    ((αᵣ m c c').hom ⊙ᵣₘ (x ◁ (α_ d' d b).hom)) ≫ (bendIso (m ⊙ᵣ c) c' x d' (d ⊗ b)).hom ≫
        (bendIso m c ((c' ⊗ x) ⊗ d') d b).hom =
      (bendIso m (c ⊗ c') x (d' ⊗ d) b).hom ≫
        m ⊴ᵣ (((α_ ((c ⊗ c') ⊗ x) d' d).inv ≫
          ((α_ c c' x).hom ▷ d' ≫ (α_ c (c' ⊗ x) d').hom) ▷ d) ▷ b) := by
  simp only [bendIso_hom, Category.assoc]
  rw [reassoc_of% (actionHomRight_shift m c), actionHom_def', Category.assoc,
    reassoc_of% (actionAssocIso_shift m c c'), reassoc_of% (actionHomRight_shift m (c ⊗ c'))]
  congr 1
  simp only [← actionHomRight_comp]
  congr 1
  monoidal

/-- Moving the unit is the unit isomorphism. -/
theorem bendIso_triangle (m : M) (x b : C) :
    (bendIso m (𝟙_ C) x (𝟙_ C) b).hom ≫
        m ⊴ᵣ (((ρ_ (𝟙_ C ⊗ x)).hom ≫ (λ_ x).hom) ▷ b) =
      (ρᵣ m).hom ⊙ᵣₘ (x ◁ (λ_ b).hom) := by
  have h : (ρᵣ m).hom ⊵ᵣ (x ⊗ b) =
      (αᵣ m (𝟙_ C) (x ⊗ b)).inv ≫ m ⊴ᵣ (λ_ (x ⊗ b)).hom := by
    rw [Iso.eq_inv_comp, actionHom_leftUnitor]
  rw [bendIso_hom, actionHom_def', Category.assoc, h, reassoc_of% (actionHomRight_shift m)]
  congr 1
  simp only [← actionHomRight_comp]
  congr 1
  monoidal

/-- The move `m ⊙ᵣ (x ⊗ (b ⊗ a)) ≅ (m ⊙ᵣ (x ⊗ b)) ⊙ᵣ a` of an outer object. -/
def bendActIso (m : M) (x b a : C) : m ⊙ᵣ (x ⊗ (b ⊗ a)) ≅ (m ⊙ᵣ (x ⊗ b)) ⊙ᵣ a :=
  (actionLeft C m).mapIso (α_ x b a).symm ≪≫ αᵣ m (x ⊗ b) a

/-- The morphism of the move of an outer object. -/
theorem bendActIso_hom (m : M) (x b a : C) :
    (bendActIso m x b a).hom = m ⊴ᵣ (α_ x b a).inv ≫ (αᵣ m (x ⊗ b) a).hom :=
  rfl

/-- The move of an outer object is natural in its four variables. -/
theorem bendActIso_naturality {m m' : M} {x x' b b' a a' : C} (f : m ⟶ m') (h : x ⟶ x')
    (e : b ⟶ b') (g : a ⟶ a') :
    (f ⊙ᵣₘ (h ⊗ₘ (e ⊗ₘ g))) ≫ (bendActIso m' x' b' a').hom =
      (bendActIso m x b a).hom ≫ ((f ⊙ᵣₘ (h ⊗ₘ e)) ⊙ᵣₘ g) := by
  rw [bendActIso_hom, bendActIso_hom, Category.assoc, ← actionAssocIso_hom_naturality,
    ← Category.assoc, ← Category.assoc, ← id_actionHom, ← id_actionHom, ← actionHom_comp,
    ← actionHom_comp, Category.id_comp, Category.comp_id, associator_inv_naturality]

/-- Moving a product is moving its two factors. -/
theorem bendActIso_assoc (m : M) (x b a a' : C) :
    m ⊴ᵣ (x ◁ (α_ b a a').inv) ≫ (bendActIso m x (b ⊗ a) a').hom ≫
        (bendActIso m x b a).hom ⊵ᵣ a' =
      (bendActIso m x b (a ⊗ a')).hom ≫ (αᵣ (m ⊙ᵣ (x ⊗ b)) a a').hom := by
  have h : (αᵣ m (x ⊗ b) (a ⊗ a')).hom ≫ (αᵣ (m ⊙ᵣ (x ⊗ b)) a a').hom =
      m ⊴ᵣ (α_ (x ⊗ b) a a').inv ≫ (αᵣ m ((x ⊗ b) ⊗ a) a').hom ≫
        (αᵣ m (x ⊗ b) a).hom ⊵ᵣ a' := by
    rw [← cancel_epi (m ⊴ᵣ (α_ (x ⊗ b) a a').hom), actionHom_associator,
      actionHomRight_hom_inv_assoc]
  simp only [bendActIso_hom, comp_actionHomLeft, Category.assoc]
  rw [h]
  have n := actionHomRight_whiskerRight (α_ x b a).inv a' m
  rw [← Category.assoc, eq_comm, Iso.comp_inv_eq] at n
  rw [reassoc_of% n]
  simp only [← actionHomRight_comp_assoc]
  congr 2
  monoidal

/-- Moving the unit is the unit isomorphism. -/
theorem bendActIso_unit (m : M) (x b : C) :
    (bendActIso m x b (𝟙_ C)).hom ≫ (ρᵣ (m ⊙ᵣ (x ⊗ b))).hom =
      m ⊴ᵣ (x ◁ (ρ_ b).hom) := by
  rw [bendActIso_hom, Category.assoc, ← actionHom_rightUnitor, ← actionHomRight_comp]
  congr 1
  monoidal

/-- The moves of a pair and of an outer object commute. -/
theorem bendIso_bendActIso (m : M) (c x d b a : C) :
    (bendActIso (m ⊙ᵣ c) x (d ⊗ b) a).hom ≫ (bendIso m c x d b).hom ⊵ᵣ a =
      (m ⊙ᵣ c) ⊴ᵣ (x ◁ (α_ d b a).hom) ≫ (bendIso m c x d (b ⊗ a)).hom ≫
        (bendActIso m ((c ⊗ x) ⊗ d) b a).hom := by
  have h : (αᵣ (m ⊙ᵣ c) (x ⊗ (d ⊗ b)) a).hom ≫ (αᵣ m c (x ⊗ (d ⊗ b))).inv ⊵ᵣ a =
      (αᵣ m c ((x ⊗ (d ⊗ b)) ⊗ a)).inv ≫ m ⊴ᵣ (α_ c (x ⊗ (d ⊗ b)) a).inv ≫
        (αᵣ m (c ⊗ (x ⊗ (d ⊗ b))) a).hom := by
    rw [← cancel_mono ((αᵣ m c (x ⊗ (d ⊗ b))).hom ⊵ᵣ a), Category.assoc, Category.assoc,
      inv_hom_actionHomLeft, Category.comp_id, Category.assoc, ← actionHom_associator,
      actionHomRight_inv_hom_assoc, Iso.inv_hom_id_assoc]
  simp only [bendActIso_hom, bendIso_hom, comp_actionHomLeft, Category.assoc]
  have n := actionHomRight_whiskerRight (⊗𝟙 : c ⊗ (x ⊗ (d ⊗ b)) ≅ ((c ⊗ x) ⊗ d) ⊗ b).hom a m
  rw [← Category.assoc, eq_comm, Iso.comp_inv_eq] at n
  rw [reassoc_of% h, n, reassoc_of% (actionHomRight_shift m c),
    reassoc_of% (actionHomRight_shift m c)]
  congr 1
  simp only [← actionHomRight_comp_assoc]
  congr 2
  monoidal

end FieldTheoryResults.Spherical
