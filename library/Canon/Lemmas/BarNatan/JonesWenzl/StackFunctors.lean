/-
Stacking with one of the two tangles fixed, as functors on shifted smoothings.
-/
import Canon.Khovanov.JonesWenzlProjector.Stacking

/-!
# Stacking as functors of one variable

`BarNatan.stackOp` is a functor of two shifted smoothings.  Fixing one of them gives the functors
`BarNatan.stackTop` (the upper one fixed) and `BarNatan.stackBot` (the lower one fixed), additive,
and depending functorially on the fixed one.  The arcs of the stacking diagram are also recorded
on the points of the edges.

## Main definitions

* `BarNatan.stackObj`, `BarNatan.stackMap`: the values of stacking at two objects or morphisms.
* `BarNatan.stackTop`, `BarNatan.stackBot`: stacking with one tangle fixed.
-/

open CategoryTheory

namespace BarNatan

variable {R : Type} [CommRing R] {a b c : ℕ}

/-- Two shifted smoothings as the contents of the two holes of the stacking diagram, the first in
the upper one. -/
def stackSlots (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)) :
    ∀ i, ShiftedDotted R (stackSizes a b c i)
  | ⟨0, _⟩ => X
  | ⟨1, _⟩ => Y

/-- Two morphisms as morphisms of the contents of the two holes. -/
def stackSlotsHom {X X' : ShiftedDotted R (b + c)} {Y Y' : ShiftedDotted R (a + b)} (f : X ⟶ X')
    (g : Y ⟶ Y') : stackSlots X Y ⟶ stackSlots X' Y'
  | ⟨0, _⟩ => f
  | ⟨1, _⟩ => g

/-- Two families of morphisms of the contents of the two holes are equal when they agree on
both. -/
theorem stackSlots_hom_ext {F G : ∀ i, ShiftedDotted R (stackSizes a b c i)} {φ ψ : F ⟶ G}
    (h₀ : φ 0 = ψ 0) (h₁ : φ 1 = ψ 1) : φ = ψ := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h₀
  | ⟨1, _⟩ => exact h₁

/-- The first shifted smoothing stacked on top of the second. -/
noncomputable def stackObj (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)) :
    ShiftedDotted R (a + c) :=
  (stackOp a b c R).obj (stackSlots X Y)

/-- Two morphisms stacked. -/
noncomputable def stackMap {X X' : ShiftedDotted R (b + c)} {Y Y' : ShiftedDotted R (a + b)}
    (f : X ⟶ X') (g : Y ⟶ Y') : stackObj X Y ⟶ stackObj X' Y' :=
  (stackOp a b c R).map (stackSlotsHom f g)

/-- Stacked identities are the identity. -/
theorem stackMap_id (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)) :
    stackMap (𝟙 X) (𝟙 Y) = 𝟙 (stackObj X Y) := by
  refine Eq.trans (congrArg (stackOp a b c R).map ?_) ((stackOp a b c R).map_id (stackSlots X Y))
  exact stackSlots_hom_ext rfl rfl

/-- Stacking respects composition. -/
theorem stackMap_comp {X X' X'' : ShiftedDotted R (b + c)} {Y Y' Y'' : ShiftedDotted R (a + b)}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    stackMap f g ≫ stackMap f' g' = stackMap (f ≫ f') (g ≫ g') := by
  refine ((stackOp a b c R).map_comp _ _).symm.trans (congrArg _ ?_)
  exact stackSlots_hom_ext rfl rfl

/-- A morphism in the upper hole, the lower one kept, as a replaced member of a family. -/
theorem stackSlotsHom_eq_update_zero {X X' : ShiftedDotted R (b + c)}
    {Y Y' : ShiftedDotted R (a + b)} (f u : X ⟶ X') (g : Y ⟶ Y') :
    stackSlotsHom u g = Function.update (stackSlotsHom f g) (0 : Fin 2) u :=
  stackSlots_hom_ext (Function.update_self (0 : Fin 2) u (stackSlotsHom f g)).symm
    (Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) u (stackSlotsHom f g)).symm

/-- A morphism in the lower hole, the upper one kept, as a replaced member of a family. -/
theorem stackSlotsHom_eq_update_one {X X' : ShiftedDotted R (b + c)}
    {Y Y' : ShiftedDotted R (a + b)} (f : X ⟶ X') (g u : Y ⟶ Y') :
    stackSlotsHom f u = Function.update (stackSlotsHom f g) (1 : Fin 2) u :=
  stackSlots_hom_ext
    (Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) u (stackSlotsHom f g)).symm
    (Function.update_self (1 : Fin 2) u (stackSlotsHom f g)).symm

/-- Stacking is additive in the upper morphism. -/
theorem stackMap_add_left {X X' : ShiftedDotted R (b + c)} {Y Y' : ShiftedDotted R (a + b)}
    (f f' : X ⟶ X') (g : Y ⟶ Y') : stackMap (f + f') g = stackMap f g + stackMap f' g :=
  ((congrArg (stackOp a b c R).map (stackSlotsHom_eq_update_zero f (f + f') g)).trans
    (isSlotAdditive_stackOp (stackSlots X Y) (stackSlots X' Y') (stackSlotsHom f g) 0 f f')).trans
    (congrArg₂ (· + ·)
      (congrArg (stackOp a b c R).map (stackSlotsHom_eq_update_zero f f g)).symm
      (congrArg (stackOp a b c R).map (stackSlotsHom_eq_update_zero f f' g)).symm)

/-- Stacking is additive in the lower morphism. -/
theorem stackMap_add_right {X X' : ShiftedDotted R (b + c)} {Y Y' : ShiftedDotted R (a + b)}
    (f : X ⟶ X') (g g' : Y ⟶ Y') : stackMap f (g + g') = stackMap f g + stackMap f g' :=
  ((congrArg (stackOp a b c R).map (stackSlotsHom_eq_update_one f g (g + g'))).trans
    (isSlotAdditive_stackOp (stackSlots X Y) (stackSlots X' Y') (stackSlotsHom f g) 1 g g')).trans
    (congrArg₂ (· + ·)
      (congrArg (stackOp a b c R).map (stackSlotsHom_eq_update_one f g g)).symm
      (congrArg (stackOp a b c R).map (stackSlotsHom_eq_update_one f g g')).symm)

/-- Isomorphic shifted smoothings give isomorphic stacks. -/
noncomputable def stackIso {X X' : ShiftedDotted R (b + c)} {Y Y' : ShiftedDotted R (a + b)}
    (e : X ≅ X') (e' : Y ≅ Y') : stackObj X Y ≅ stackObj X' Y' where
  hom := stackMap e.hom e'.hom
  inv := stackMap e.inv e'.inv
  hom_inv_id := by rw [stackMap_comp, e.hom_inv_id, e'.hom_inv_id, stackMap_id]
  inv_hom_id := by rw [stackMap_comp, e.inv_hom_id, e'.inv_hom_id, stackMap_id]

variable (a) in
/-- Stacking a fixed shifted smoothing on top, as a functor of the lower one. -/
noncomputable def stackTop (X : ShiftedDotted R (b + c)) :
    ShiftedDotted R (a + b) ⥤ ShiftedDotted R (a + c) where
  obj Y := stackObj X Y
  map g := stackMap (𝟙 X) g
  map_id Y := stackMap_id X Y
  map_comp g g' := by rw [stackMap_comp, Category.comp_id]

variable (c) in
/-- Stacking a fixed shifted smoothing below, as a functor of the upper one. -/
noncomputable def stackBot (Y : ShiftedDotted R (a + b)) :
    ShiftedDotted R (b + c) ⥤ ShiftedDotted R (a + c) where
  obj X := stackObj X Y
  map f := stackMap f (𝟙 Y)
  map_id X := stackMap_id X Y
  map_comp f f' := by rw [stackMap_comp, Category.comp_id]

instance stackTop_additive (X : ShiftedDotted R (b + c)) : (stackTop a X).Additive where
  map_add := stackMap_add_right _ _ _

instance stackBot_additive (Y : ShiftedDotted R (a + b)) : (stackBot c Y).Additive where
  map_add := stackMap_add_left _ _ _

variable (a) in
/-- Isomorphic fixed tangles give isomorphic functors, for the upper one. -/
noncomputable def stackTopMapIso {X X' : ShiftedDotted R (b + c)} (e : X ≅ X') :
    stackTop a X ≅ stackTop a X' :=
  NatIso.ofComponents (fun Y => stackIso e (Iso.refl Y)) fun {Y Y'} g =>
    (stackMap_comp (𝟙 X) e.hom g (𝟙 Y')).trans
      (((congrArg₂ stackMap ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))).trans
        (stackMap_comp e.hom (𝟙 X') (𝟙 Y) g).symm)

variable (c) in
/-- Isomorphic fixed tangles give isomorphic functors, for the lower one. -/
noncomputable def stackBotMapIso {Y Y' : ShiftedDotted R (a + b)} (e : Y ≅ Y') :
    stackBot c Y ≅ stackBot c Y' :=
  NatIso.ofComponents (fun X => stackIso (Iso.refl X) e) fun {X X'} f =>
    (stackMap_comp f (𝟙 X') (𝟙 Y) e.hom).trans
      (((congrArg₂ stackMap ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm))).trans
        (stackMap_comp (𝟙 X) f e.hom (𝟙 Y')).symm)

/-! ### The arcs of the stacking diagram on the points of the edges -/

section Pairs

variable (a b c : ℕ)

/-- The bottom points of the square go to those of the lower hole. -/
theorem stackArcs_pair_outer_bottom (i : Fin a) :
    (stackArcs a b c).pair (Sum.inl (boundaryEquiv a c (Sum.inl i))) =
      Sum.inr ⟨1, boundaryEquiv a b (Sum.inl i)⟩ := by
  refine stackKey_injective a b c ?_
  rw [show (stackArcs a b c).pair = stackPair a b c from rfl, stackKey_stackPair]
  simp [stackKey, val_boundaryEquiv, TemperleyLiebB.boundaryPos]

/-- The top points of the square go to those of the upper hole. -/
theorem stackArcs_pair_outer_top (j : Fin c) :
    (stackArcs a b c).pair (Sum.inl (boundaryEquiv a c (Sum.inr j))) =
      Sum.inr ⟨0, boundaryEquiv b c (Sum.inr j)⟩ := by
  refine stackKey_injective a b c ?_
  rw [show (stackArcs a b c).pair = stackPair a b c from rfl, stackKey_stackPair]
  simp [stackKey, val_boundaryEquiv, TemperleyLiebB.boundaryPos]

/-- The bottom points of the lower hole go to those of the square. -/
theorem stackArcs_pair_lower_bottom (i : Fin a) :
    (stackArcs a b c).pair (Sum.inr ⟨1, boundaryEquiv a b (Sum.inl i)⟩) =
      Sum.inl (boundaryEquiv a c (Sum.inl i)) :=
  (congrArg _ (stackArcs_pair_outer_bottom a b c i).symm).trans
    ((stackArcs a b c).pair_pair _)

/-- The top points of the upper hole go to those of the square. -/
theorem stackArcs_pair_upper_top (j : Fin c) :
    (stackArcs a b c).pair (Sum.inr ⟨0, boundaryEquiv b c (Sum.inr j)⟩) =
      Sum.inl (boundaryEquiv a c (Sum.inr j)) :=
  (congrArg _ (stackArcs_pair_outer_top a b c j).symm).trans
    ((stackArcs a b c).pair_pair _)

/-- The top points of the lower hole go to the bottom points of the upper hole. -/
theorem stackArcs_pair_lower_top (j : Fin b) :
    (stackArcs a b c).pair (Sum.inr ⟨1, boundaryEquiv a b (Sum.inr j)⟩) =
      Sum.inr ⟨0, boundaryEquiv b c (Sum.inl j)⟩ := by
  refine stackKey_injective a b c ?_
  rw [show (stackArcs a b c).pair = stackPair a b c from rfl, stackKey_stackPair]
  simp [stackKey, val_boundaryEquiv, TemperleyLiebB.boundaryPos]
  omega

/-- The bottom points of the upper hole go to the top points of the lower hole. -/
theorem stackArcs_pair_upper_bottom (j : Fin b) :
    (stackArcs a b c).pair (Sum.inr ⟨0, boundaryEquiv b c (Sum.inl j)⟩) =
      Sum.inr ⟨1, boundaryEquiv a b (Sum.inr j)⟩ :=
  (congrArg _ (stackArcs_pair_lower_top a b c j).symm).trans
    ((stackArcs a b c).pair_pair _)

end Pairs

end BarNatan
