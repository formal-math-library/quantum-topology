/-
The automorphism of the identity functor that an invertible object of a braided category defines,
and perfect pairings of groups.
-/
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Invertible objects and the identity functor

An invertible object `X` of a braided monoidal category `C` acts on all objects of `C` by its double
braidings. This action is an automorphism of the identity functor of `C`.

## Main definitions

* `FurtherTheorems.InvertiblePairing.identityAut X X'`: the automorphism `α(X)` of the identity functor
  defined by an invertible object `X` with dual `X'`.
* `FurtherTheorems.InvertiblePairing.IsPerfect p`: the pairing `p` of two groups is perfect.
-/

namespace FurtherTheorems.InvertiblePairing

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The isomorphism `Y ≅ Y ⊗ X ⊗ X'` given by the coevaluation of an invertible object `X` with its
dual `X'`. -/
noncomputable def coevIso (X X' Y : C) [ExactPairing X X'] [IsIso (η_ X X')] :
    Y ≅ (Y ⊗ X) ⊗ X' :=
  (ρ_ Y).symm ≪≫ whiskerLeftIso Y (asIso (η_ X X')) ≪≫ (α_ Y X X').symm

theorem coevIso_naturality (X X' : C) [ExactPairing X X'] [IsIso (η_ X X')] {Y Z : C} (f : Y ⟶ Z) :
    f ≫ (coevIso X X' Z).hom = (coevIso X X' Y).hom ≫ f ▷ X ▷ X' := by
  simp only [coevIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, asIso_hom, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

/-- The automorphism `α(X)` of the identity functor of a braided monoidal category defined by an
invertible object `X` with dual `X'`. On an object `Y` it is the composite of the isomorphism
`Y ≅ Y ⊗ X ⊗ X'` given by the coevaluation of `X`, the double braiding `Y ⊗ X ≅ X ⊗ Y ≅ Y ⊗ X`
tensored with `X'`, and the inverse of the first isomorphism.

See more: dgno-braided-fusion-i p.28
Convention: an object of a braided category is invertible when it has a right dual with invertible coevaluation; the dual and the coevaluation are arguments, and the result does not depend on them. -/
noncomputable def identityAut [BraidedCategory C] (X X' : C) [ExactPairing X X']
    [IsIso (η_ X X')] : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents
    (fun Y => coevIso X X' Y ≪≫ whiskerRightIso (β_ Y X ≪≫ β_ X Y) X' ≪≫ (coevIso X X' Y).symm)
    fun {Y Z} f => by
      have h : f ▷ X ▷ X' ≫ ((β_ Z X).hom ≫ (β_ X Z).hom) ▷ X' =
          ((β_ Y X).hom ≫ (β_ X Y).hom) ▷ X' ≫ f ▷ X ▷ X' := by
        simp only [← comp_whiskerRight, braiding_naturality_left_assoc, braiding_naturality_right,
          Category.assoc]
      have h' : (coevIso X X' Y).inv ≫ f = f ▷ X ▷ X' ≫ (coevIso X X' Z).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← coevIso_naturality, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      simp only [Functor.id_obj, Functor.id_map, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        Category.assoc]
      rw [h', ← Category.assoc, coevIso_naturality, Category.assoc, reassoc_of% h]

end Braided

/-- A pairing `p` of two groups `A` and `B` with values in an abelian group `M`, multiplicative in
both arguments, is perfect when it identifies each of the two groups with the group of
homomorphisms from the other one to `M`.

See more: standard textbooks -/
def IsPerfect {A B M : Type*} [Group A] [Group B] [CommGroup M] (p : A →* B →* M) : Prop :=
  Function.Bijective p ∧ Function.Bijective p.flip

end FurtherTheorems.InvertiblePairing
