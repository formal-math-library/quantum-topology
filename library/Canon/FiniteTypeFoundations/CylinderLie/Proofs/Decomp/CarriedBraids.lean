/-
Pure braids carried along crossings.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.ClaspedPair
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.TwistAt

/-!
# Carried braids

A word of crossings between two lists of bands turns the braids of the second into conjugates
acting on the first, by a braid whose permutation is that of the word.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.carryBraid`: the braid of a word of crossings.

## Main results

* `FiniteTypeFoundations.LinkedRings.comp_braidMap_carry`: braids carried along a word.
* `FiniteTypeFoundations.LinkedRings.toPerm_carryBraid`: where the strands are carried.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

/-- The braid on `N` strands of a word of crossings at positions. -/
def carryBraid (N : ℕ) (w : List (ℕ × Bool)) : BraidGroup N :=
  BraidGroup.mk N (FreeGroup.mk (braidWordOf N w))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {N : ℕ}

/-- Two words of crossings one after the other. -/
theorem crossTo_trans {L M M' : List C} {w w' : List (ℕ × Bool)} {f : prodList L ⟶ prodList M}
    {f' : prodList M ⟶ prodList M'} (h : crossTo w L = ⟨M, f⟩) (h' : crossTo w' M = ⟨M', f'⟩) :
    crossTo (w ++ w') L = ⟨M', f ≫ f'⟩ := by
  rw [crossTo_append]
  show afterTo (crossTo w L).2 (crossTo w' (crossTo w L).1) = _
  rw [h]
  show afterTo f (crossTo w' M) = _
  rw [h']
  rfl

/-- Two bands, as one, carried past a block. -/
theorem crossTo_pairBlock (p : Bool) (a b : C) (B R : List C) :
    crossTo (blockWord p 2 B.length) (a :: b :: (B ++ R)) = ⟨B ++ a :: b :: R,
      a ◁ b ◁ (appendIso B R).inv ≫ (α_ a b _).inv ≫ (α_ (a ⊗ b) (prodList B) (prodList R)).inv ≫
        crossPair p (a ⊗ b) (prodList B) ▷ prodList R ≫
          (α_ (prodList B) (a ⊗ b) (prodList R)).hom ≫ prodList B ◁ (α_ a b _).hom ≫
            (appendIso B (a :: b :: R)).hom⟩ := by
  refine (crossTo_blockWord p [a, b] B R).trans (Sigma.ext rfl (heq_of_eq ?_))
  have hcp : crossPair p (a ⊗ b) (prodList B) = (a ◁ (ρ_ b).inv) ▷ prodList B ≫
      crossPair p (a ⊗ (b ⊗ 𝟙_ C)) (prodList B) ≫ prodList B ◁ (a ◁ (ρ_ b).hom) := by
    cases p
    · simp only [crossPair, Bool.false_eq_true, if_false]
      rw [← BraidedCategory.braiding_inv_naturality_left, ← Category.assoc,
        ← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp]
      simp
    · simp only [crossPair, if_true]
      rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp]
      simp
  rw [hcp]
  show (a ◁ (b ◁ (λ_ _).inv ≫ (α_ b (𝟙_ C) _).inv) ≫ (α_ a (b ⊗ 𝟙_ C) _).inv) ≫
      (a ⊗ (b ⊗ 𝟙_ C)) ◁ (appendIso B R).inv ≫ (α_ _ _ _).inv ≫
      crossPair p (a ⊗ (b ⊗ 𝟙_ C)) (prodList B) ▷ prodList R ≫ (α_ _ _ _).hom ≫
        prodList B ◁ ((α_ a (b ⊗ 𝟙_ C) _).hom ≫ a ◁ ((α_ b (𝟙_ C) _).hom ≫ b ◁ (λ_ _).hom)) ≫
          (appendIso B (a :: b :: R)).hom = _
  monoidal

/-- **A word of crossings carries the braids of its target to its source**, as conjugates. -/
theorem comp_braidMap_carry {L M : List C} {w : List (ℕ × Bool)}
    {κ : prodList L ⟶ prodList M} (hL : L.length = N) (hM : M.length = N)
    (h : crossTo w L = ⟨M, κ⟩) (z : ↥(PureBraidGroup N)) :
    κ ≫ braidMap M hM z =
      braidMap L hL (MulAut.conjNormal (carryBraid N w)⁻¹ z) ≫ κ := by
  refine bandsHom_conj hL hM ((crossTo_positions_braidWordOf w L hL).trans h) ?_
  rw [MulAut.conjNormal_apply]
  simp only [carryBraid]
  group

/-- The word takes the strand at the place `i` to the place `j`. -/
theorem toPerm_carryBraid {w : List (ℕ × Bool)} {i j : Fin N}
    (h : (permuteBy w (List.range N))[(j : ℕ)]? = some (i : ℕ)) :
    BraidGroup.toPerm N (carryBraid N w) i = j := by
  have hr : List.range N = List.ofFn fun i : Fin N => (i : ℕ) :=
    List.ext_getElem (by simp) (by simp)
  rw [hr, ← permuteBy_braidWordOf w (List.length_ofFn), permuteBy_positions_ofFn] at h
  simp only [List.getElem?_ofFn, j.isLt, dite_true, Function.comp_apply, Option.some.injEq] at h
  rw [← Fin.ext h]
  exact Equiv.apply_symm_apply _ _

end FiniteTypeFoundations.LinkedRings

end
