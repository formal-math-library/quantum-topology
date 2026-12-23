/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.RowTree
import Canon.Lemmas.StateSum.Recoupling

/-!
# A gap of a row turned

A gap between two slits is a quadrilateral with the bottom, the left end of the next slit, the
right end of the slit and the top as corners, in this increasing order.  A row cuts it by the side
across, from left end to right end.  The turn of the gap cuts it by the side from the bottom to the
top, and the slits on either side of it are then apart.

## Main definitions

* `FieldTheoryResults.CouponRows.turnedGap`: the tree of a turned gap.
* `FieldTheoryResults.CouponRows.turnWeight`, `FieldTheoryResults.CouponRows.turnBackWeight`: the coefficients.

## Main results

* `FieldTheoryResults.CouponRows.gapMap_eq_sum_turnedGap`: a gap in turned gaps.
* `FieldTheoryResults.CouponRows.turnedGap_eq_sum_gapMap`: a turned gap in gaps.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum

universe u u₁ v₁

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

/-- **The tree of a turned gap**: from the side between the right end and the top through the side
from the bottom to the top, with the state `i` beside the right end and `i'` beside the left
one. -/
def turnedGap (p side low up down : J) (i i' : I₀) : S p ⟶ (S up ⊗ S down) ⊗ S' low :=
  node (vec102 S S' D B B' p side low i) (vec012 S S' D B B' up side down i') (𝟙 (S' low))

variable [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype I₀]
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

/-- The weight of the turn of a gap with the side `across` to one with the side `side`, the states
`i`, `i'` above and below the side across and `l`, `l'` beside the right and the left end. -/
def turnWeight (p across low up down side : J) (i i' l l' : I₀) : k :=
  tr (S side) (𝟙 (S side)) *
    (categoryLabelModel tr S B B' hB).gp down low across p up side i l l' i'

/-- The weight of the turn back. -/
def turnBackWeight (p side low up down across : J) (l l' i i' : I₀) : k :=
  tr (S across) (𝟙 (S across)) *
    (categoryLabelModel tr S B B' hB).gn down low across p up side i l l' i'

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')

include hcyc hsep

/-- **A gap in turned gaps**, by positive weights. -/
theorem gapMap_eq_sum_turnedGap (p across low up down : J) (i i' : I₀) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ l,
        covec012 S S' D B B' up j down l ≫ vec012 S S' D B B' up j down l =
      𝟙 (S up ⊗ S down)) :
    gapMap S S' D B B' p across low up down i i' = ∑ j ∈ A, ∑ l, ∑ l',
      turnWeight S B B' hB p across low up down j i i' l l' •
        turnedGap S S' D B B' p j low up down l l' := by
  have hrot := tree_eq_sum_posWeight tr A
      (fun j l' => vec012 S S' D B B' up j down l')
      (fun j l' => covec012 S S' D B B' up j down l')
      (fun j l => vec102 S S' D B B' p j low l)
      (fun j l => covec102 S S' D B B' p j low l)
      hcompl (fun j _ =>
        isDualPair_cornerState S S' D B B' hcyc hB p j low 1 0 2
        (by decide) (by decide) (by decide))
      (vec102 S S' D B B' p up across i) (vec201 S S' D B B' across low down i')
  have hW : ∀ j l' l, _ = (categoryLabelModel tr S B B' hB).gp down low across p up j i l l' i' :=
    fun j l' l =>
    (posWeight_labelledState S S' D B B' hcyc hB hsep
      ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩
      (pairsFour down low across p up j) (statesFour i l l' i')).trans
      (by rw [if_neg (by decide)]; rfl)
  simp only [gapMap, node, id_tensorHom, Category.assoc]
  rw [hrot]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  exact congrArg₂ (· • ·) (congrArg (_ * ·) (hW j l' l))
    (congrArg (_ ≫ ·) (tensorHom_id _ _).symm)

/-- **A turned gap in gaps**, by negative weights. -/
theorem turnedGap_eq_sum_gapMap (p side low up down : J) (l l' : I₀) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i',
        covec201 S S' D B B' j low down i' ≫ vec201 S S' D B B' j low down i' =
      𝟙 (S down ⊗ S' low)) :
    turnedGap S S' D B B' p side low up down l l' = ∑ j ∈ A, ∑ i, ∑ i',
      turnBackWeight S B B' hB p side low up down j l l' i i' •
        gapMap S S' D B B' p j low up down i i' := by
  simp only [fun j => ((D j).tr_id_eq hcyc).symm] at hcompl
  have hrot := tree_eq_sum_negWeight tr A
      (fun j i => vec102 S S' D B B' p up j i)
      (fun j i => covec102 S S' D B B' p up j i)
      (fun j i' => vec201 S S' D B B' j low down i')
      (fun j i' => covec201 S S' D B B' j low down i')
      hcompl (fun j _ =>
        isDualPair_cornerState S S' D B B' hcyc hB p up j 1 0 2
        (by decide) (by decide) (by decide))
      (vec012 S S' D B B' up side down l') (vec102 S S' D B B' p side low l)
  have hW : ∀ j i' i, _ = (categoryLabelModel tr S B B' hB).gn down low j p up side i l l' i' :=
    fun j i' i =>
    (negWeight_labelledState S S' D B B' hcyc hB hsep
      ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩
      (pairsFour down low j p up side) (statesFour i l l' i')).trans
      (by rw [if_neg (by decide)]; rfl)
  rw [← cancel_mono (α_ (S up) (S down) (S' low)).hom]
  calc turnedGap S S' D B B' p side low up down l l' ≫ (α_ _ _ _).hom =
      node (vec102 S S' D B B' p side low l)
        (node (vec012 S S' D B B' up side down l') (𝟙 (S up)) (𝟙 (S down))) (𝟙 (S' low)) ≫
          (α_ _ _ _).hom := by simp [turnedGap, node]
    _ = _ := by
      rw [node_rotate _ _ _ _ _ _ hrot]
      simp only [id_tensorHom_id, Category.comp_id, Preadditive.sum_comp, Linear.smul_comp,
        gapMap, Category.assoc, Iso.inv_hom_id]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
      exact congrArg₂ (· • ·) (congrArg₂ (· * ·) ((D j).tr_id_eq hcyc) (hW j i' i))
        (by simp [node])

end FieldTheoryResults.CouponRows

end
