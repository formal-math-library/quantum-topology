/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.FlipBack

/-!
# The flip that turns the first side into the last, undone

In the collar of a subdivision the tetrahedra keep their old corners first and the new ones last,
so the side of the first two corners is traded for that of the last two.  The weights of such a
positive tetrahedron and of the negative one give the identity at the old side.

## Main results

* `FurtherProofs.HQFTComparison.sum_gp_mul_gn_2031`: the positive tetrahedron.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum

universe u u₁ v₁

namespace FurtherProofs.HQFTComparison

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  {J : Type*} [DecidableEq J] (S S' : J → C) (D : ∀ j, TraceDual tr (S j) (S' j))
  {I₀ : Type*} [DecidableEq I₀] [Fintype I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (hend : ∀ j (g : S j ⟶ S j), ∃ a : k, a • 𝟙 (S j) = g)
  (horth : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0) (st : J → J → J → Finset I₀)
  (hδ : ∀ a b c i i', i ∈ st a b c → i' ∈ st a b c →
    tr (S b) (B a b c i ≫ B' a b c i') = (if i = i' then 1 else 0) ∧
      tr (S b) (B a b c i' ≫ B' a b c i) = if i = i' then 1 else 0)

include hcyc hB hsep hend horth hdim hδ

/-- **A flip with the places `[2, 0, 3, 1]` undone**, its sign `+`: the side of the first two
corners is traded for that of the last two. -/
theorem sum_gp_mul_gn_2031 (e02 e12 e13 e03 x x' : J) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 _) • ∑ i, covec102 S S' D B B' j e03 e02 i ≫
        vec102 S S' D B B' j e03 e02 i =
      𝟙 (S e03 ⊗ S' e02))
    (s t s' t' : I₀) (hs : s ∈ st e13 e03 x) (ht : t ∈ st e12 e02 x)
    (hs' : s' ∈ st e13 e03 x') (ht' : t' ∈ st e12 e02 x') :
    ∑ j ∈ A, tr (S j) (𝟙 _) * ∑ i, ∑ l,
        (categoryLabelModel tr S B B' hB).gp x e02 e12 j e13 e03 i l s t *
          (categoryLabelModel tr S B B' hB).gn x' e02 e12 j e13 e03 i l s' t' =
      if x = x' ∧ s = s' ∧ t = t' then (tr (S x) (𝟙 _))⁻¹ else 0 := by
  refine (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((StateSum.sum_negWeight_mul_posWeight_eq_tr
      tr A (b := fun j => S j) (a := S' e02) (e := S x) (e' := S x') (c := S e03) (d := S' e13)
      (f := S' e12)
    (fun j i => vec120 S S' D B B' j e13 e12 i)
    (fun j i => covec120 S S' D B B' j e13 e12 i)
    (fun j l => vec102 S S' D B B' j e03 e02 l)
    (fun j l => covec102 S S' D B B' j e03 e02 l)
    hcompl (fun j _ => isDualPair_cornerState S S' D B B' hcyc hB j e13 e12 1 2 0 (by decide)
        (by decide) (by decide))
    (vec021 S S' D B B' e13 e03 x s) (vec201 S S' D B B' e12 e02 x t)
    (covec021 S S' D B B' e13 e03 x' s') (covec201 S S' D B B' e12 e02 x' t')).trans
    (tr_comp_whiskerRight_comp (tr := tr) (T := fun m => S m) (f := S' e12) (d := S' e02)
        (Z := S' e13 ⊗ S e03) hend horth
      (fun m i => vec201 S S' D B B' e12 e02 m i)
      (fun m i => covec201 S S' D B B' e12 e02 m i)
      (fun m i => vec021 S S' D B B' e13 e03 m i)
      (fun m i => covec021 S S' D B B' e13 e03 m i)
      x x' t t' s s' (hdim x)
      (fun h => tr_cornerState hcyc S S' D B B' e12 e02 x (hδ _ _ _ t t' ht (h ▸ ht')) 2 0 1
          (by decide) (by decide) (by decide))
      (fun h => tr_cornerState hcyc S S' D B B' e13 e03 x (hδ _ _ _ s s' hs (h ▸ hs')) 0 2 1
          (by decide) (by decide) (by decide))))).trans ?_
  · refine congrArg₂ (· * ·) rfl ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    have hW := negWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩ (pairsFour x e02 e12 j e13 e03)
        (statesFour i l s t)
    have hV := posWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩ (pairsFour x' e02 e12 j e13 e03)
        (statesFour i l s' t')
    rw [if_pos (by decide)] at hW hV
    dsimp only [pairsFour, statesFour, Matrix.cons_val] at hW hV
    refine (congrArg₂ (· * ·) hW.symm hV.symm).trans ?_
    with_unfolding_all rfl
  · simp only [and_comm]

end FurtherProofs.HQFTComparison
