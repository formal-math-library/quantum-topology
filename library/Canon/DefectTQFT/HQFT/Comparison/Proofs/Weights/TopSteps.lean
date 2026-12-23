/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowsSetting

/-!
# A private top vertex at the triangles of a slit

The top `t` of a slit with the bottom `b` and the ends `L < R` gets a second vertex `t' > t`, the
side from `t` to `t'` labelled `z`.  Over each of the triangles `bLt`, `LRt` and `bRt` stands a
tetrahedron.  A triangle at `t` with the side `z` beside it is a combination of the triangles at
`t'` with the weights of its tetrahedron, and conversely.

## Main results

* `FieldTheoryResults.CouponWeights.leftPushTop`, `FieldTheoryResults.CouponWeights.rightPushTop`: from the top to
  the new vertex; the first is also that of the triangle `LRt`, read with `L` for `b`.
* `FieldTheoryResults.CouponWeights.leftPullTop`, `FieldTheoryResults.CouponWeights.rightPullTop`: back.
-/

open CategoryTheory MonoidalCategory TensorNetwork TensorCat StateSum

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w} [Group G] [DecidableEq G]
  {γ : Grading G C} {J : Type*} [Fintype J] {S S' : J → C} {deg : J → G}
  (hL : StateSum.Graded.IsLabelFamily k γ deg S) (D : ∀ j, TraceDual tr (S j) (S' j))
  {I₀ : Type*} [Fintype I₀]
  {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)}
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

include hL hcyc hsep hB

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The triangle `bLt` pushed to the new vertex, by positive weights. -/
theorem leftPushTop (z i j up down : J) (a s : I₀)
    (hg : StateSum.Graded.Covers γ deg S (deg z * deg up)) :
    vec012 S S' D B B' z i j a ≫ S z ◁ vec012 S S' D B B' up j down s ≫ (α_ _ _ _).inv =
      ∑ up' ∈ Finset.univ.filter (fun x => deg x = deg z * deg up),
        tr (S up') (𝟙 (S up')) • ∑ aL, ∑ s',
          (categoryLabelModel tr S B B' hB).gp down j up z up' i aL a s' s •
            (vec012 S S' D B B' up' i down s' ≫ vec012 S S' D B B' z up' up aL ▷ S down) := by
  have h := tree_eq_sum_posWeight tr (Finset.univ.filter fun x => deg x = deg z * deg up)
    (fun x aL => vec012 S S' D B B' z x up aL) (fun x aL => covec012 S S' D B B' z x up aL)
    (fun x s' => vec012 S S' D B B' x i down s') (fun x s' => covec012 S S' D B B' x i down s')
    (hL.sum_covec012_comp_vec012 D hcyc hB z up hg)
    (fun x _ => isDualPair_cornerState S S' D B B' hcyc hB x i down 0 1 2 (by decide) (by decide)
      (by decide))
    (vec012 S S' D B B' z i j a) (vec012 S S' D B B' up j down s)
  rw [h]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun aL _ =>
    Finset.sum_congr rfl fun s' _ => congrArg (· • _) ?_)
  exact (posWeight_labelledState S S' D B B' hcyc hB hsep (Equiv.refl _)
    (pairsFour down j up z x i) (statesFour aL a s' s)).trans
    (by rw [if_neg (by decide)]; rfl)

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The triangle `bLt'` pulled back to the top, by negative weights. -/
theorem leftPullTop (z i up' up down : J) (aL s' : I₀)
    (hg : StateSum.Graded.Covers γ deg S (deg up * deg down)) :
    vec012 S S' D B B' up' i down s' ≫ vec012 S S' D B B' z up' up aL ▷ S down ≫
        (α_ _ _ _).hom =
      ∑ j ∈ Finset.univ.filter (fun x => deg x = deg up * deg down),
        tr (S j) (𝟙 (S j)) • ∑ s, ∑ a,
          (categoryLabelModel tr S B B' hB).gn down j up z up' i aL a s' s •
            (vec012 S S' D B B' z i j a ≫ S z ◁ vec012 S S' D B B' up j down s) := by
  have h := tree_eq_sum_negWeight tr (Finset.univ.filter fun x => deg x = deg up * deg down)
    (fun x a => vec012 S S' D B B' z i x a) (fun x a => covec012 S S' D B B' z i x a)
    (fun x s => vec012 S S' D B B' up x down s) (fun x s => covec012 S S' D B B' up x down s)
    (hL.sum_covec012_comp_vec012 D hcyc hB up down hg)
    (fun x _ => isDualPair_cornerState S S' D B B' hcyc hB z i x 0 1 2 (by decide) (by decide)
      (by decide))
    (vec012 S S' D B B' z up' up aL) (vec012 S S' D B B' up' i down s')
  rw [h]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun a _ => congrArg (· • _) ?_)
  exact (negWeight_labelledState S S' D B B' hcyc hB hsep (Equiv.refl _)
    (pairsFour down x up z up' i) (statesFour aL a s' s)).trans
    (by rw [if_neg (by decide)]; rfl)

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The triangle `bRt` pushed to the new vertex, by the weights of the odd order. -/
theorem rightPushTop (z upRight' upRight side cut : J) (aR s : I₀)
    (hg : StateSum.Graded.Covers γ deg S (deg z * deg side)) :
    vec012 S S' D B B' z upRight' upRight aR ≫
        S z ◁ vec102 S S' D B B' upRight side cut s ≫ (α_ _ _ _).inv =
      ∑ side' ∈ Finset.univ.filter (fun x => deg x = deg z * deg side),
        tr (S side') (𝟙 (S side')) • ∑ a, ∑ s',
          (categoryLabelModel tr S B B' hB).gn cut side upRight z upRight' side' aR a s' s •
            (vec102 S S' D B B' upRight' side' cut s' ≫
              vec012 S S' D B B' z side' side a ▷ S' cut) := by
  have h := tree_eq_sum_posWeight tr (Finset.univ.filter fun x => deg x = deg z * deg side)
    (fun x a => vec012 S S' D B B' z x side a) (fun x a => covec012 S S' D B B' z x side a)
    (fun x s' => vec102 S S' D B B' upRight' x cut s')
    (fun x s' => covec102 S S' D B B' upRight' x cut s')
    (hL.sum_covec012_comp_vec012 D hcyc hB z side hg)
    (fun x _ => isDualPair_cornerState S S' D B B' hcyc hB upRight' x cut 1 0 2 (by decide)
      (by decide) (by decide))
    (vec012 S S' D B B' z upRight' upRight aR) (vec102 S S' D B B' upRight side cut s)
  rw [h]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun s' _ => congrArg (· • _) ?_)
  refine Eq.trans ?_ ((posWeight_labelledState S S' D B B' hcyc hB hsep
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩
    (pairsFour cut side upRight z upRight' x) (statesFour aR a s' s)).trans
    (by rw [if_pos (by decide)]; rfl))
  simp only [EdgeObjects.weightAt]
  rfl

variable (hinv : ∀ j, StateSum.Graded.Covers γ deg S (deg j)⁻¹)

include hinv

/-- The triangle `bRt'` pulled back to the top. -/
theorem rightPullTop (z upRight' side' side cut : J) (a s' : I₀)
    (hg : StateSum.Graded.Covers γ deg S (deg side * (deg cut)⁻¹)) :
    vec102 S S' D B B' upRight' side' cut s' ≫ vec012 S S' D B B' z side' side a ▷ S' cut ≫
        (α_ _ _ _).hom =
      ∑ upRight ∈ Finset.univ.filter (fun x => deg x = deg side * (deg cut)⁻¹),
        tr (S upRight) (𝟙 (S upRight)) • ∑ s, ∑ aR,
          (categoryLabelModel tr S B B' hB).gp cut side upRight z upRight' side' aR a s' s •
            (vec012 S S' D B B' z upRight' upRight aR ≫
              S z ◁ vec102 S S' D B B' upRight side cut s) := by
  have h := tree_eq_sum_negWeight tr
    (Finset.univ.filter fun x => deg x = deg side * (deg cut)⁻¹)
    (fun x aR => vec012 S S' D B B' z upRight' x aR)
    (fun x aR => covec012 S S' D B B' z upRight' x aR)
    (fun x s => vec102 S S' D B B' x side cut s) (fun x s => covec102 S S' D B B' x side cut s)
    (hL.sum_covec102_comp_vec102 D hcyc hB hinv side cut hg)
    (fun x _ => isDualPair_cornerState S S' D B B' hcyc hB z upRight' x 0 1 2 (by decide)
      (by decide) (by decide))
    (vec012 S S' D B B' z side' side a) (vec102 S S' D B B' upRight' side' cut s')
  rw [h]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun aR _ => congrArg (· • _) ?_)
  refine Eq.trans ?_ ((negWeight_labelledState S S' D B B' hcyc hB hsep
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩
    (pairsFour cut side x z upRight' side') (statesFour aR a s' s)).trans
    (by rw [if_pos (by decide)]; rfl))
  simp only [EdgeObjects.weightAt]
  rfl

end FieldTheoryResults.CouponWeights

end
