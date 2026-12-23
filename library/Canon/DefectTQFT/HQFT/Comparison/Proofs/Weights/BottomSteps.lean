/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowsSetting
import Canon.Lemmas.StateSum.CutChange

/-!
# A private bottom vertex at the triangles of a slit

The bottom `b` of a slit with the ends `L < R` and the top `t` gets a second vertex `b' < b`, the
side from `b'` to `b` labelled `z`.  Over each of the triangles `bLt`, `bLR` and `bRt` stands a
tetrahedron.  A triangle at `b` with the side `z` beside it is a combination of the triangles at
`b'` with the weights of its tetrahedron, and conversely.

## Main results

* `FieldTheoryResults.CouponWeights.leftPush`, `FieldTheoryResults.CouponWeights.lowerPush`,
  `FieldTheoryResults.CouponWeights.rightPush`: from the bottom to the new vertex.
* `FieldTheoryResults.CouponWeights.leftPull`, `FieldTheoryResults.CouponWeights.lowerPull`,
  `FieldTheoryResults.CouponWeights.rightPull`: back.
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
  (hinv : ∀ j, StateSum.Graded.Covers γ deg S (deg j)⁻¹)

include hL hcyc hsep hB

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The triangle `bLt` pushed to the new vertex, by negative weights. -/
theorem leftPush (z i j up down : J) (a s : I₀)
    (hg : StateSum.Graded.Covers γ deg S (deg down * deg z)) :
    vec012 S S' D B B' j i z a ≫ vec012 S S' D B B' up j down s ▷ S z ≫ (α_ _ _ _).hom =
      ∑ down' ∈ Finset.univ.filter (fun x => deg x = deg down * deg z),
        tr (S down') (𝟙 (S down')) • ∑ aL, ∑ s',
          (categoryLabelModel tr S B B' hB).gn z down' down up j i s s' a aL •
            (vec012 S S' D B B' up i down' s' ≫ S up ◁ vec012 S S' D B B' down down' z aL) := by
  have h := tree_eq_sum_negWeight tr (Finset.univ.filter fun x => deg x = deg down * deg z)
    (fun x s' => vec012 S S' D B B' up i x s') (fun x s' => covec012 S S' D B B' up i x s')
    (fun x aL => vec012 S S' D B B' down x z aL) (fun x aL => covec012 S S' D B B' down x z aL)
    (hL.sum_covec012_comp_vec012 D hcyc hB down z hg)
    (fun x _ => isDualPair_cornerState S S' D B B' hcyc hB up i x 0 1 2 (by decide) (by decide)
      (by decide))
    (vec012 S S' D B B' up j down s) (vec012 S S' D B B' j i z a)
  rw [h]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun aL _ =>
    Finset.sum_congr rfl fun s' _ => congrArg (· • _) ?_)
  refine Eq.trans ?_ ((negWeight_labelledState S S' D B B' hcyc hB hsep (Equiv.refl _)
    (pairsFour z x down up j i) (statesFour s s' a aL)).trans
    (by rw [if_neg (by decide)]; rfl))
  simp only [EdgeObjects.weightAt]
  rfl

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The triangle `b'Lt` pulled back to the bottom, by positive weights. -/
theorem leftPull (z i down' up down : J) (aL s' : I₀)
    (hg : StateSum.Graded.Covers γ deg S (deg up * deg down)) :
    vec012 S S' D B B' up i down' s' ≫ S up ◁ vec012 S S' D B B' down down' z aL ≫
        (α_ _ _ _).inv =
      ∑ j ∈ Finset.univ.filter (fun x => deg x = deg up * deg down),
        tr (S j) (𝟙 (S j)) • ∑ s, ∑ a,
          (categoryLabelModel tr S B B' hB).gp z down' down up j i s s' a aL •
            (vec012 S S' D B B' j i z a ≫ vec012 S S' D B B' up j down s ▷ S z) := by
  have h := tree_eq_sum_posWeight tr (Finset.univ.filter fun x => deg x = deg up * deg down)
    (fun x s => vec012 S S' D B B' up x down s) (fun x s => covec012 S S' D B B' up x down s)
    (fun x a => vec012 S S' D B B' x i z a) (fun x a => covec012 S S' D B B' x i z a)
    (hL.sum_covec012_comp_vec012 D hcyc hB up down hg)
    (fun x _ => isDualPair_cornerState S S' D B B' hcyc hB x i z 0 1 2 (by decide) (by decide)
      (by decide))
    (vec012 S S' D B B' up i down' s') (vec012 S S' D B B' down down' z aL)
  rw [h]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun a _ => congrArg (· • _) ?_)
  refine Eq.trans ?_ ((posWeight_labelledState S S' D B B' hcyc hB hsep (Equiv.refl _)
    (pairsFour z down' down up x i) (statesFour s s' a aL)).trans
    (by rw [if_neg (by decide)]; rfl))
  simp only [EdgeObjects.weightAt]
  rfl

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The triangle `bLR` pushed to the new vertex, by the weights of the odd order. -/
theorem lowerPush (z down' down lo cut : J) (aL s : I₀)
    (hg : StateSum.Graded.Covers γ deg S (deg cut * deg z)) :
    vec012 S S' D B B' down down' z aL ≫ vec021 S S' D B B' lo cut down s ▷ S z ≫
        (α_ _ _ _).hom =
      ∑ cut' ∈ Finset.univ.filter (fun x => deg x = deg cut * deg z),
        tr (S cut') (𝟙 (S cut')) • ∑ aR, ∑ s',
          (categoryLabelModel tr S B B' hB).gp z down' down lo cut cut' s s' aR aL •
            (vec021 S S' D B B' lo cut' down' s' ≫ S' lo ◁ vec012 S S' D B B' cut cut' z aR) := by
  have h := tree_eq_sum_negWeight tr (Finset.univ.filter fun x => deg x = deg cut * deg z)
    (fun x s' => vec021 S S' D B B' lo x down' s') (fun x s' => covec021 S S' D B B' lo x down' s')
    (fun x aR => vec012 S S' D B B' cut x z aR) (fun x aR => covec012 S S' D B B' cut x z aR)
    (hL.sum_covec012_comp_vec012 D hcyc hB cut z hg)
    (fun x _ => isDualPair_cornerState S S' D B B' hcyc hB lo x down' 0 2 1 (by decide) (by decide)
      (by decide))
    (vec021 S S' D B B' lo cut down s) (vec012 S S' D B B' down down' z aL)
  rw [h]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun aR _ =>
    Finset.sum_congr rfl fun s' _ => congrArg (· • _) ?_)
  refine Eq.trans ?_ ((negWeight_labelledState S S' D B B' hcyc hB hsep
    ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩
    (pairsFour z down' down lo cut x) (statesFour s s' aR aL)).trans
    (by rw [if_pos (by decide)]; rfl))
  simp only [EdgeObjects.weightAt]
  rfl

include hinv

/-- The triangle `b'LR` pulled back to the bottom. -/
theorem lowerPull (z down' lo cut cut' : J) (aR s' : I₀)
    (hg : StateSum.Graded.Covers γ deg S ((deg lo)⁻¹ * deg cut)) :
    vec021 S S' D B B' lo cut' down' s' ≫ S' lo ◁ vec012 S S' D B B' cut cut' z aR ≫
        (α_ _ _ _).inv =
      ∑ down ∈ Finset.univ.filter (fun x => deg x = (deg lo)⁻¹ * deg cut),
        tr (S down) (𝟙 (S down)) • ∑ s, ∑ aL,
          (categoryLabelModel tr S B B' hB).gn z down' down lo cut cut' s s' aR aL •
            (vec012 S S' D B B' down down' z aL ≫ vec021 S S' D B B' lo cut down s ▷ S z) := by
  have h := tree_eq_sum_posWeight tr
    (Finset.univ.filter fun x => deg x = (deg lo)⁻¹ * deg cut)
    (fun x s => vec021 S S' D B B' lo cut x s) (fun x s => covec021 S S' D B B' lo cut x s)
    (fun x aL => vec012 S S' D B B' x down' z aL) (fun x aL => covec012 S S' D B B' x down' z aL)
    (hL.sum_covec021_comp_vec021 D hcyc hB hinv lo cut hg)
    (fun x _ => isDualPair_cornerState S S' D B B' hcyc hB x down' z 0 1 2 (by decide) (by decide)
      (by decide))
    (vec021 S S' D B B' lo cut' down' s') (vec012 S S' D B B' cut cut' z aR)
  rw [h]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun aL _ => congrArg (· • _) ?_)
  refine Eq.trans ?_ ((posWeight_labelledState S S' D B B' hcyc hB hsep
    ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩
    (pairsFour z down' x lo cut cut') (statesFour s s' aR aL)).trans
    (by rw [if_pos (by decide)]; rfl))
  simp only [EdgeObjects.weightAt]
  rfl

omit [RightRigidCategory C] [PivotalCategoryB C] hinv in
/-- The triangle `bRt` pushed to the new vertex, by positive weights. -/
theorem rightPush (z cut cut' upRight side : J) (aR s : I₀)
    (hg : StateSum.Graded.Covers γ deg S (deg side * deg z)) :
    vec102 S S' D B B' upRight side cut s ≫ S side ◁ vec201 S S' D B B' cut cut' z aR ≫
        (α_ _ _ _).inv =
      ∑ side' ∈ Finset.univ.filter (fun x => deg x = deg side * deg z),
        tr (S side') (𝟙 (S side')) • ∑ a, ∑ s',
          (categoryLabelModel tr S B B' hB).gp z cut' cut upRight side side' s s' a aR •
            (vec102 S S' D B B' upRight side' cut' s' ≫
              vec012 S S' D B B' side side' z a ▷ S' cut') := by
  have h := tree_eq_sum_posWeight tr (Finset.univ.filter fun x => deg x = deg side * deg z)
    (fun x a => vec012 S S' D B B' side x z a) (fun x a => covec012 S S' D B B' side x z a)
    (fun x s' => vec102 S S' D B B' upRight x cut' s')
    (fun x s' => covec102 S S' D B B' upRight x cut' s')
    (hL.sum_covec012_comp_vec012 D hcyc hB side z hg)
    (fun x _ => isDualPair_cornerState S S' D B B' hcyc hB upRight x cut' 1 0 2 (by decide)
      (by decide) (by decide))
    (vec102 S S' D B B' upRight side cut s) (vec201 S S' D B B' cut cut' z aR)
  rw [h]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun s' _ => congrArg (· • _) ?_)
  refine Eq.trans ?_ ((posWeight_labelledState S S' D B B' hcyc hB hsep
    ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩
    (pairsFour z cut' cut upRight side x) (statesFour s s' a aR)).trans
    (by rw [if_neg (by decide)]; rfl))
  simp only [EdgeObjects.weightAt]
  rfl

/-- The triangle `b'Rt` pulled back to the bottom, by negative weights. -/
theorem rightPull (z cut' upRight side side' : J) (a s' : I₀)
    (hg : StateSum.Graded.Covers γ deg S (deg z * (deg cut')⁻¹)) :
    vec102 S S' D B B' upRight side' cut' s' ≫
        vec012 S S' D B B' side side' z a ▷ S' cut' ≫ (α_ _ _ _).hom =
      ∑ cut ∈ Finset.univ.filter (fun x => deg x = deg cut' * (deg z)⁻¹),
        tr (S cut) (𝟙 (S cut)) • ∑ aR, ∑ s,
          (categoryLabelModel tr S B B' hB).gn z cut' cut upRight side side' s s' a aR •
            (vec102 S S' D B B' upRight side cut s ≫
              S side ◁ vec201 S S' D B B' cut cut' z aR) := by
  have hcompl := hL.sum_covec201_comp_vec201 D hcyc hB hinv cut' z hg
  simp only [fun x => ((D x).tr_id_eq hcyc).symm] at hcompl
  have h := tree_eq_sum_negWeight tr
    (Finset.univ.filter fun x => deg x = deg cut' * (deg z)⁻¹)
    (fun x s => vec102 S S' D B B' upRight side x s)
    (fun x s => covec102 S S' D B B' upRight side x s)
    (fun x aR => vec201 S S' D B B' x cut' z aR) (fun x aR => covec201 S S' D B B' x cut' z aR)
    hcompl
    (fun x _ => isDualPair_cornerState S S' D B B' hcyc hB upRight side x 1 0 2 (by decide)
      (by decide) (by decide))
    (vec012 S S' D B B' side side' z a) (vec102 S S' D B B' upRight side' cut' s')
  rw [h]
  refine Finset.sum_congr rfl fun x _ => congrArg₂ (· • ·) ((D x).tr_id_eq hcyc)
    (Finset.sum_congr rfl fun aR _ => Finset.sum_congr rfl fun s _ => congrArg (· • _) ?_)
  refine Eq.trans ?_ ((negWeight_labelledState S S' D B B' hcyc hB hsep
    ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩
    (pairsFour z cut' x upRight side side') (statesFour s s' a aR)).trans
    (by rw [if_neg (by decide)]; rfl))
  simp only [EdgeObjects.weightAt]
  rfl

end FieldTheoryResults.CouponWeights

end
