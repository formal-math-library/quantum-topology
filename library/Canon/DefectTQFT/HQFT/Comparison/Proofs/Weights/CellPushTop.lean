/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.TopSteps
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.SegmentTree

/-!
# A cell pushed to a private top vertex

The vector of a cell, with the object of the side `z` between the top and its private copy on the
left, is a combination of the vectors of cells at the new vertex, the coefficients being products
of the weights of the three tetrahedra, and conversely.  The slit keeps its degree.

## Main definitions

* `FieldTheoryResults.CouponWeights.cellPushTop`, `FieldTheoryResults.CouponWeights.cellPullTop`: the coefficients.

## Main results

* `FieldTheoryResults.CouponWeights.cellVector_pushTop`, `FieldTheoryResults.CouponWeights.cellVector_pullTop`: the two
  relations.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat TensorNetwork
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w} [Group G] [DecidableEq G]
  {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]
  {J : Type*} [Fintype J] [DecidableEq J] (S S' : J → C) (D : ∀ j, TraceDual tr (S j) (S' j))
  (deg : J → G) {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

section Weights

variable (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

/-- The coefficient of the cell `x'` at the new top and of the state `a'` beside it in the cell `x`
with the state `a`; the left sides are `i` and `j`. -/
def cellPushTop (z i j hi : J) (a : I₀) (x x' : Cell J I₀) (a' : I₀) : k :=
  if x'.downLeft = x.downLeft ∧ x'.cut = x.cut ∧ x'.state 2 = x.state 2 ∧
      deg x'.upLeft = deg z * deg x.upLeft ∧ deg x'.upRight = deg z * deg x.upRight ∧
      deg x'.side = deg z * deg x.side then
    tr (S x'.upLeft) (𝟙 (S x'.upLeft)) * tr (S x'.upRight) (𝟙 (S x'.upRight)) *
        tr (S x'.side) (𝟙 (S x'.side)) *
      ∑ aL, ∑ aR,
        (categoryLabelModel tr S B B' hB).gp x.downLeft j x.upLeft z x'.upLeft i aL a (x'.state 0)
            (x.state 0) *
          (categoryLabelModel tr S B B' hB).gp hi x.upLeft x.upRight z x'.upRight x'.upLeft aR aL
            (x'.state 1) (x.state 1) *
          (categoryLabelModel tr S B B' hB).gn x.cut x.side x.upRight z x'.upRight x'.side aR a'
            (x'.state 3) (x.state 3)
  else 0

/-- The coefficient of the cell `x` with the left side `j` and the state `a` in the cell `x'` at the
new top with the state `a'` beside it; the side `p` is the right side of `x`. -/
def cellPullTop (z i p hi : J) (x' : Cell J I₀) (a' : I₀) (j : J) (a : I₀) (x : Cell J I₀) : k :=
  if x.downLeft = x'.downLeft ∧ x.cut = x'.cut ∧ x.state 2 = x'.state 2 ∧ x.side = p ∧
      deg x.upRight = deg x.side * (deg x'.cut)⁻¹ ∧ deg x.upLeft = deg x.upRight * deg hi ∧
      deg j = deg x.upLeft * deg x'.downLeft then
    tr (S x.upRight) (𝟙 (S x.upRight)) * tr (S x.upLeft) (𝟙 (S x.upLeft)) *
        tr (S j) (𝟙 (S j)) *
      ∑ aL, ∑ aR,
        (categoryLabelModel tr S B B' hB).gn x'.downLeft j x.upLeft z x'.upLeft i aL a (x'.state 0)
            (x.state 0) *
          (categoryLabelModel tr S B B' hB).gn hi x.upLeft x.upRight z x'.upRight x'.upLeft aR aL
            (x'.state 1) (x.state 1) *
          (categoryLabelModel tr S B B' hB).gp x'.cut x.side x.upRight z x'.upRight x'.side aR a'
            (x'.state 3) (x.state 3)
  else 0

end Weights

variable {S S' deg B B'} (hS : ∀ j, γ.component (deg j) (S j))

/-- A cell behind its first triangle, with any morphism `g` right of the slit. -/
def topBlock (t : G × J × J) (cut : J) {U V A W : C} (v : U ⟶ A ⊗ S t.2.1)
    (g : A ⟶ V ⊗ S' cut) (q : W ⟶ S' t.2.2 ⊗ S cut) : U ⊗ W ⟶ V ⊗ cutObj S S' R t :=
  (node v g (𝟙 (S t.2.1)) ⊗ₘ q) ⊗≫ V ◁ cutIota S S' D hR hS t cut

section Relations

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [Fintype J]
  [DecidableEq J] in
/-- A triangle beside the side `z` goes out of the block. -/
theorem topBlock_comp (t : G × J × J) (cut : J) {U V V' A W : C} (v : U ⟶ A ⊗ S t.2.1)
    (g : A ⟶ V' ⊗ S' cut) (h : V' ⟶ V) (q : W ⟶ S' t.2.2 ⊗ S cut) :
    topBlock hR D hS t cut v (g ≫ h ▷ S' cut) q =
      topBlock hR D hS t cut v g q ≫ h ▷ cutObj S S' R t := by
  calc topBlock hR D hS t cut v (g ≫ h ▷ S' cut) q =
      (U ◁ q ≫ (node v g (𝟙 (S t.2.1))) ▷ (S' t.2.2 ⊗ S cut)) ⊗≫
        (h ▷ cutBlock S S' t.2.1 t.2.2 cut ≫ V ◁ cutIota S S' D hR hS t cut) := by
        simp only [topBlock, node, tensorHom_def', comp_whiskerRight,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
        simp only [monoidalComp, Category.assoc]
        monoidal
    _ = _ := by
      rw [← whisker_exchange]
      simp only [topBlock, tensorHom_def' (node v g (𝟙 (S t.2.1))) q, monoidalComp, Category.assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [Fintype J]
  [DecidableEq J] in
/-- A triangle at the slit passes to the triangle right of it. -/
theorem topBlock_pass (t : G × J × J) (cut : J) {U A A' V W : C} (v : U ⟶ A ⊗ S t.2.1)
    (h : A ⟶ A') (g : A' ⟶ V ⊗ S' cut) (q : W ⟶ S' t.2.2 ⊗ S cut) :
    topBlock hR D hS t cut (v ≫ h ▷ S t.2.1) g q = topBlock hR D hS t cut v (h ≫ g) q := by
  simp [topBlock, node, MonoidalCategory.tensorHom_def]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [Fintype J]
  [DecidableEq J] in
/-- A triangle left of the slit passes into the block. -/
theorem whiskerRight_topBlock (t : G × J × J) (cut : J) {U U' V A W : C} (h : U' ⟶ U)
    (v : U ⟶ A ⊗ S t.2.1) (g : A ⟶ V ⊗ S' cut) (q : W ⟶ S' t.2.2 ⊗ S cut) :
    h ▷ W ≫ topBlock hR D hS t cut v g q = topBlock hR D hS t cut (h ≫ v) g q := by
  simp only [topBlock, node, monoidalComp, ← Category.assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp]

omit [MonoidalLinear k C] [PivotalCategoryB C] [Fintype J] [DecidableEq J] in
/-- A block is additive in the triangle above the slit. -/
theorem topBlock_sum_left {ι : Type*} (t : G × J × J) (cut : J) {U V A W : C} (s : Finset ι)
    (v : ι → (U ⟶ A ⊗ S t.2.1)) (g : A ⟶ V ⊗ S' cut) (q : W ⟶ S' t.2.2 ⊗ S cut) :
    topBlock hR D hS t cut (∑ i ∈ s, v i) g q = ∑ i ∈ s, topBlock hR D hS t cut (v i) g q := by
  simp [topBlock, node, MonoidalCategory.tensorHom_def, monoidalComp, Preadditive.sum_comp,
    CategoryTheory.sum_whiskerRight]

omit [PivotalCategoryB C] [Fintype J] [DecidableEq J] in
/-- A block is homogeneous in the triangle above the slit. -/
theorem topBlock_smul_left (t : G × J × J) (cut : J) {U V A W : C} (c : k)
    (v : U ⟶ A ⊗ S t.2.1) (g : A ⟶ V ⊗ S' cut) (q : W ⟶ S' t.2.2 ⊗ S cut) :
    topBlock hR D hS t cut (c • v) g q = c • topBlock hR D hS t cut v g q := by
  simp [topBlock, node, MonoidalCategory.tensorHom_def, monoidalComp]

omit [MonoidalLinear k C] [PivotalCategoryB C] [Fintype J] [DecidableEq J] in
/-- A block is additive in the triangle right of the slit. -/
theorem topBlock_sum {ι : Type*} (t : G × J × J) (cut : J) {U V A W : C} (v : U ⟶ A ⊗ S t.2.1)
    (s : Finset ι) (g : ι → (A ⟶ V ⊗ S' cut)) (q : W ⟶ S' t.2.2 ⊗ S cut) :
    topBlock hR D hS t cut v (∑ i ∈ s, g i) q = ∑ i ∈ s, topBlock hR D hS t cut v (g i) q := by
  simp [topBlock, node, MonoidalCategory.tensorHom_def, monoidalComp, Preadditive.sum_comp,
    Preadditive.comp_sum, CategoryTheory.sum_whiskerRight]

omit [PivotalCategoryB C] [Fintype J] [DecidableEq J] in
/-- A block is homogeneous in the triangle right of the slit. -/
theorem topBlock_smul (t : G × J × J) (cut : J) {U V A W : C} (v : U ⟶ A ⊗ S t.2.1) (c : k)
    (g : A ⟶ V ⊗ S' cut) (q : W ⟶ S' t.2.2 ⊗ S cut) :
    topBlock hR D hS t cut v (c • g) q = c • topBlock hR D hS t cut v g q := by
  simp [topBlock, node, MonoidalCategory.tensorHom_def, monoidalComp]

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hL : StateSum.Graded.IsLabelFamily k γ deg S)
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

include hcyc hsep hL hB

omit [PivotalCategoryB C] in
/-- **A cell pushed to the new top.** -/
theorem cellVector_pushTop (z i j : J) (a : I₀) (t : G × J × J) (x : Cell J I₀)
    (hu : StateSum.Graded.Covers γ deg S (deg z * deg x.upLeft))
    (hr : StateSum.Graded.Covers γ deg S (deg z * deg x.upRight))
    (hs : StateSum.Graded.Covers γ deg S (deg z * deg x.side)) :
    vec012 S S' D B B' z i j a ≫ S z ◁ cellVector S S' D B B' hR hS t j x ≫ (α_ _ _ _).inv =
      ∑ x', ∑ a', cellPushTop S deg B B' hB z i j t.2.1 a x x' a' •
        (cellVector S S' D B B' hR hS t i x' ≫
          vec012 S S' D B B' z x'.side x.side a' ▷ cutObj S S' R t) := by
  classical
  set q := vec021 S S' D B B' t.2.2 x.cut x.downLeft (x.state 2)
  set v := S z ◁ vec012 S S' D B B' x.upRight x.upLeft t.2.1 (x.state 1) ≫ (α_ _ _ _).inv
  set g := S z ◁ vec102 S S' D B B' x.upRight x.side x.cut (x.state 3) ≫ (α_ _ _ _).inv
  have hsplit : vec012 S S' D B B' z i j a ≫ S z ◁ cellVector S S' D B B' hR hS t j x ≫
        (α_ _ _ _).inv =
      (vec012 S S' D B B' z i j a ≫ S z ◁ vec012 S S' D B B' x.upLeft j x.downLeft (x.state 0) ≫
        (α_ _ _ _).inv) ≫ topBlock hR D hS t x.cut v g q := by
    simp only [cellVector, topBlock, node, q, v, g, MonoidalCategory.tensorHom_def,
      monoidalComp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal
  rw [hsplit, leftPushTop hL D hcyc hsep hB z i j x.upLeft x.downLeft a (x.state 0) hu]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, whiskerRight_topBlock, v,
    leftPushTop hL D hcyc hsep hB z _ x.upLeft x.upRight t.2.1 _ (x.state 1) hr, topBlock_sum_left,
    topBlock_smul_left, topBlock_pass, g,
    rightPushTop hL D hcyc hsep hB z _ x.upRight x.side x.cut _ (x.state 3) hs, topBlock_sum,
    topBlock_smul, topBlock_comp, Finset.smul_sum, Preadditive.comp_sum, Linear.comp_smul,
    smul_smul]
  rw [sum_reorder]
  have hR' : ∀ (x' : Cell J I₀), (∑ a', cellPushTop S deg B B' hB z i j t.2.1 a x x' a' •
        (cellVector S S' D B B' hR hS t i x' ≫
          vec012 S S' D B B' z x'.side x.side a' ▷ cutObj S S' R t)) =
      if x'.downLeft = x.downLeft ∧ x'.cut = x.cut ∧ x'.state 2 = x.state 2 ∧
          x'.upLeft ∈ Finset.univ.filter (fun y => deg y = deg z * deg x.upLeft) ∧
          x'.upRight ∈ Finset.univ.filter (fun y => deg y = deg z * deg x.upRight) ∧
          x'.side ∈ Finset.univ.filter (fun y => deg y = deg z * deg x.side) then
        ∑ a', cellPushTop S deg B B' hB z i j t.2.1 a x x' a' •
          (cellVector S S' D B B' hR hS t i x' ≫
            vec012 S S' D B B' z x'.side x.side a' ▷ cutObj S S' R t)
      else 0 := fun x' => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · rfl
    · simp [cellPushTop, h]
  rw [Finset.sum_congr rfl fun x' _ => hR' x', sum_changedTop]
  refine Finset.sum_congr rfl fun d hd' => Finset.sum_congr rfl fun c hc' =>
    Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun s₀ _ => Finset.sum_congr rfl
      fun s₁ _ => Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun a' _ => ?_
  simp only [cellPushTop, (Finset.mem_filter.1 hd').2, (Finset.mem_filter.1 hc').2,
    (Finset.mem_filter.1 he).2, Matrix.cons_val, and_self, if_true, Finset.mul_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun aL _ => Finset.sum_congr rfl fun aR _ =>
    congrArg₂ (· • ·) (by ring) ?_
  rw [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  change _ = (_ ≫ (node _ _ _ ⊗ₘ _)) ⊗≫ 𝟙 _ ≫ _
  simp only [topBlock, node, q, monoidalComp, Category.assoc, Matrix.cons_val, Category.id_comp,
    MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight]

variable (hinv : ∀ g, StateSum.Graded.Covers γ deg S (deg g)⁻¹)

include hinv

/-- **A cell at the new top pulled back**, in front of morphisms `f` at its right side. -/
theorem cellVector_pullTop (z i p : J) (a' : I₀) (t : G × J × J) (x' : Cell J I₀)
    (hr : StateSum.Graded.Covers γ deg S (deg p * (deg x'.cut)⁻¹))
    (hu : StateSum.Graded.Covers γ deg S (deg p * (deg x'.cut)⁻¹ * deg t.2.1))
    (hj : StateSum.Graded.Covers γ deg S
      (deg p * (deg x'.cut)⁻¹ * deg t.2.1 * deg x'.downLeft))
    {Y : C} (f : ∀ u, S z ⊗ S u ⟶ Y) :
    cellVector S S' D B B' hR hS t i x' ≫
        (vec012 S S' D B B' z x'.side p a' ≫ f p) ▷ cutObj S S' R t =
      ∑ j, ∑ a, ∑ x, cellPullTop S deg B B' hB z i p t.2.1 x' a' j a x •
        (vec012 S S' D B B' z i j a ≫ S z ◁ cellVector S S' D B B' hR hS t j x ≫ (α_ _ _ _).inv ≫
          f x.side ▷ cutObj S S' R t) := by
  classical
  set q := vec021 S S' D B B' t.2.2 x'.cut x'.downLeft (x'.state 2)
  set k₀ := f p ▷ cutObj S S' R t
  have hstart : cellVector S S' D B B' hR hS t i x' ≫
        (vec012 S S' D B B' z x'.side p a' ≫ f p) ▷ cutObj S S' R t =
      vec012 S S' D B B' x'.upLeft i x'.downLeft (x'.state 0) ≫
        topBlock hR D hS t x'.cut (vec012 S S' D B B' x'.upRight x'.upLeft t.2.1 (x'.state 1))
          (vec102 S S' D B B' x'.upRight x'.side x'.cut (x'.state 3) ≫
            vec012 S S' D B B' z x'.side p a' ▷ S' x'.cut) q ≫ k₀ := by
    rw [topBlock_comp]
    simp only [cellVector, topBlock, q, k₀, node, monoidalComp, comp_whiskerRight, Category.assoc,
      MonoidalCategory.tensorHom_def]
    monoidal
  have hrp : vec102 S S' D B B' x'.upRight x'.side x'.cut (x'.state 3) ≫
        vec012 S S' D B B' z x'.side p a' ▷ S' x'.cut =
      (∑ r ∈ Finset.univ.filter (fun y => deg y = deg p * (deg x'.cut)⁻¹),
        tr (S r) (𝟙 (S r)) • ∑ s, ∑ aR,
          (categoryLabelModel tr S B B' hB).gp x'.cut p r z x'.upRight x'.side aR a' (x'.state 3)
              s •
            (vec012 S S' D B B' z x'.upRight r aR ≫
              S z ◁ vec102 S S' D B B' r p x'.cut s)) ≫ (α_ _ _ _).inv := by
    rw [← rightPullTop hL D hcyc hsep hB hinv z x'.upRight x'.side p x'.cut a' (x'.state 3) hr]
    simp
  have hup : ∀ (u' r' r h : J) (aR s' : I₀), StateSum.Graded.Covers γ deg S (deg r * deg h) →
      vec012 S S' D B B' r' u' h s' ≫ vec012 S S' D B B' z r' r aR ▷ S h =
        (∑ u ∈ Finset.univ.filter (fun y => deg y = deg r * deg h),
          tr (S u) (𝟙 (S u)) • ∑ s, ∑ aL,
            (categoryLabelModel tr S B B' hB).gn h u r z r' u' aR aL s' s •
              (vec012 S S' D B B' z u' u aL ≫ S z ◁ vec012 S S' D B B' r u h s)) ≫
          (α_ _ _ _).inv := fun u' r' r h aR s' hg => by
    rw [← leftPullTop hL D hcyc hsep hB z u' r' r h aR s' hg]
    simp
  rw [hstart, hrp]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, topBlock_sum, topBlock_smul,
    ← topBlock_pass hR D hS t _ _ (vec012 S S' D B B' z x'.upRight _ _), Preadditive.comp_sum,
    Linear.comp_smul, Finset.smul_sum, smul_smul]
  refine (Finset.sum_congr rfl fun r hr' => Finset.sum_congr rfl fun s₃ _ =>
    Finset.sum_congr rfl fun aR _ => congrArg (fun m => _ • (_ ≫ m ≫ k₀))
      (congrArg (fun v => topBlock hR D hS t x'.cut v _ q)
        (hup x'.upLeft x'.upRight r t.2.1 aR (x'.state 1)
          (by rwa [(Finset.mem_filter.1 hr').2])))).trans ?_
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, topBlock_sum_left,
    topBlock_smul_left, ← whiskerRight_topBlock hR D hS t _ (vec012 S S' D B B' z x'.upLeft _ _),
    Preadditive.comp_sum, Linear.comp_smul, Finset.smul_sum, smul_smul]
  refine (Finset.sum_congr rfl fun r hr' => Finset.sum_congr rfl fun s₃ _ =>
    Finset.sum_congr rfl fun aR _ => Finset.sum_congr rfl fun u hu' =>
    Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun aL _ => congrArg (_ • ·)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (hup i x'.upLeft u x'.downLeft aL (x'.state 0)
          (by rwa [(Finset.mem_filter.1 hu').2, (Finset.mem_filter.1 hr').2])))))).trans ?_
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Finset.smul_sum, smul_smul]
  refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
  rw [sum_reorder_pull]
  have hR' : ∀ (j : J) (a : I₀) (x : Cell J I₀),
      cellPullTop S deg B B' hB z i p t.2.1 x' a' j a x •
        (vec012 S S' D B B' z i j a ≫ S z ◁ cellVector S S' D B B' hR hS t j x ≫ (α_ _ _ _).inv ≫
          f x.side ▷ cutObj S S' R t) =
      if x.downLeft = x'.downLeft ∧ x.cut = x'.cut ∧ x.state 2 = x'.state 2 ∧
          x.upLeft ∈ (Finset.univ : Finset J) ∧ x.upRight ∈ (Finset.univ : Finset J) ∧
          x.side ∈ ({p} : Finset J) then
        cellPullTop S deg B B' hB z i p t.2.1 x' a' j a x •
          (vec012 S S' D B B' z i j a ≫ S z ◁ cellVector S S' D B B' hR hS t j x ≫
            (α_ _ _ _).inv ≫ f x.side ▷ cutObj S S' R t)
      else 0 := fun j a x => by
    simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
    split_ifs with h
    · rfl
    · rw [cellPullTop, if_neg fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩, zero_smul]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    ((Finset.sum_congr rfl fun x _ => hR' j a x).trans (sum_changedTop _ _ _ _ _ _ _)).symm)
  simp only [Finset.sum_singleton]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s₀ _ => ?_
  refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₃ _ => ?_
  simp only [cellPullTop, Matrix.cons_val, true_and]
  split_ifs with h
  · simp only [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun aL _ => Finset.sum_congr rfl fun aR _ =>
      congrArg₂ (· • ·) (by ring) ?_
    simp only [cellVector, topBlock, q, k₀, node, monoidalComp, Category.assoc,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.tensorHom_def,
      Matrix.cons_val]
    monoidal
  · simp

end Relations

end FieldTheoryResults.CouponWeights

end
