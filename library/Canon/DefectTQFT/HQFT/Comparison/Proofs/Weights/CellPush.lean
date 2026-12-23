/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.BottomSteps
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.SegmentTree

/-!
# A cell pushed to a private bottom vertex

The vector of a cell, with the object of the side `z` between the bottom and its private copy on the
right, is pushed through the induced object of the slit.  It is then a combination of the vectors
of cells at the new vertex, the coefficients being products of the weights of the three
tetrahedra, and conversely.

## Main definitions

* `FieldTheoryResults.CouponWeights.cellPush`, `FieldTheoryResults.CouponWeights.cellPull`: the coefficients.

## Main results

* `FieldTheoryResults.CouponWeights.cellVector_push`, `FieldTheoryResults.CouponWeights.cellVector_pull`: the two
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

/-- The coefficient of the cell `x'` at the new vertex and of the state `a'` beside it in the cell
`x` with the state `a`; the left sides are `i` and `j`. -/
def cellPush (z i j lo : J) (a : I₀) (x x' : Cell J I₀) (a' : I₀) : k :=
  if x'.upLeft = x.upLeft ∧ x'.upRight = x.upRight ∧ x'.state 1 = x.state 1 ∧
      deg x'.downLeft = deg x.downLeft * deg z ∧ deg x'.cut = deg x.cut * deg z ∧
      deg x'.side = deg x.side * deg z then
    tr (S x'.downLeft) (𝟙 (S x'.downLeft)) * tr (S x'.cut) (𝟙 (S x'.cut)) *
        tr (S x'.side) (𝟙 (S x'.side)) *
      ∑ aL, ∑ aR,
        (categoryLabelModel tr S B B' hB).gn z x'.downLeft x.downLeft x.upLeft j i (x.state 0)
            (x'.state 0)
            a aL *
          (categoryLabelModel tr S B B' hB).gp z x'.downLeft x.downLeft lo x.cut x'.cut (x.state 2)
            (x'.state 2) aR aL *
          (categoryLabelModel tr S B B' hB).gp z x'.cut x.cut x.upRight x.side x'.side (x.state 3)
            (x'.state 3) a' aR
  else 0

/-- The coefficient of the cell `x` with the left side `j` and the state `a` in the cell `x'` at
the new vertex with the state `a'` beside it; the side `p` is the right side of `x`. -/
def cellPull (z i p lo : J) (x' : Cell J I₀) (a' : I₀) (j : J) (a : I₀)
    (x : Cell J I₀) : k :=
  if x.upLeft = x'.upLeft ∧ x.upRight = x'.upRight ∧ x.state 1 = x'.state 1 ∧ x.side = p ∧
      deg x.cut = deg x'.cut * (deg z)⁻¹ ∧ deg x.downLeft = (deg lo)⁻¹ * deg x.cut ∧
      deg j = deg x.upLeft * deg x.downLeft then
    tr (S x.cut) (𝟙 (S x.cut)) * tr (S x.downLeft) (𝟙 (S x.downLeft)) * tr (S j) (𝟙 (S j)) *
      ∑ aL, ∑ aR,
        (categoryLabelModel tr S B B' hB).gp z x'.downLeft x.downLeft x.upLeft j i (x.state 0)
            (x'.state 0)
            a aL *
          (categoryLabelModel tr S B B' hB).gn z x'.downLeft x.downLeft lo x.cut x'.cut (x.state 2)
            (x'.state 2) aR aL *
          (categoryLabelModel tr S B B' hB).gn z x'.cut x.cut x.upRight x.side x'.side (x.state 3)
            (x'.state 3) a' aR
  else 0

end Weights

variable {S S' deg B B'} (hS : ∀ j, γ.component (deg j) (S j))

/-- A block at a cut with the object of `z` pushed through: everything after the two outer
triangles of a cell. -/
def blockPush (t : G × J × J) (z side cut : J) {U W : C}
    (P : U ⟶ (S side ⊗ S' cut) ⊗ S t.2.1) (q : W ⟶ S' t.2.2 ⊗ (S cut ⊗ S z)) :
    U ⊗ W ⟶ (S side ⊗ S z) ⊗ cutObj S S' R (shiftSlit deg z t) :=
  (P ⊗ₘ q) ⊗≫ S side ◁ (cutIota S S' D hR hS t cut ▷ S z ≫ pushCut S S' D hR hS t z) ≫
    (α_ _ _ _).inv

/-- A block at the new vertex behind the triangle `g` right of it. -/
def blockEnd (t : G × J × J) (z side cut' upRight : J) {U W : C}
    (v : U ⟶ S upRight ⊗ S t.2.1) (g : S upRight ⟶ (S side ⊗ S z) ⊗ S' cut')
    (q : W ⟶ S' t.2.2 ⊗ S cut') :
    U ⊗ W ⟶ (S side ⊗ S z) ⊗ cutObj S S' R (shiftSlit deg z t) :=
  (node v g (𝟙 (S t.2.1)) ⊗ₘ q) ⊗≫
    (S side ⊗ S z) ◁ cutIota S S' D hR hS (shiftSlit deg z t) cut'

section Relations

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hL : StateSum.Graded.IsLabelFamily k γ deg S)
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

include hcyc hsep

omit [PivotalCategoryB C] [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] in
/-- The triangle at the right end goes into the push of the block. -/
theorem blockPush_vec012 (t : G × J × J) (z side cut cut' upRight : J) {U W : C}
    (v : U ⟶ S upRight ⊗ S t.2.1) (g : S upRight ⟶ S side ⊗ S' cut)
    (q : W ⟶ S' t.2.2 ⊗ S cut') (aR : I₀) (hdeg : deg cut' = deg cut * deg z) :
    blockPush hR D hS t z side cut (node v g (𝟙 (S t.2.1)))
        (q ≫ S' t.2.2 ◁ vec012 S S' D B B' cut cut' z aR) =
      blockEnd hR D hS t z side cut' upRight v
        (g ≫ S side ◁ vec201 S S' D B B' cut cut' z aR ≫ (α_ _ _ _).inv) q := by
  have key := cutIota_pushCut S S' D B B' hR hS hcyc hsep t z cut cut' aR hdeg
  calc blockPush hR D hS t z side cut (node v g (𝟙 (S t.2.1)))
        (q ≫ S' t.2.2 ◁ vec012 S S' D B B' cut cut' z aR) =
      U ◁ q ⊗≫ (node v g (𝟙 (S t.2.1))) ▷ (S' t.2.2 ⊗ S cut') ⊗≫ S side ◁
        (S' cut ◁ ((S t.2.1 ⊗ S' t.2.2) ◁ vec012 S S' D B B' cut cut' z aR ≫ (α_ _ _ _).inv) ≫
          (α_ _ _ _).inv ≫ cutIota S S' D hR hS t cut ▷ S z ≫ pushCut S S' D hR hS t z) ≫
        (α_ _ _ _).inv := by
        simp only [blockPush, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
          monoidalComp, Category.assoc]
        rw [← whisker_exchange_assoc]
        monoidal
    _ = _ := by
      rw [key]
      simp only [blockEnd, node, tensorHom_def', comp_whiskerRight, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, monoidalComp, Category.assoc]
      monoidal

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [Fintype J] [DecidableEq J]
  [Fintype I₀] [DecidableEq I₀] hcyc hsep in
/-- The triangle beside the side `z` goes out of the block. -/
theorem blockEnd_vec102 (t : G × J × J) (z side side' cut' upRight : J) {U W : C}
    (v : U ⟶ S upRight ⊗ S t.2.1) (g : S upRight ⟶ S side' ⊗ S' cut')
    (q : W ⟶ S' t.2.2 ⊗ S cut') (h : S side' ⟶ S side ⊗ S z) :
    blockEnd hR D hS t z side cut' upRight v (g ≫ h ▷ S' cut') q =
      ((node v g (𝟙 (S t.2.1)) ⊗ₘ q) ⊗≫
          S side' ◁ cutIota S S' D hR hS (shiftSlit deg z t) cut') ≫
        h ▷ cutObj S S' R (shiftSlit deg z t) := by
  calc blockEnd hR D hS t z side cut' upRight v (g ≫ h ▷ S' cut') q =
      (U ◁ q ≫ (node v g (𝟙 (S t.2.1))) ▷ (S' t.2.2 ⊗ S cut')) ⊗≫
        (h ▷ cutBlock S S' t.2.1 t.2.2 cut' ≫
          (S side ⊗ S z) ◁ cutIota S S' D hR hS (shiftSlit deg z t) cut') := by
        simp only [blockEnd, node, tensorHom_def', comp_whiskerRight,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
        simp only [monoidalComp, Category.assoc]
        monoidal
    _ = _ := by
      rw [← whisker_exchange]
      simp only [tensorHom_def' (node v g (𝟙 (S t.2.1))) q, monoidalComp, Category.assoc]

omit [MonoidalLinear k C] [PivotalCategoryB C] [Fintype J] [DecidableEq J] [Fintype I₀]
  [DecidableEq I₀] hcyc hsep in
/-- The push of a block is additive in its lower part. -/
theorem blockPush_sum {ι : Type*} (t : G × J × J) (z side cut : J) {U W : C}
    (P : U ⟶ (S side ⊗ S' cut) ⊗ S t.2.1) (s : Finset ι)
    (q : ι → (W ⟶ S' t.2.2 ⊗ (S cut ⊗ S z))) :
    blockPush hR D hS t z side cut P (∑ i ∈ s, q i) =
      ∑ i ∈ s, blockPush hR D hS t z side cut P (q i) := by
  simp [blockPush, MonoidalCategory.tensorHom_def, monoidalComp, Preadditive.sum_comp,
    Preadditive.comp_sum, CategoryTheory.whiskerLeft_sum]

omit [PivotalCategoryB C] [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] hcyc hsep in
/-- The push of a block is homogeneous in its lower part. -/
theorem blockPush_smul (t : G × J × J) (z side cut : J) {U W : C}
    (P : U ⟶ (S side ⊗ S' cut) ⊗ S t.2.1) (c : k) (q : W ⟶ S' t.2.2 ⊗ (S cut ⊗ S z)) :
    blockPush hR D hS t z side cut P (c • q) = c • blockPush hR D hS t z side cut P q := by
  simp [blockPush, MonoidalCategory.tensorHom_def, monoidalComp]

omit [MonoidalLinear k C] [PivotalCategoryB C] [Fintype J] [DecidableEq J] [Fintype I₀]
  [DecidableEq I₀] hcyc hsep in
/-- The end of a block is additive in the triangle right of it. -/
theorem blockEnd_sum {ι : Type*} (t : G × J × J) (z side cut' upRight : J) {U W : C}
    (v : U ⟶ S upRight ⊗ S t.2.1) (s : Finset ι)
    (g : ι → (S upRight ⟶ (S side ⊗ S z) ⊗ S' cut')) (q : W ⟶ S' t.2.2 ⊗ S cut') :
    blockEnd hR D hS t z side cut' upRight v (∑ i ∈ s, g i) q =
      ∑ i ∈ s, blockEnd hR D hS t z side cut' upRight v (g i) q := by
  simp [blockEnd, node, MonoidalCategory.tensorHom_def, monoidalComp, Preadditive.sum_comp,
    Preadditive.comp_sum, CategoryTheory.sum_whiskerRight]

omit [PivotalCategoryB C] [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] hcyc hsep in
/-- The end of a block is homogeneous in the triangle right of it. -/
theorem blockEnd_smul (t : G × J × J) (z side cut' upRight : J) {U W : C}
    (v : U ⟶ S upRight ⊗ S t.2.1) (c : k) (g : S upRight ⟶ (S side ⊗ S z) ⊗ S' cut')
    (q : W ⟶ S' t.2.2 ⊗ S cut') :
    blockEnd hR D hS t z side cut' upRight v (c • g) q =
      c • blockEnd hR D hS t z side cut' upRight v g q := by
  simp [blockEnd, node, MonoidalCategory.tensorHom_def, monoidalComp]

include hL hB

omit [PivotalCategoryB C] in
/-- **A cell pushed to the new vertex.** -/
theorem cellVector_push (z i j : J) (a : I₀) (t : G × J × J) (x : Cell J I₀)
    (hd : StateSum.Graded.Covers γ deg S (deg x.downLeft * deg z))
    (hc : StateSum.Graded.Covers γ deg S (deg x.cut * deg z))
    (hs : StateSum.Graded.Covers γ deg S (deg x.side * deg z)) :
    vec012 S S' D B B' j i z a ≫ cellVector S S' D B B' hR hS t j x ▷ S z ≫ (α_ _ _ _).hom ≫
        S x.side ◁ pushCut S S' D hR hS t z ≫ (α_ _ _ _).inv =
      ∑ x', ∑ a', cellPush S deg B B' hB z i j t.2.2 a x x' a' •
        (cellVector S S' D B B' hR hS (shiftSlit deg z t) i x' ≫
          vec012 S S' D B B' x.side x'.side z a' ▷ cutObj S S' R (shiftSlit deg z t)) := by
  classical
  set v := vec012 S S' D B B' x.upRight x.upLeft t.2.1 (x.state 1)
  set P := node v (vec102 S S' D B B' x.upRight x.side x.cut (x.state 3)) (𝟙 (S t.2.1))
  set Q := vec021 S S' D B B' t.2.2 x.cut x.downLeft (x.state 2) ▷ S z ≫ (α_ _ _ _).hom
  have hsplit : vec012 S S' D B B' j i z a ≫ cellVector S S' D B B' hR hS t j x ▷ S z ≫
        (α_ _ _ _).hom ≫ S x.side ◁ pushCut S S' D hR hS t z ≫ (α_ _ _ _).inv =
      (vec012 S S' D B B' j i z a ≫ vec012 S S' D B B' x.upLeft j x.downLeft (x.state 0) ▷ S z ≫
        (α_ _ _ _).hom) ≫ blockPush hR D hS t z x.side x.cut P Q := by
    simp only [cellVector, blockPush, node, P, Q, v, MonoidalCategory.tensorHom_def,
      monoidalComp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal
  have hleft : ∀ {W : C} (f : W ⟶ S x.downLeft ⊗ S z),
      S x.upLeft ◁ f ≫ blockPush hR D hS t z x.side x.cut P Q =
        blockPush hR D hS t z x.side x.cut P (f ≫ Q) := fun f => by
    simp only [blockPush, monoidalComp, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp]
  rw [hsplit, leftPush hL D hcyc hsep hB z i j x.upLeft x.downLeft a (x.state 0) hd]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, hleft, Q,
    lowerPush hL D hcyc hsep hB z _ x.downLeft t.2.2 x.cut _ (x.state 2) hc, blockPush_sum,
        blockPush_smul,
    Finset.smul_sum, Preadditive.comp_sum, Linear.comp_smul, smul_smul]
  -- the triangle at the right end in place of its mate
  refine (Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun aL _ =>
    Finset.sum_congr rfl fun s₀ _ => Finset.sum_congr rfl fun c hc' =>
    Finset.sum_congr rfl fun aR _ => Finset.sum_congr rfl fun s₂ _ =>
      congrArg (fun m => _ • (_ ≫ m)) ((blockPush_vec012 hR D hS hcyc hsep t z x.side x.cut c
        x.upRight v (vec102 S S' D B B' x.upRight x.side x.cut (x.state 3))
        (vec021 S S' D B B' t.2.2 c d s₂) aR (Finset.mem_filter.1 hc').2).trans
      (congrArg (fun g => blockEnd hR D hS t z x.side c x.upRight v g _)
        (rightPush hL D hcyc hsep hB z x.cut c x.upRight x.side aR (x.state 3) hs)))).trans ?_
  simp only [Finset.smul_sum, blockEnd_sum, blockEnd_smul, smul_smul, Preadditive.comp_sum,
      Linear.comp_smul,
    blockEnd_vec102]
  rw [sum_reorder]
  have hR' : ∀ (x' : Cell J I₀), (∑ a', cellPush S deg B B' hB z i j t.2.2 a x x' a' •
        (cellVector S S' D B B' hR hS (shiftSlit deg z t) i x' ≫
          vec012 S S' D B B' x.side x'.side z a' ▷ cutObj S S' R (shiftSlit deg z t))) =
      if x'.upLeft = x.upLeft ∧ x'.upRight = x.upRight ∧ x'.state 1 = x.state 1 ∧
          x'.downLeft ∈ Finset.univ.filter (fun y => deg y = deg x.downLeft * deg z) ∧
          x'.cut ∈ Finset.univ.filter (fun y => deg y = deg x.cut * deg z) ∧
          x'.side ∈ Finset.univ.filter (fun y => deg y = deg x.side * deg z) then
        ∑ a', cellPush S deg B B' hB z i j t.2.2 a x x' a' •
          (cellVector S S' D B B' hR hS (shiftSlit deg z t) i x' ≫
            vec012 S S' D B B' x.side x'.side z a' ▷ cutObj S S' R (shiftSlit deg z t))
      else 0 := fun x' => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · rfl
    · simp [cellPush, h]
  rw [Finset.sum_congr rfl fun x' _ => hR' x', sum_changed]
  refine Finset.sum_congr rfl fun d hd' => Finset.sum_congr rfl fun c hc' =>
    Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun s₀ _ => Finset.sum_congr rfl
      fun s₂ _ => Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun a' _ => ?_
  simp only [cellPush, (Finset.mem_filter.1 hd').2, (Finset.mem_filter.1 hc').2,
    (Finset.mem_filter.1 he).2, Matrix.cons_val, and_self, if_true, Finset.mul_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun aL _ => Finset.sum_congr rfl fun aR _ =>
    congrArg₂ (· • ·) (by ring) ?_
  rw [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  change _ = (_ ≫ (node v _ _ ⊗ₘ _)) ⊗≫ 𝟙 _ ≫ _
  simp only [node, monoidalComp, Category.assoc, Matrix.cons_val, Category.id_comp,
    MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight]

variable (hinv : ∀ g, StateSum.Graded.Covers γ deg S (deg g)⁻¹)

include hinv

/-- **A cell at the new vertex pulled back**, in front of morphisms `f` at its right side. -/
theorem cellVector_pull (z i p : J) (a' : I₀) (t : G × J × J) (x' : Cell J I₀)
    (hc : StateSum.Graded.Covers γ deg S (deg z * (deg x'.cut)⁻¹))
    (hd : StateSum.Graded.Covers γ deg S ((deg t.2.2)⁻¹ * (deg x'.cut * (deg z)⁻¹)))
    (hj : StateSum.Graded.Covers γ deg S
      (deg x'.upLeft * ((deg t.2.2)⁻¹ * (deg x'.cut * (deg z)⁻¹))))
    {Y : C} (f : ∀ u, S u ⊗ S z ⟶ Y) :
    cellVector S S' D B B' hR hS (shiftSlit deg z t) i x' ≫
        (vec012 S S' D B B' p x'.side z a' ≫ f p) ▷ cutObj S S' R (shiftSlit deg z t) =
      ∑ j, ∑ a, ∑ x, cellPull S deg B B' hB z i p t.2.2 x' a' j a x •
        (vec012 S S' D B B' j i z a ≫ cellVector S S' D B B' hR hS t j x ▷ S z ≫ (α_ _ _ _).hom ≫
          S x.side ◁ pushCut S S' D hR hS t z ≫ (α_ _ _ _).inv ≫
            f x.side ▷ cutObj S S' R (shiftSlit deg z t)) := by
  classical
  set v := vec012 S S' D B B' x'.upRight x'.upLeft t.2.1 (x'.state 1)
  set g := f p ▷ cutObj S S' R (shiftSlit deg z t)
  have hstart : cellVector S S' D B B' hR hS (shiftSlit deg z t) i x' ≫
        (vec012 S S' D B B' p x'.side z a' ≫ f p) ▷ cutObj S S' R (shiftSlit deg z t) =
      vec012 S S' D B B' x'.upLeft i x'.downLeft (x'.state 0) ≫
        blockEnd hR D hS t z p x'.cut x'.upRight v
          (vec102 S S' D B B' x'.upRight x'.side x'.cut (x'.state 3) ≫
            vec012 S S' D B B' p x'.side z a' ▷ S' x'.cut)
          (vec021 S S' D B B' t.2.2 x'.cut x'.downLeft (x'.state 2)) ≫ g := by
    rw [blockEnd_vec102]
    simp only [cellVector, v, g, node, monoidalComp, comp_whiskerRight, Category.assoc,
      MonoidalCategory.tensorHom_def]
    monoidal
  have hrp : vec102 S S' D B B' x'.upRight x'.side x'.cut (x'.state 3) ≫
        vec012 S S' D B B' p x'.side z a' ▷ S' x'.cut =
      (∑ cut ∈ Finset.univ.filter (fun y => deg y = deg x'.cut * (deg z)⁻¹),
        tr (S cut) (𝟙 (S cut)) • ∑ aR, ∑ s,
          (categoryLabelModel tr S B B' hB).gn z x'.cut cut x'.upRight p x'.side s (x'.state 3)
              a' aR •
            (vec102 S S' D B B' x'.upRight p cut s ≫
              S p ◁ vec201 S S' D B B' cut x'.cut z aR)) ≫ (α_ _ _ _).inv := by
    rw [← rightPull hL D hcyc hsep hB hinv z x'.cut x'.upRight p x'.side a' (x'.state 3) hc]
    simp
  have hlp : ∀ (cut : J) (aR : I₀), deg cut = deg x'.cut * (deg z)⁻¹ →
      vec021 S S' D B B' t.2.2 x'.cut x'.downLeft (x'.state 2) ≫
          S' t.2.2 ◁ vec012 S S' D B B' cut x'.cut z aR =
        (∑ down ∈ Finset.univ.filter (fun y => deg y = (deg t.2.2)⁻¹ * deg cut),
          tr (S down) (𝟙 (S down)) • ∑ s, ∑ aL,
            (categoryLabelModel tr S B B' hB).gn z x'.downLeft down t.2.2 cut x'.cut s (x'.state 2)
                aR aL •
              (vec012 S S' D B B' down x'.downLeft z aL ≫
                vec021 S S' D B B' t.2.2 cut down s ▷ S z)) ≫ (α_ _ _ _).hom :=
                    fun cut aR hcut => by
    rw [← lowerPull hL D hcyc hsep hB hinv z x'.downLeft t.2.2 cut x'.cut aR (x'.state 2)
      (by rwa [hcut])]
    simp
  have hleft : ∀ {W : C} (down cut : J) (P : S x'.upLeft ⟶ (S p ⊗ S' cut) ⊗ S t.2.1)
      (h : W ⟶ S down ⊗ S z) (q : S down ⊗ S z ⟶ S' t.2.2 ⊗ (S cut ⊗ S z)),
      blockPush hR D hS t z p cut P (h ≫ q) =
        S x'.upLeft ◁ h ≫ blockPush hR D hS t z p cut P q := fun _ _ P h q => by
    simp only [blockPush, monoidalComp, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp]
  rw [hstart, hrp]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, blockEnd_sum, blockEnd_smul,
    Preadditive.comp_sum, Linear.comp_smul, Finset.smul_sum, smul_smul]
  refine (Finset.sum_congr rfl fun c hc' => Finset.sum_congr rfl fun aR _ =>
    Finset.sum_congr rfl fun s₃ _ => congrArg (fun m => _ • (_ ≫ m ≫ g))
      (((blockPush_vec012 hR D hS hcyc hsep t z p c x'.cut x'.upRight v
          (vec102 S S' D B B' x'.upRight p c s₃)
          (vec021 S S' D B B' t.2.2 x'.cut x'.downLeft (x'.state 2)) aR
          (by rw [(Finset.mem_filter.1 hc').2, inv_mul_cancel_right])).symm).trans
        (congrArg (fun q => blockPush hR D hS t z p c _ q)
          (hlp c aR (Finset.mem_filter.1 hc').2)))).trans ?_
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, blockPush_sum, blockPush_smul,
    hleft, Preadditive.comp_sum, Linear.comp_smul, Finset.smul_sum, smul_smul]
  refine (Finset.sum_congr rfl fun c hc' => Finset.sum_congr rfl fun aR _ =>
    Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun d hd' =>
    Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun aL _ => congrArg (_ • ·)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (show
        vec012 S S' D B B' x'.upLeft i x'.downLeft (x'.state 0) ≫
            S x'.upLeft ◁ vec012 S S' D B B' d x'.downLeft z aL =
          (∑ j ∈ Finset.univ.filter (fun y => deg y = deg x'.upLeft * deg d),
            tr (S j) (𝟙 (S j)) • ∑ s, ∑ a,
              (categoryLabelModel tr S B B' hB).gp z x'.downLeft d x'.upLeft j i s (x'.state 0)
                a aL •
                (vec012 S S' D B B' j i z a ≫ vec012 S S' D B B' x'.upLeft j d s ▷ S z)) ≫
            (α_ _ _ _).hom by
          rw [← leftPull hL D hcyc hsep hB z i x'.downLeft x'.upLeft d aL (x'.state 0)
            (by rwa [(Finset.mem_filter.1 hd').2, (Finset.mem_filter.1 hc').2])]
          simp))))).trans ?_
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Finset.smul_sum, smul_smul]
  rw [sum_reorder_pull]
  have hR' : ∀ (j : J) (a : I₀) (x : Cell J I₀),
      cellPull S deg B B' hB z i p t.2.2 x' a' j a x •
        (vec012 S S' D B B' j i z a ≫ cellVector S S' D B B' hR hS t j x ▷ S z ≫ (α_ _ _ _).hom ≫
          S x.side ◁ pushCut S S' D hR hS t z ≫ (α_ _ _ _).inv ≫
            f x.side ▷ cutObj S S' R (shiftSlit deg z t)) =
      if x.upLeft = x'.upLeft ∧ x.upRight = x'.upRight ∧ x.state 1 = x'.state 1 ∧
          x.downLeft ∈ (Finset.univ : Finset J) ∧ x.cut ∈ (Finset.univ : Finset J) ∧
          x.side ∈ ({p} : Finset J) then
        cellPull S deg B B' hB z i p t.2.2 x' a' j a x •
          (vec012 S S' D B B' j i z a ≫ cellVector S S' D B B' hR hS t j x ▷ S z ≫ (α_ _ _ _).hom ≫
            S x.side ◁ pushCut S S' D hR hS t z ≫ (α_ _ _ _).inv ≫
              f x.side ▷ cutObj S S' R (shiftSlit deg z t))
      else 0 := fun j a x => by
    simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
    split_ifs with h
    · rfl
    · rw [cellPull, if_neg fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩, zero_smul]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    ((Finset.sum_congr rfl fun x _ => hR' j a x).trans
      (sum_changed _ _ _ _ _ _ _)).symm)
  simp only [Finset.sum_singleton]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun s₀ _ => Finset.sum_congr rfl fun s₂ _ =>
    Finset.sum_congr rfl fun s₃ _ => ?_
  simp only [cellPull, Matrix.cons_val, true_and]
  split_ifs with h
  · simp only [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun aL _ => Finset.sum_congr rfl fun aR _ =>
      congrArg₂ (· • ·) (by ring) ?_
    simp only [cellVector, blockPush, v, g, node, monoidalComp, Category.assoc,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.tensorHom_def,
      Matrix.cons_val]
    monoidal
  · simp

end Relations

end FieldTheoryResults.CouponWeights

end
