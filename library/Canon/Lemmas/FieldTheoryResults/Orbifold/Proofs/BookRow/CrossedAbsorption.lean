/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossVertex
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossedTurns
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualMates

/-!
# The contractions of crossed flips are absorbed

Two pairs of turned flips are contractions.  Coupons that absorb contractions at their own legs
absorb those, as a coaction bent round is the coaction of the dual action.

## Main results

* `FieldTheoryResults.Orbifold.crossedCup_sideVertexBar_cancelVertex`, `bent_sideVertex_sideVertexBar`: the
  two pairs.
* `FieldTheoryResults.Orbifold.absorb_right`, `absorb_left`, `absorb_middle`: the three absorptions.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Coactions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N : C} [FrobeniusObj A]

/-- After a contraction the coactions of its two factors agree. -/
theorem contraction_coLeft {r : M ⊗ A ⟶ M} {l : A ⊗ N ⟶ N}
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r)
    (mul_l : μ[A] ▷ N ≫ l = (α_ A A N).hom ≫ A ◁ l ≫ l) :
    contraction r l ≫ M ◁ coLeft l = contraction r l ≫ coRight r ▷ N ≫ (α_ M A N).hom := by
  conv_lhs => rw [← coRight_contraction r l, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, act_coLeft mul_l, ← coLeft_contraction μ[A] l]
  conv_rhs => rw [← coLeft_contraction r l, Category.assoc, Category.assoc,
    ← comp_whiskerRight_assoc, act_coRight mul_r, ← coRight_contraction r μ[A]]
  calc
    _ = 𝟙 _ ⊗≫ (coRight r ▷ N ≫ (M ⊗ A) ◁ coLeft l) ⊗≫ M ◁ μ[A] ▷ N ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable [RightRigidCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {T : C}

omit [FrobeniusObj A] [BraidedCategory C] in
/-- A left action on the line beside a transposed one is the dual action after it. -/
theorem transpose_actLeft {Q : C} (l : A ⊗ T ⟶ T) (f : Q ⊗ T ⟶ T ⊗ T) :
    transpose T (Tᘁ : C) ((α_ Q A T).hom ≫ Q ◁ l ≫ f) =
      (α_ (Tᘁ : C) Q A).inv ≫ transpose T (Tᘁ : C) f ▷ A ≫ (α_ T (Tᘁ : C) A).hom ≫
        T ◁ dualActLeft l := by
  let S : C := (Tᘁ : C)
  symm
  refine transpose_hom_ext (X := T) ?_
  rw [transpose_evaluation]
  calc
    _ = 𝟙 ((S ⊗ (Q ⊗ A)) ⊗ T) ⊗≫ transpose T S f ▷ A ▷ T ⊗≫
        T ◁ (dualActLeft l ▷ T ≫ ε_ T S) ⊗≫ 𝟙 _ := by simp only [S]; monoidal
    _ = 𝟙 ((S ⊗ (Q ⊗ A)) ⊗ T) ⊗≫ (transpose T S f ▷ (A ⊗ T) ≫ (T ⊗ S) ◁ l) ⊗≫
        T ◁ ε_ T S ⊗≫ 𝟙 _ := by
      rw [dualActLeft_evaluation]; simp only [S]; monoidal
    _ = 𝟙 ((S ⊗ (Q ⊗ A)) ⊗ T) ⊗≫ S ◁ Q ◁ l ⊗≫
        (transpose T S f ▷ T ≫ (α_ T S T).hom ≫ T ◁ ε_ T S) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [transpose_evaluation]; simp only [S]; monoidal

/-- A transpose of a coupon before a contraction takes the coaction of the dual action. -/
theorem transpose_contraction (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (r : T ⊗ A ⟶ T) (l : A ⊗ T ⟶ T)
    (g : T ⊗ T ⟶ T ⊗ T) :
    transpose T (Tᘁ : C) (g ≫ contraction r l) =
      coLeft (dualActRight θ r) ▷ T ≫ (α_ A (Tᘁ : C) T).hom ≫
        A ◁ transpose T (Tᘁ : C) g ≫ (α_ A T (Tᘁ : C)).inv ≫ l ▷ (Tᘁ : C) := by
  let S : C := (Tᘁ : C)
  rw [← bendOutput_coRight hθ hs r]
  refine transpose_hom_ext (X := T) ?_
  rw [transpose_evaluation]
  symm
  calc
    _ = 𝟙 ((S ⊗ T) ⊗ T) ⊗≫ bendOutput (coRight r) ▷ T ▷ T ⊗≫ A ◁ transpose T S g ▷ T ⊗≫
        (l ▷ (S ⊗ T) ≫ T ◁ ε_ T S) ⊗≫ 𝟙 _ := by simp only [S]; monoidal
    _ = 𝟙 ((S ⊗ T) ⊗ T) ⊗≫ bendOutput (coRight r) ▷ T ▷ T ⊗≫
        A ◁ (transpose T S g ▷ T ≫ (α_ T S T).hom ≫ T ◁ ε_ T S) ⊗≫ l ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 ((S ⊗ T) ⊗ T) ⊗≫ (bendOutput (coRight r) ▷ (T ⊗ T) ≫ (A ⊗ S) ◁ g) ⊗≫
        A ◁ ε_ T S ▷ T ⊗≫ l ⊗≫ 𝟙 _ := by
      rw [transpose_evaluation]; monoidal
    _ = 𝟙 ((S ⊗ T) ⊗ T) ⊗≫ S ◁ g ⊗≫
        (bendOutput (coRight r) ▷ T ≫ (α_ A S T).hom ≫ A ◁ ε_ T S) ▷ T ⊗≫ l ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 ((S ⊗ T) ⊗ T) ⊗≫ S ◁ g ⊗≫ S ◁ coRight r ▷ T ⊗≫
        (ε_ T S ▷ (A ⊗ T) ≫ 𝟙_ C ◁ l) ⊗≫ 𝟙 _ := by
      rw [bendOutput_evaluation]; simp only [S]; monoidal
    _ = _ := by
      rw [← whisker_exchange, ← coRight_contraction r l]; simp only [S]; monoidal

omit [FrobeniusObj A] in
/-- A turn to the left of a coupon before a coaction of its second output. -/
theorem bentLeftBottom_coaction (hθ : TensorCat.IsRibbon θ) (h : T ⟶ A ⊗ T) (r : T ⊗ A ⟶ T)
    (g : T ⊗ T ⟶ T ⊗ T) :
    bentLeftBottom θ (g ≫ T ◁ h ≫ (α_ T A T).inv ≫ r ▷ T) =
      T ◁ bendInput θ h ≫ (α_ T (Tᘁ : C) A).inv ≫ bentLeftBottom θ g ▷ A ≫
        (α_ (Tᘁ : C) T A).hom ≫ (Tᘁ : C) ◁ r := by
  let S : C := (Tᘁ : C)
  let cv := TensorCat.coevaluationTwisted θ T
  let ev := evaluationTwisted θ T
  calc
    _ = 𝟙 _ ⊗≫ cv ▷ (T ⊗ S) ⊗≫ S ◁ g ▷ S ⊗≫ (S ⊗ T) ◁ h ▷ S ⊗≫
        S ◁ (r ▷ (T ⊗ S) ≫ T ◁ ev) ⊗≫ 𝟙 _ := by
      simp only [bentLeftBottom, cv, ev, S]; monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ (T ⊗ S) ⊗≫ S ◁ g ▷ S ⊗≫
        (S ⊗ T) ◁ (h ▷ S ≫ (α_ A T S).hom ≫ A ◁ ev ≫ (ρ_ A).hom ≫ (λ_ A).inv) ⊗≫ S ◁ r ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ (T ⊗ S) ⊗≫ S ◁ (g ▷ S ≫ (T ⊗ T) ◁ bendInput θ h) ⊗≫
        S ◁ T ◁ ev ▷ A ⊗≫ S ◁ r ⊗≫ 𝟙 _ := by
      rw [← bendInput_evaluationTwisted hθ]; simp only [S, ev]; monoidal
    _ = 𝟙 _ ⊗≫ (cv ▷ (T ⊗ S) ≫ (S ⊗ T) ◁ (T ◁ bendInput θ h)) ⊗≫ S ◁ g ▷ (S ⊗ A) ⊗≫
        S ◁ T ◁ ev ▷ A ⊗≫ S ◁ r ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [bentLeftBottom, cv, ev, S]; monoidal

omit [BraidedCategory C] in
/-- Half turns compose in the other order. -/
theorem transpose_transpose_comp (f g : T ⊗ T ⟶ T ⊗ T) :
    transpose T (Tᘁ : C) (transpose T (Tᘁ : C) (f ≫ g)) =
      transpose T (Tᘁ : C) (transpose T (Tᘁ : C) g) ≫
        transpose T (Tᘁ : C) (transpose T (Tᘁ : C) f) := by
  simp only [← rightMate_transpose]
  exact CenterInduction.rightMate_comp _ _

omit [FrobeniusObj A] in
/-- Half a turn of an inverse braiding. -/
theorem transpose_transpose_braiding_inv :
    transpose T (Tᘁ : C) (transpose T (Tᘁ : C) (β_ T T).inv) = (β_ (Tᘁ : C) (Tᘁ : C)).inv := by
  rw [transpose_braiding_inv, transpose_braiding]

/-- Half a turn of a contraction contracts the dual actions. -/
theorem transpose_transpose_contraction (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (r : T ⊗ A ⟶ T) (l : A ⊗ T ⟶ T) :
    transpose T (Tᘁ : C) (transpose T (Tᘁ : C) (contraction r l)) =
      contraction (dualActLeft l) (dualActRight θ r) := by
  rw [← rightMate_transpose]
  refine rightMate_contraction r (dualActLeft_evaluation l) ?_
  rw [← bendOutput_coRight hθ hs, bendOutput_evaluation]

end Coactions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The coupon of a crossed negative flip absorbs the contraction after it. -/
theorem crossVertex_contraction :
    crossVertex D ≫ contraction (D.actAt 0) D.bimodule.actLeft = crossVertex D := by
  have e : D.alpha ≫ contraction (D.actAt 0) D.bimodule.actLeft = D.alpha := D.alpha_contraction
  simp only [crossVertex, Category.assoc]
  rw [whiskerRight_comp_contraction D (D.actAt_sheetWeight 1 0), reassoc_of% e]

/-- The coupon of a crossed positive flip absorbs the contraction after it. -/
theorem crossVertexBar_contraction :
    crossVertexBar D ≫ contraction (D.actAt 1) D.bimodule.actLeft = crossVertexBar D := by
  have e : D.alphaBar ≫ contraction (D.actAt 1) D.bimodule.actLeft = D.alphaBar :=
    D.alphaBar_contraction
  simp only [crossVertexBar, Category.assoc]
  rw [whiskerRight_comp_contraction D (D.actAt_sheetWeight 0 1), reassoc_of% e]

/-- The coupon of a turned negative flip absorbs the contraction before it. -/
theorem contraction_sideVertex :
    contraction (D.actAt 1) D.bimodule.actLeft ≫ sideVertex D = sideVertex D := by
  have e : contraction (D.actAt 1) D.bimodule.actLeft ≫ D.alpha = D.alpha := D.contraction_alpha
  rw [sideVertex_eq_alpha, ← reassoc_of% whiskerLeft_comp_contraction D (D.actLeft_sheetWeight 0),
    reassoc_of% e]

/-- **A turned positive flip and the coupon that cancels it, both crossed.** -/
theorem crossedCup_sideVertexBar_cancelVertex :
    crossedCup θ (sideVertexBar D) ≫ crossedCap θ (cancelVertex D) =
      contraction (D.actAt 1) (dualActRight θ (D.actAt 1)) := by
  let T := D.T
  let l := D.leftWeight.hom
  let li := D.leftWeight.inv
  let s₀ := (D.sheetWeight 0).hom
  let si₀ := (D.sheetWeight 0).inv
  let s₁ := (D.sheetWeight 1).hom
  let si₁ := (D.sheetWeight 1).inv
  let K := contraction (D.actAt 1) (dualActRight θ (D.actAt 1))
  have law : crossedCup θ D.alphaBar ≫ (s₀ ≫ s₀) ▷ (D.Tᘁ : C) ≫ crossedCap θ D.alpha =
      (si₁ ≫ si₁) ▷ (D.Tᘁ : C) ≫ K := D.crossed_alphaBar_alpha
  have hd : crossedCap θ D.alpha ≫ D.T ◁ (s₀ᘁ) = D.T ◁ (s₁ᘁ) ≫ crossedCap θ D.alpha := by
    have a : D.T ◁ s₀ ≫ D.alpha = D.alpha ≫ D.T ◁ s₁ := alpha_edge_bc D D.psi.hom
    rw [← crossedCap_pre_snd, a, crossedCap_post_snd]
  have hK : K ≫ D.T ◁ (s₁ᘁ) = s₁ ▷ (D.Tᘁ : C) ≫ K := by
    have h := contraction_actRightBy (D.actAt_mul 1)
      (dualActRight_mul D.isRibbon (D.actAt_mul 1)) D.isCentralEnd_psi
    rw [← rightAdjointMate_actRightBy D.isRibbon] at h
    exact h.symm.trans (whiskerRight_comp_contraction D (D.actAt_sheetWeight 1 1)).symm
  have hl : l ≫ li ≫ s₀ ≫ s₀ = s₀ ≫ s₀ := by simp [l, li]
  have hk : (si₀ ≫ s₁ ≫ s₁) ≫ s₀ = s₁ ≫ s₁ := by
    have c : s₁ ≫ s₀ = s₀ ≫ s₁ := sheetWeight_comm D 1 0
    simp only [Category.assoc]
    rw [c, reassoc_of% c]
    simp [si₀, s₀]
  have hm : ((si₀ ≫ s₁ ≫ s₁) ≫ s₀)ᘁ = (s₀ᘁ) ≫ ((si₀ ≫ s₁ ≫ s₁)ᘁ) := comp_rightAdjointMate
  have hk' : (si₁ ≫ si₁) ≫ (s₁ ≫ s₁) = 𝟙 D.T := by simp [si₁, s₁]
  calc
    _ = crossedCup θ D.alphaBar ≫ (l ▷ (D.Tᘁ : C) ≫ D.T ◁ (s₁ᘁ)) ≫
        (li ≫ s₀ ≫ s₀) ▷ (D.Tᘁ : C) ≫ crossedCap θ D.alpha ≫
          D.T ◁ ((si₀ ≫ s₁ ≫ s₁)ᘁ) := by
      rw [sideVertexBar_eq_alpha, crossedCup_pre_snd, crossedCup_post_fst, cancelVertex,
        crossedCap_pre_fst, crossedCap_pre_snd]
      simp only [Category.assoc, l, li, s₀, s₁, si₀]
    _ = crossedCup θ D.alphaBar ≫ (l ≫ li ≫ s₀ ≫ s₀) ▷ (D.Tᘁ : C) ≫
        (D.T ◁ (s₁ᘁ) ≫ crossedCap θ D.alpha) ≫ D.T ◁ ((si₀ ≫ s₁ ≫ s₁)ᘁ) := by
      simp only [comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
    _ = crossedCup θ D.alphaBar ≫ (s₀ ≫ s₀) ▷ (D.Tᘁ : C) ≫ crossedCap θ D.alpha ≫
        D.T ◁ (((si₀ ≫ s₁ ≫ s₁) ≫ s₀)ᘁ) := by
      rw [hl, ← hd, hm]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (si₁ ≫ si₁) ▷ (D.Tᘁ : C) ≫ (K ≫ D.T ◁ (s₁ᘁ)) ≫ D.T ◁ (s₁ᘁ) := by
      rw [reassoc_of% law, hk, comp_rightAdjointMate]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((si₁ ≫ si₁) ≫ (s₁ ≫ s₁)) ▷ (D.Tᘁ : C) ≫ K := by
      rw [hK, Category.assoc, hK]
      simp only [comp_whiskerRight, Category.assoc]
    _ = K := by rw [hk', id_whiskerRight, Category.id_comp]

/-- **A turned negative and a turned positive flip, bent.** -/
theorem bent_sideVertex_sideVertexBar :
    transpose D.T (D.Tᘁ : C) (sideVertex D) ≫ bentLeftBottom θ (sideVertexBar D) =
      contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft := by
  let T := D.T
  let S : C := (D.Tᘁ : C)
  let l := D.leftWeight.hom
  let li := D.leftWeight.inv
  let s₀ := (D.sheetWeight 0).hom
  let s₁ := (D.sheetWeight 1).hom
  let K := contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft
  have law : transpose T S D.alpha ≫ (s₁ ≫ s₁) ▷ S ≫ bentLeftBottom θ D.alphaBar =
      S ◁ (li ≫ li) ≫ K := D.bent_alpha_alphaBar
  have hb : T ◁ s₁ ≫ D.alphaBar = D.alphaBar ≫ T ◁ s₀ := alphaBar_edge_bc D D.psi.hom
  have ha : T ◁ s₀ ≫ D.alpha = D.alpha ≫ T ◁ s₁ := alpha_edge_bc D D.psi.hom
  have hd : transpose T S D.alpha ≫ T ◁ (s₀ᘁ) = transpose T S D.alpha ≫ s₁ ▷ S := by
    have e := bentLeftTop_pre_snd D.alpha s₀
    rw [← transpose_whiskerLeft, ← ha]
    exact e.symm
  have hL : (lᘁ) ▷ T ≫ K = K ≫ S ◁ l := by
    have h := contraction_actRightBy (dualActLeft_mul D.bimodule.mul_actLeft)
      D.bimodule.mul_actLeft D.isCentralEnd_psi
    rw [← rightAdjointMate_actLeftBy] at h
    refine Eq.trans ?_ h
    exact whiskerRight_comp_contraction D (by
      change rightAdjointMate (actLeftBy _ _) ▷ D.A ≫ _ = _ ≫ rightAdjointMate (actLeftBy _ _)
      rw [rightAdjointMate_actLeftBy]
      exact whiskerRight_actRightBy (dualActLeft_mul D.bimodule.mul_actLeft)
        D.isCentralEnd_psi.mul_left D.isCentralEnd_psi.mul_right)
  have hK : K ≫ S ◁ l = S ◁ l ≫ K :=
    (whiskerLeft_comp_contraction D D.actLeft_leftWeight).symm
  calc
    _ = (lᘁ) ▷ T ≫ (transpose T S D.alpha ≫ T ◁ (s₀ᘁ)) ≫ T ◁ (s₀ᘁ) ≫
        bentLeftBottom θ D.alphaBar ≫ S ◁ l := by
      have e₁ : transpose T S (sideVertex D) = (lᘁ) ▷ T ≫ transpose T S D.alpha ≫ T ◁ (s₀ᘁ) := by
        change bentLeftTop _ = _ ≫ bentLeftTop _ ≫ _
        rw [sideVertex_eq_alpha, bentLeftTop_pre_snd, bentLeftTop_post_fst, Category.assoc]
      have e₂ : bentLeftBottom θ (sideVertexBar D) =
          T ◁ (s₀ᘁ) ≫ bentLeftBottom θ D.alphaBar ≫ S ◁ l := by
        rw [sideVertexBar_eq_alpha, reassoc_of% hb, whisker_exchange, ← Category.assoc D.alphaBar,
          bentLeftBottom_post_snd, bentLeftBottom_post_fst]
      rw [e₁, e₂]; simp only [Category.assoc]
    _ = (lᘁ) ▷ T ≫ (transpose T S D.alpha ≫ (s₁ ≫ s₁) ▷ S ≫ bentLeftBottom θ D.alphaBar) ≫
        S ◁ l := by
      rw [hd]
      simp only [comp_whiskerRight, Category.assoc]
      rw [← whisker_exchange_assoc, reassoc_of% hd]
    _ = S ◁ (li ≫ li) ≫ ((lᘁ) ▷ T ≫ K) ≫ S ◁ l := by
      rw [law]; simp only [Category.assoc]; rw [← whisker_exchange_assoc]
    _ = S ◁ (li ≫ li ≫ l ≫ l) ≫ K := by
      rw [hL, Category.assoc, reassoc_of% hK, hK]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = K := by simp [li, l]

/-- A coupon after a half turn absorbs the contraction of the bent line after it. -/
theorem absorb_right {v g : D.T ⊗ D.T ⟶ D.T ⊗ D.T}
    (hv : contraction (D.actAt 0) D.bimodule.actLeft ≫ v = v)
    (hg : g ≫ contraction (D.actAt 0) D.bimodule.actLeft = g) :
    let S : C := (D.Tᘁ : C)
    let G := transpose D.T S (transpose D.T S v) ▷ D.T ≫ (α_ S S D.T).hom ≫
      S ◁ transpose D.T S g
    G ≫ (α_ S D.T S).inv ≫
      contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft ▷ S ≫ (α_ S D.T S).hom =
        G := by
  intro S G
  let T := D.T
  let dl := dualActLeft D.bimodule.actLeft
  let dr := dualActRight θ (D.actAt 0)
  let h := transpose T S (transpose T S v)
  let t := transpose T S g
  have hh : h ≫ contraction dl dr = h := by
    have e := transpose_transpose_comp (contraction (D.actAt 0) D.bimodule.actLeft) v
    rw [hv, transpose_transpose_contraction D.isRibbon D.symmetric] at e
    exact e.symm
  have hc : h ≫ S ◁ coLeft dr = h ≫ coRight dl ▷ S ≫ (α_ S D.A S).hom := by
    rw [← hh, Category.assoc, Category.assoc, contraction_coLeft
      (dualActLeft_mul D.bimodule.mul_actLeft) (dualActRight_mul D.isRibbon (D.actAt_mul 0))]
  have ht : t = coLeft dr ▷ T ≫ (α_ D.A S T).hom ≫ D.A ◁ t ≫ (α_ D.A T S).inv ≫
      D.bimodule.actLeft ▷ S := by
    have e := transpose_contraction D.isRibbon D.symmetric (D.actAt 0) D.bimodule.actLeft g
    rwa [hg] at e
  symm
  calc
    _ = 𝟙 _ ⊗≫ (h ≫ S ◁ coLeft dr) ▷ T ⊗≫ S ◁ D.A ◁ t ⊗≫ S ◁ D.bimodule.actLeft ▷ S ⊗≫ 𝟙 _ := by
      change h ▷ T ≫ _ ≫ S ◁ t = _
      conv_lhs => rw [ht]
      monoidal
    _ = 𝟙 _ ⊗≫ h ▷ T ⊗≫ (coRight dl ▷ (S ⊗ T) ≫ (S ⊗ D.A) ◁ t) ⊗≫
        S ◁ D.bimodule.actLeft ▷ S ⊗≫ 𝟙 _ := by
      rw [hc]; monoidal
    _ = 𝟙 _ ⊗≫ h ▷ T ⊗≫ S ◁ t ⊗≫
        (coRight dl ▷ T ≫ (α_ S D.A T).hom ≫ S ◁ D.bimodule.actLeft) ▷ S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [coRight_contraction]; simp only [G, h, t, T, dl]; monoidal

/-- A coupon turned to the left absorbs the contraction of the bent line before it. -/
theorem absorb_left {f g : D.T ⊗ D.T ⟶ D.T ⊗ D.T}
    (hf : contraction (D.actAt 0) D.bimodule.actLeft ≫ f = f)
    (hg : g ≫ contraction (D.actAt 0) D.bimodule.actLeft = g) :
    let S : C := (D.Tᘁ : C)
    let H := (α_ D.T S D.T).inv ≫ bentLeftBottom θ g ▷ D.T ≫ (α_ S D.T D.T).hom ≫ S ◁ f
    D.T ◁ contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft ≫ H = H := by
  intro S H
  let T := D.T
  let dl := dualActLeft D.bimodule.actLeft
  let l := D.bimodule.actLeft
  let r := D.actAt 0
  let b := bentLeftBottom θ g
  have hb : b = T ◁ coRight dl ≫ (α_ T S D.A).inv ≫ b ▷ D.A ≫ (α_ S T D.A).hom ≫ S ◁ r := by
    have e := bentLeftBottom_coaction D.isRibbon (coLeft l) r g
    rw [coLeft_contraction, hg, bendInput_coLeft D.isRibbon D.symmetric] at e
    exact e
  have hf' : r ▷ T ≫ f = (α_ T D.A T).hom ≫ T ◁ l ≫ f := by
    conv_lhs => rw [← hf, reassoc_of% (D.contraction_actAt_balanced 0 D.bimodule.mul_actLeft), hf]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (T ◁ coRight dl) ▷ T ⊗≫ b ▷ (D.A ⊗ T) ⊗≫ S ◁ (r ▷ T ≫ f) ⊗≫ 𝟙 _ := by
      change (α_ T S T).inv ≫ b ▷ T ≫ (α_ S T T).hom ≫ S ◁ f = _
      conv_lhs => rw [hb]
      monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ coRight dl) ▷ T ⊗≫ (b ▷ (D.A ⊗ T) ≫ (S ⊗ T) ◁ l) ⊗≫ S ◁ f ⊗≫ 𝟙 _ := by
      rw [hf']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (coRight dl ▷ T ≫ (α_ S D.A T).hom ≫ S ◁ l) ⊗≫ b ▷ T ⊗≫ S ◁ f ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [coRight_contraction]; simp only [H, b, T, dl, l]; monoidal

/-- A turned flip beside a half turn absorbs the contraction of its second line before them. -/
theorem absorb_middle {f g : D.T ⊗ D.T ⟶ D.T ⊗ D.T}
    (hf : contraction (D.actAt 1) D.bimodule.actLeft ≫ f = f)
    (hg : g ≫ contraction (D.actAt 1) D.bimodule.actLeft = g) :
    let S : C := (D.Tᘁ : C)
    let F := transpose D.T S f ▷ S ≫ (α_ D.T S S).hom ≫
      D.T ◁ transpose D.T S (transpose D.T S g)
    (α_ S D.T S).hom ≫ S ◁ contraction (D.actAt 1) (dualActRight θ (D.actAt 1)) ≫
      (α_ S D.T S).inv ≫ F = F := by
  intro S F
  let T := D.T
  let dl := dualActLeft D.bimodule.actLeft
  let dr := dualActRight θ (D.actAt 1)
  let r := D.actAt 1
  let t := transpose T S f
  let h := transpose T S (transpose T S g)
  have ht : S ◁ r ≫ t = (α_ S T D.A).inv ≫ t ▷ D.A ≫ (α_ T S D.A).hom ≫ T ◁ dl := by
    rw [← transpose_whiskerRight, ← transpose_actLeft]
    congr 1
    conv_lhs => rw [← hf, reassoc_of% (D.contraction_actAt_balanced 1 D.bimodule.mul_actLeft), hf]
  have hh : contraction dl dr ≫ h = h := by
    have e := transpose_transpose_comp g (contraction (D.actAt 1) D.bimodule.actLeft)
    rw [hg, transpose_transpose_contraction D.isRibbon D.symmetric] at e
    exact e.symm
  calc
    _ = 𝟙 _ ⊗≫ (S ⊗ T) ◁ coLeft dr ⊗≫ (S ◁ r ≫ t) ▷ S ⊗≫ T ◁ h ⊗≫ 𝟙 _ := by
      rw [← coLeft_contraction]; simp only [F, t, h, T, r, dr]; monoidal
    _ = 𝟙 _ ⊗≫ ((S ⊗ T) ◁ coLeft dr ≫ t ▷ (D.A ⊗ S)) ⊗≫ T ◁ dl ▷ S ⊗≫ T ◁ h ⊗≫ 𝟙 _ := by
      rw [ht]; monoidal
    _ = 𝟙 _ ⊗≫ t ▷ S ⊗≫ T ◁ ((S ◁ coLeft dr ≫ (α_ S D.A S).inv ≫ dl ▷ S) ≫ h) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [coLeft_contraction, hh]; simp only [F, t, h, T]; monoidal

end FieldTheoryResults.Orbifold

end
