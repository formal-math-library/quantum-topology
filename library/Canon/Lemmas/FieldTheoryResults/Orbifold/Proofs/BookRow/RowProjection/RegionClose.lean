/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionBlock
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BendCoaction

/-!
# A loop widened on the closing side

A loop is also widened past a strand on the right with the gluing after it: the contraction at the
cap of the loop moves to the coaction of the target.  So a looped coupon of a region, followed by
a map of its block that carries the crossings to those of an object of `C_A`, is the loop round
the whole block followed by that map.

## Main results

* `FieldTheoryResults.Orbifold.loop_crossPair_right_above`, `loop_widen_right_above`: the widening.
* `FieldTheoryResults.Orbifold.regionEmbed_loop_comp`: a looped coupon of a region before such a map.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

section Coaction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N : C} [FrobeniusObj A]
  {r : M ⊗ A ⟶ M} {l : A ⊗ N ⟶ N}

/-- After the contraction the coactions of the two factors agree. -/
theorem contraction_coactions (hr : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r)
    (hl : μ[A] ▷ N ≫ l = (α_ A A N).hom ≫ A ◁ l ≫ l) :
    contraction r l ≫ M ◁ coLeft l ≫ (α_ M A N).inv = contraction r l ≫ coRight r ▷ N := by
  conv_lhs => rw [← coRight_contraction r l]
  conv_rhs => rw [← coLeft_contraction r l]
  simp only [Category.assoc, ← comp_whiskerRight, act_coRight hr]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, act_coLeft hl,
    ← coRight_contraction r μ[A], ← coLeft_contraction μ[A] l]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (M ◁ coLeft l ≫ coRight r ▷ (A ⊗ N)) ⊗≫ M ◁ μ[A] ▷ N ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Coaction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {M M' R : C} {Q : BimoduleStructure D.A D.A R} {rM : M' ⊗ D.A ⟶ M'}
  {t : R ⊗ D.T ⟶ D.T ⊗ R} {t' : D.T ⊗ R ⟶ R ⊗ D.T}

/-- **The contraction at a cap** moves to the target of a map that absorbs the contraction with
the line. -/
theorem cap_contraction (hr : M' ◁ μ[D.A] ≫ rM = (α_ M' D.A D.A).inv ≫ rM ▷ D.A ≫ rM)
    {F : M ⊗ D.T ⟶ M' ⊗ D.T} (hF : F ≫ contraction rM D.bimodule.actLeft = F)
    (l : D.A ⊗ R ⟶ R) :
    F ▷ ((D.Tᘁ : C) ⊗ R) ⊗≫ M' ◁ D.T ◁ contraction (dualActLeft D.bimodule.actLeft) l ⊗≫
        M' ◁ evaluationTwisted θ D.T ▷ R ⊗≫ (𝟙 _ : _ ⟶ M' ⊗ R) =
      F ▷ ((D.Tᘁ : C) ⊗ R) ⊗≫ M' ◁ evaluationTwisted θ D.T ▷ R ⊗≫ contraction rM l := by
  have hc : F ≫ M' ◁ coLeft D.bimodule.actLeft ≫ (α_ M' D.A D.T).inv = F ≫ coRight rM ▷ D.T := by
    rw [← hF, Category.assoc, Category.assoc, contraction_coactions hr D.bimodule.mul_actLeft]
  have he := bendInput_evaluationTwisted D.isRibbon (coLeft D.bimodule.actLeft)
  rw [bendInput_coLeft D.isRibbon D.symmetric] at he
  calc
    _ = F ▷ ((D.Tᘁ : C) ⊗ R) ⊗≫
        M' ◁ D.T ◁ coRight (dualActLeft D.bimodule.actLeft) ▷ R ⊗≫
          M' ◁ ((D.T ⊗ (D.Tᘁ : C)) ◁ l ≫ evaluationTwisted θ D.T ▷ R) ⊗≫ 𝟙 _ := by
      rw [← coRight_contraction]; monoidal
    _ = F ▷ ((D.Tᘁ : C) ⊗ R) ⊗≫
        M' ◁ (D.T ◁ coRight (dualActLeft D.bimodule.actLeft) ≫ (α_ D.T (D.Tᘁ : C) D.A).inv ≫
          evaluationTwisted θ D.T ▷ D.A) ▷ R ⊗≫ M' ◁ l := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (F ≫ M' ◁ coLeft D.bimodule.actLeft ≫ (α_ M' D.A D.T).inv) ▷ (D.Tᘁ : C) ▷ R ⊗≫
        (M' ⊗ D.A) ◁ evaluationTwisted θ D.T ▷ R ⊗≫ M' ◁ l := by
      rw [he]; monoidal
    _ = 𝟙 _ ⊗≫ F ▷ (D.Tᘁ : C) ▷ R ⊗≫
        (coRight rM ▷ (D.T ⊗ (D.Tᘁ : C)) ≫ (M' ⊗ D.A) ◁ evaluationTwisted θ D.T) ▷ R ⊗≫
          M' ◁ l := by
      rw [hc]; monoidal
    _ = _ := by
      rw [← whisker_exchange, ← coRight_contraction]; monoidal

/-- **A loop widened by a strand on the right, the gluing after it.** -/
theorem loop_crossPair_right_above
    (hr : M' ◁ μ[D.A] ≫ rM = (α_ M' D.A D.A).inv ≫ rM ▷ D.A ≫ rM)
    {F : M ⊗ D.T ⟶ M' ⊗ D.T} (hF : F ≫ contraction rM D.bimodule.actLeft = F)
    {g : R ⟶ R} (hg : D.A ◁ g ≫ Q.actLeft = Q.actLeft ≫ g)
    (hb : D.bendCrossing t ≫ g ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar t' =
      contraction (dualActLeft D.bimodule.actLeft) Q.actLeft ≫ (D.Tᘁ : C) ◁ g) :
    loop θ ((α_ M R D.T).hom ≫ M ◁ t ≫ (α_ M D.T R).inv ≫ F ▷ R ≫ (α_ M' D.T R).hom ≫
        M' ◁ (D.T ◁ g ≫ t') ≫ (α_ M' R D.T).inv) =
      M ◁ g ≫ loop θ F ▷ R ≫ contraction rM Q.actLeft := by
  have hc : contraction (dualActLeft D.bimodule.actLeft) Q.actLeft ≫ (D.Tᘁ : C) ◁ g =
      (D.Tᘁ : C) ◁ g ≫ contraction (dualActLeft D.bimodule.actLeft) Q.actLeft := by
    simpa using (contraction_natural (f := 𝟙 (D.Tᘁ : C)) (r := dualActLeft D.bimodule.actLeft)
      (r' := dualActLeft D.bimodule.actLeft) (by simp) hg).symm
  rw [loop_bend_right, hb, hc]
  calc
    _ = 𝟙 _ ⊗≫ M ◁ η_ D.T (D.Tᘁ : C) ▷ R ⊗≫
        (F ▷ ((D.Tᘁ : C) ⊗ R) ≫ (M' ⊗ D.T) ◁ ((D.Tᘁ : C) ◁ g)) ⊗≫
          M' ◁ D.T ◁ contraction (dualActLeft D.bimodule.actLeft) Q.actLeft ⊗≫
            M' ◁ evaluationTwisted θ D.T ▷ R ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η_ D.T (D.Tᘁ : C) ▷ R ≫ (D.T ⊗ (D.Tᘁ : C)) ◁ g) ⊗≫
        F ▷ ((D.Tᘁ : C) ⊗ R) ⊗≫
          M' ◁ D.T ◁ contraction (dualActLeft D.bimodule.actLeft) Q.actLeft ⊗≫
            M' ◁ evaluationTwisted θ D.T ▷ R ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = M ◁ g ⊗≫ M ◁ η_ D.T (D.Tᘁ : C) ▷ R ⊗≫
        (F ▷ ((D.Tᘁ : C) ⊗ R) ⊗≫
          M' ◁ D.T ◁ contraction (dualActLeft D.bimodule.actLeft) Q.actLeft ⊗≫
            M' ◁ evaluationTwisted θ D.T ▷ R ⊗≫ (𝟙 _ : _ ⟶ M' ⊗ R)) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [cap_contraction hr hF]; simp only [loop]; monoidal

/-- **A loop with the weight of a bubble widened past a strand on the right, the gluing after
it.** -/
theorem loop_widen_right_above {i : Fin 2} (h : D.IsCrossing Q i t)
    (hb : D.bendCrossing t ≫ reversedWeight D Q ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar t' =
      contraction (dualActLeft D.bimodule.actLeft) Q.actLeft ≫
        (D.Tᘁ : C) ◁ reversedWeight D Q)
    (hr : M' ◁ μ[D.A] ≫ rM = (α_ M' D.A D.A).inv ≫ rM ▷ D.A ≫ rM)
    {κ' : D.T ⊗ M' ⟶ M' ⊗ D.T} (hκ : κ' ≫ contraction rM D.bimodule.actLeft = κ')
    (κ : M ⊗ D.T ⟶ D.T ⊗ M) (E : M ⟶ M') :
    loop θ ((M ⊗ R) ◁ D.bubbleWeight ≫ crossPair κ t ≫ D.T ◁ (E ▷ R) ≫ crossPairBar κ' t') =
      loop θ (M ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') ▷ R ≫ contraction rM Q.actLeft := by
  have ha : IsCentralEnd (D.psi.inv ≫ D.psi.inv) :=
    D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have hg : D.A ◁ reversedWeight D Q ≫ Q.actLeft = Q.actLeft ≫ reversedWeight D Q := by
    simp only [reversedWeight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actRightBy_actLeft Q.actLeft_actRight,
      reassoc_of% whiskerLeft_actLeftBy Q.mul_actLeft ha.mul_left ha.mul_right]
  have main := loop_crossPair_right_above (θ := θ) (t := t) (t' := t') hr
    (F := M ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') (by simp [hκ]) hg hb
  rw [reversedWeight_crossPair h, loop_whiskerRight_comp] at main
  calc
    _ = M ◁ reversedWeightInv D Q ≫ M ◁ reversedWeight D Q ≫
        loop θ ((M ⊗ R) ◁ D.bubbleWeight ≫ crossPair κ t ≫ D.T ◁ (E ▷ R) ≫
          crossPairBar κ' t') := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, reversedWeightInv_comp]; simp
    _ = _ := by
      rw [main, ← MonoidalCategory.whiskerLeft_comp_assoc, reversedWeightInv_comp]; simp

namespace IsPartCrossing

variable {X X' Y : C} {P : BimoduleStructure D.A D.A X'} {Q : BimoduleStructure D.A D.A Y}
  {i : Fin 2} {e : X' ⟶ X'} {t : X' ⊗ D.T ⟶ D.T ⊗ X'} {κ' : D.T ⊗ X' ⟶ X' ⊗ D.T}
  {κ : X ⊗ D.T ⟶ D.T ⊗ X} {s : Y ⊗ D.T ⟶ D.T ⊗ Y} {s' : D.T ⊗ Y ⟶ Y ⊗ D.T}

/-- A loop that returns to a part absorbs its idempotent. -/
theorem loop_comp (h : IsPartCrossing D P i e t κ') (κ : X ⊗ D.T ⟶ D.T ⊗ X) (E : X ⟶ X') :
    loop θ (X ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') =
      loop θ (X ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') ≫ e := by
  rw [← loop_comp_whiskerRight]
  simp only [Category.assoc, h.belowBar]

/-- **A loop returning to a part is widened past a strand on the right.** -/
theorem loop_pair_right_above (h : IsPartCrossing D P i e t κ') (hs : D.IsCrossing Q i s)
    (hb : D.bendCrossing s ≫ reversedWeight D Q ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar s' =
      contraction (dualActLeft D.bimodule.actLeft) Q.actLeft ≫
        (D.Tᘁ : C) ◁ reversedWeight D Q)
    {E L : X ⟶ X'} (hE : loop θ (X ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') = L ≫ e) :
    loop θ ((X ⊗ Y) ◁ D.bubbleWeight ≫ crossPair κ s ≫ D.T ◁ (E ▷ Y) ≫ crossPairBar κ' s') =
      L ▷ Y ≫ glue P Q e (𝟙 Y) := by
  rw [loop_widen_right_above hs hb P.actRight_mul h.crossingBar.comp_below, hE,
    comp_whiskerRight, glue]
  simp

/-- A loop returning to a part is widened past an object that the line passes. -/
theorem loop_pass_line_above (S : C) {E L : X ⟶ X'}
    (hE : loop θ (X ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') = L ≫ e) :
    loop θ ((X ⊗ S) ◁ D.bubbleWeight ≫
        crossPair κ (crossLeftwards (decide (i = 0)) D.T S).hom ≫ D.T ◁ (E ▷ S) ≫
          crossPairBar κ' (crossLeftwards (decide (i = 0)) D.T S).inv) = L ▷ S ≫ e ▷ S := by
  rw [loop_widen_line, hE, comp_whiskerRight]

/-- **A loop returning to a part is widened past a part on the left.** -/
theorem loop_pair_left_above {Z : C} {O : BimoduleStructure D.A D.A Z} {f : Z ⟶ Z}
    {o : Z ⊗ D.T ⟶ D.T ⊗ Z} {o' : D.T ⊗ Z ⟶ Z ⊗ D.T} (h' : IsPartCrossing D O i f o o')
    (h : IsPartCrossing D P i e t κ') {E L : X ⟶ X'}
    (hE : loop θ (X ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') = L ≫ e) :
    loop θ ((Z ⊗ X) ◁ D.bubbleWeight ≫ crossPair o κ ≫ D.T ◁ (Z ◁ E) ≫ crossPairBar o' κ') =
      Z ◁ L ≫ glue O P f e := by
  rw [loop_crossPair_left h' D.bubbleWeight κ h.crossingBar.left, hE,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc, glue]

end IsPartCrossing

variable {S₀ S₁ N : C}

/-- **A looped coupon of a region before a map that carries the crossings of its block** to those
of an object of `C_A` is the loop round the block, closed by the crossing back of that object. -/
theorem regionEmbed_loop_comp (i : Fin 2) {X' Y : D.CrossingObject}
    {π : blockStrands D S₀ S₁ Y.X ⟶ X'.X}
    (hπ : π ▷ D.T ≫ X'.sigma i = blockCross D S₀ S₁ Y.sigma i ≫ D.T ◁ π)
    (c : Fin 2 → (N ⊗ D.T ⟶ D.T ⊗ N)) (E : regionStrands D N ⟶ regionStrands D Y.X) :
    regionEmbed D S₀ S₁ (loop θ (regionStrands D N ◁ D.bubbleWeight ≫ regionCross D c i ≫
        D.T ◁ E ≫ regionCrossBar D Y.sigmaBar i)) ≫ π =
      loop θ (blockStrands D S₀ S₁ N ◁ D.bubbleWeight ≫ blockCross D S₀ S₁ c i ≫
        D.T ◁ (regionEmbed D S₀ S₁ E ≫ π) ≫ X'.sigmaBar i) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have line := IsPartCrossing.of_inverse (isCrossing_line D 1) (isCrossingBar_line D 1)
      (line_comp_bar D 1) (line_bar_comp D 1)
    have dual := IsPartCrossing.of_inverse (isCrossing_dualLine D 1) (isCrossingBar_dualLine D 1)
      (dualLine_comp_bar D 1) (dualLine_bar_comp D 1)
    have left := ((line.pass D.T).pass S₀).pair dual
    have region := dual.pair ((isPartCrossing_sigma Y 0).pair line)
    have right₂ := (region.pass D.T).pass S₁
    have right₃ := right₂.pair dual
    have right := right₃.pair dual
    let L := loop θ (regionStrands D N ◁ D.bubbleWeight ≫ regionCross D c 0 ≫
      D.T ◁ E ≫ regionCrossBar D Y.sigmaBar 0)
    have h₀ := region.loop_comp (regionCross D c 0) E
    have h₁ := IsPartCrossing.loop_pass_line_above (i := 0) D.T h₀
    have h₂ := IsPartCrossing.loop_pass_line_above (i := 0) S₁ h₁
    have h₃ := right₂.loop_pair_right_above (isCrossing_dualLine D 1) (dualLine_bend_fst D) h₂
    have h₄ := right₃.loop_pair_right_above (isCrossing_dualLine D 1) (dualLine_bend_fst D) h₃
    have aπ := (left.pair right).absorb_source (isPartCrossing_sigma X' 0) hπ
    have bar := (left.pair right).map_crossBar (isPartCrossing_sigma X' 0) aπ
      (Category.comp_id _) hπ
    have h₅ := left.loop_pair_left_above right h₄
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← bar]
    refine Eq.symm ?_
    refine Eq.trans ?_ (congrArg (regionEmbed D S₀ S₁ L ≫ ·) aπ)
    rw [← Category.assoc (regionEmbed D S₀ S₁ L)]
    refine Eq.trans ?_ (congrArg (· ≫ π) h₅)
    rw [← loop_comp_whiskerRight]
    simp only [Category.assoc]
    rfl
  · have line := IsPartCrossing.of_inverse (isCrossing_line D 0) (isCrossingBar_line D 0)
      (line_comp_bar D 0) (line_bar_comp D 0)
    have dual := IsPartCrossing.of_inverse (isCrossing_dualLine D 0) (isCrossingBar_dualLine D 0)
      (dualLine_comp_bar D 0) (dualLine_bar_comp D 0)
    have left := ((line.pair line).pass S₀).pass (D.Tᘁ : C)
    have region := dual.pair ((isPartCrossing_sigma Y 1).pair line)
    have right₁ := region.pair line
    have right₃ := (right₁.pass S₁).pass (D.Tᘁ : C)
    have right := right₃.pair dual
    let L := loop θ (regionStrands D N ◁ D.bubbleWeight ≫ regionCross D c 1 ≫
      D.T ◁ E ≫ regionCrossBar D Y.sigmaBar 1)
    have h₀ := region.loop_comp (regionCross D c 1) E
    have h₁ := region.loop_pair_right_above (isCrossing_line D 0) (line_bend D 0) h₀
    have h₂ := IsPartCrossing.loop_pass_line_above (i := 1) S₁ h₁
    have h₃ := IsPartCrossing.loop_pass_line_above (i := 1) (D.Tᘁ : C) h₂
    have h₄ := right₃.loop_pair_right_above (isCrossing_dualLine D 0) (dualLine_bend_snd D) h₃
    have aπ := (left.pair right).absorb_source (isPartCrossing_sigma X' 1) hπ
    have bar := (left.pair right).map_crossBar (isPartCrossing_sigma X' 1) aπ
      (Category.comp_id _) hπ
    have h₅ := left.loop_pair_left_above right h₄
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← bar]
    refine Eq.symm ?_
    refine Eq.trans ?_ (congrArg (regionEmbed D S₀ S₁ L ≫ ·) aπ)
    rw [← Category.assoc (regionEmbed D S₀ S₁ L)]
    refine Eq.trans ?_ (congrArg (· ≫ π) h₅)
    rw [← loop_comp_whiskerRight]
    simp only [Category.assoc]
    rfl

end FieldTheoryResults.Orbifold

end
