/-
A loop widened past a strand, with its weight on the closing segment.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionStrands
import Canon.Lemmas.DefectTQFT.Orbifold.Average.BubbleLaws

/-!
# Widening a loop past a strand on the right

The weight of a bubble moves past a crossing up to the weights with which the bent crossing is
undone.  These weights therefore drop out of a loop that carries the weight of the bubble on its
closing segment: widened past a strand on the right, it only gains the gluing.

## Main results

* `FieldTheoryResults.Orbifold.bubbleWeight_crossing`: the weight of a bubble past a crossing.
* `FieldTheoryResults.Orbifold.loop_widen_right`: a loop widened past a crossed strand.
* `FieldTheoryResults.Orbifold.loop_widen_pass`: a loop widened past an object beside it.
* `FieldTheoryResults.Orbifold.IsPartCrossing.loop_pair_right`, `loop_pass_line`, `loop_pair_left`: the
  same for parts, with the idempotent of the widened part.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {M M' R : C} {i : Fin 2} {t : R ⊗ D.T ⟶ D.T ⊗ R} {t' : D.T ⊗ R ⟶ R ⊗ D.T}

/-- **The weight of a bubble passes a crossing** up to the reversed weight of the object. -/
theorem bubbleWeight_crossing {P : BimoduleStructure D.A D.A R} (h : D.IsCrossing P i t) :
    reversedWeight D P ▷ D.T ≫ R ◁ D.bubbleWeight ≫ t =
      t ≫ D.bubbleWeight ▷ R ≫ D.T ◁ reversedWeight D P := by
  have ha : IsCentralEnd (D.psi.inv ≫ D.psi.inv) :=
    D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have hb : IsCentralEnd (D.psi.hom ≫ D.psi.hom) := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  have hab : (D.psi.inv ≫ D.psi.inv) ≫ D.psi.hom ≫ D.psi.hom = 𝟙 D.A := by simp
  let S := sheetPair D i (D.psi.inv ≫ D.psi.inv) (D.psi.hom ≫ D.psi.hom)
  let K := D.weightAt i.rev ≫ D.weightAt i.rev
  let L := actLeftBy D.bimodule.actLeft (D.psi.inv ≫ D.psi.inv)
  have hw : D.bubbleWeight = (K ≫ S) ≫ L := by
    have e : ∀ j, D.weightAt j ≫ D.weightLeftInv = D.weightLeftInv ≫ D.weightAt j := fun j => by
      rw [weightAt_eq_sheetWeight, Category.assoc, ← D.weightLeftInv_sheetWeight,
        ← reassoc_of% D.weightLeftInv_sheetWeight]
    have hS : D.weightAt i.rev ≫ S = D.weightAt i := by
      simp only [S, sheetPair, ← weightAt_eq, ← weightAtInv_eq]
      simp [weightAt_eq_sheetWeight, weightAtInv_eq_sheetWeight]
    have hc : D.weightAt 1 ≫ D.weightAt 0 = D.weightAt 0 ≫ D.weightAt 1 := by
      rw [weightAt_eq, weightAt_eq]
      exact sheet_comm 1 0 hb
    simp only [K, L, ← weightLeftInv_eq, Category.assoc, reassoc_of% hS, e, reassoc_of% e,
      bubbleWeight_eq]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact congrArg (D.weightLeftInv ≫ ·) hc.symm
    · rfl
  have hL : L ≫ actLeftBy D.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) = 𝟙 D.T := by
    change actLeftBy _ _ ≫ _ = _
    rw [actLeftBy_comp D.bimodule.mul_actLeft _ hb.mul_right, hab,
      actLeftBy_id D.bimodule.one_actLeft]
  have hK : R ◁ K ≫ t = t ≫ K ▷ R := by
    simp only [K, weightAt_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      comp_whiskerRight]
    rw [crossing_actRightBy_rev h, reassoc_of% crossing_actRightBy_rev h]
  have hl : actLeftBy P.actLeft (D.psi.inv ≫ D.psi.inv) ▷ D.T ≫ t = t ≫ L ▷ R := by
    have e := actLeftBy_naturality h.left.symm (D.psi.inv ≫ D.psi.inv)
    rwa [actLeftBy_actFirstLeft, actLeftBy_actFirstLeft] at e
  have hr : actRightBy P.actRight (D.psi.hom ≫ D.psi.hom) ▷ D.T ≫ t =
      R ◁ actLeftBy D.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ≫ t := by
    refine actRightBy_whiskerRight_comp ?_ _
    rw [← h.below_comp, reassoc_of% (contraction_balanced P.actRight_mul D.bimodule.mul_actLeft)]
  simp only [reversedWeight, comp_whiskerRight, Category.assoc]
  rw [hw]
  calc
    _ = actLeftBy P.actLeft (D.psi.inv ≫ D.psi.inv) ▷ D.T ≫ R ◁ (K ≫ S) ≫
        R ◁ L ≫ actRightBy P.actRight (D.psi.hom ≫ D.psi.hom) ▷ D.T ≫ t := by
      rw [← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]
    _ = actLeftBy P.actLeft (D.psi.inv ≫ D.psi.inv) ▷ D.T ≫ R ◁ (K ≫ S) ≫ t := by
      rw [hr, ← MonoidalCategory.whiskerLeft_comp_assoc R L, hL]
      simp
    _ = R ◁ K ≫ R ◁ S ≫ t ≫ L ▷ R := by
      rw [← whisker_exchange_assoc, hl]
      simp
    _ = R ◁ K ≫ t ≫ S ▷ R ≫ D.T ◁ reversedWeight D P ≫ L ▷ R := by
      rw [← reassoc_of% crossing_sheetPair h ha hb hab]
      rfl
    _ = _ := by
      rw [reassoc_of% hK, whisker_exchange]
      simp only [K, reversedWeight, comp_whiskerRight, Category.assoc]

/-- The reversed weight of a strand on the right passes through the inside of a loop with the
weight of a bubble. -/
theorem reversedWeight_crossPair {Q : BimoduleStructure D.A D.A R} (h : D.IsCrossing Q i t)
    (κ : M ⊗ D.T ⟶ D.T ⊗ M) (E : M ⟶ M') (κ' : D.T ⊗ M' ⟶ M' ⊗ D.T) :
    (α_ M R D.T).hom ≫ M ◁ t ≫ (α_ M D.T R).inv ≫
      (M ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') ▷ R ≫ (α_ M' D.T R).hom ≫
        M' ◁ (D.T ◁ reversedWeight D Q ≫ t') ≫ (α_ M' R D.T).inv =
      (M ◁ reversedWeight D Q) ▷ D.T ≫ (M ⊗ R) ◁ D.bubbleWeight ≫ crossPair κ t ≫
        D.T ◁ (E ▷ R) ≫ crossPairBar κ' t' := by
  calc
    _ = 𝟙 _ ⊗≫ M ◁ (t ≫ D.bubbleWeight ▷ R) ⊗≫ ((κ ≫ D.T ◁ E ≫ κ') ▷ R ≫
        (M' ⊗ D.T) ◁ reversedWeight D Q) ⊗≫ M' ◁ t' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (t ≫ D.bubbleWeight ▷ R ≫ D.T ◁ reversedWeight D Q) ⊗≫
        (κ ≫ D.T ◁ E ≫ κ') ▷ R ⊗≫ M' ◁ t' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← bubbleWeight_crossing h]
      simp only [crossPair, crossPairBar]
      monoidal

/-- **A loop with the weight of a bubble is widened past a strand on the right** by the gluing
alone. -/
theorem loop_widen_right {Q : BimoduleStructure D.A D.A R} (h : D.IsCrossing Q i t)
    (hb : D.bendCrossing t ≫ reversedWeight D Q ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar t' =
      contraction (dualActLeft D.bimodule.actLeft) Q.actLeft ≫
        (D.Tᘁ : C) ◁ reversedWeight D Q)
    {rM : M ⊗ D.A ⟶ M} {κ : M ⊗ D.T ⟶ D.T ⊗ M}
    (hκ : IsBalancedPairing rM D.bimodule.actLeft κ) (E : M ⟶ M')
    (κ' : D.T ⊗ M' ⟶ M' ⊗ D.T) :
    loop θ ((M ⊗ R) ◁ D.bubbleWeight ≫ crossPair κ t ≫ D.T ◁ (E ▷ R) ≫ crossPairBar κ' t') =
      contraction rM Q.actLeft ≫ loop θ (M ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') ▷ R := by
  have hF : IsBalancedPairing rM D.bimodule.actLeft (M ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') := by
    have e : rM ▷ D.T ≫ M ◁ D.bubbleWeight = (M ⊗ D.A) ◁ D.bubbleWeight ≫ rM ▷ D.T :=
      whisker_exchange ..|>.symm
    unfold IsBalancedPairing at hκ ⊢
    rw [reassoc_of% e, reassoc_of% hκ, ← MonoidalCategory.whiskerLeft_comp_assoc M
      D.bimodule.actLeft, ← actLeft_bubbleWeight]
    monoidal
  have main := loop_crossPair_right (θ := θ) (t := t) (t' := t') (g := reversedWeight D Q)
    (M ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') hF hb
  rw [reversedWeight_crossPair h, loop_whiskerRight_comp] at main
  have ha : IsCentralEnd (D.psi.hom ≫ D.psi.hom) := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  have hl : D.A ◁ reversedWeightInv D Q ≫ Q.actLeft = Q.actLeft ≫ reversedWeightInv D Q := by
    simp only [reversedWeightInv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actRightBy_actLeft Q.actLeft_actRight,
      reassoc_of% whiskerLeft_actLeftBy Q.mul_actLeft ha.mul_left ha.mul_right]
  calc
    _ = M ◁ reversedWeightInv D Q ≫ M ◁ reversedWeight D Q ≫
        loop θ ((M ⊗ R) ◁ D.bubbleWeight ≫ crossPair κ t ≫ D.T ◁ (E ▷ R) ≫
          crossPairBar κ' t') := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, reversedWeightInv_comp]; simp
    _ = _ := by
      have hc : M ◁ reversedWeightInv D Q ≫ contraction rM Q.actLeft =
          contraction rM Q.actLeft ≫ M ◁ reversedWeightInv D Q := by
        simpa using contraction_natural (f := 𝟙 M) (r := rM) (r' := rM) (by simp) hl
      rw [main, ← Category.assoc, hc, Category.assoc, MonoidalCategory.tensorHom_def,
        whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, reversedWeightInv_comp]
      simp

/-- **A loop is widened past an object beside it** that does not meet it. -/
theorem loop_widen_pass
    (hw : R ◁ D.bubbleWeight ≫ t = t ≫ D.bubbleWeight ▷ R)
    (hb : D.bendCrossing t ≫ D.bendCrossingBar t' = 𝟙 ((D.Tᘁ : C) ⊗ R))
    (κ : M ⊗ D.T ⟶ D.T ⊗ M) (E : M ⟶ M') (κ' : D.T ⊗ M' ⟶ M' ⊗ D.T) :
    loop θ ((M ⊗ R) ◁ D.bubbleWeight ≫ crossPair κ t ≫ D.T ◁ (E ▷ R) ≫ crossPairBar κ' t') =
      loop θ (M ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') ▷ R := by
  conv_rhs => rw [← tensorHom_id]
  rw [← loop_pass_right (t := t) (t' := t') (g := 𝟙 R) _ (by simpa using hb)]
  congr 1
  calc
    _ = 𝟙 _ ⊗≫ M ◁ (R ◁ D.bubbleWeight ≫ t) ⊗≫ (κ ≫ D.T ◁ E ≫ κ') ▷ R ⊗≫ M' ◁ t' ⊗≫ 𝟙 _ := by
      simp only [crossPair, crossPairBar]; monoidal
    _ = _ := by rw [hw]; monoidal

/-- A loop is widened past an object that the line passes, in front or behind. -/
theorem loop_widen_line (ov : Bool) (S : C) (κ : M ⊗ D.T ⟶ D.T ⊗ M) (E : M ⟶ M')
    (κ' : D.T ⊗ M' ⟶ M' ⊗ D.T) :
    loop θ ((M ⊗ S) ◁ D.bubbleWeight ≫ crossPair κ (crossLeftwards ov D.T S).hom ≫
        D.T ◁ (E ▷ S) ≫ crossPairBar κ' (crossLeftwards ov D.T S).inv) =
      loop θ (M ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') ▷ S := by
  cases ov <;> simp only [crossLeftwards]
  · exact loop_widen_pass (BraidedCategory.braiding_naturality_right ..)
      (by simpa using over_bend D (𝟙 S)) κ E κ'
  · exact loop_widen_pass (BraidedCategory.braiding_inv_naturality_right ..)
      (by simpa using under_bend D (𝟙 S)) κ E κ'

namespace IsPartCrossing

variable {X Y : C} {P : BimoduleStructure D.A D.A X} {Q : BimoduleStructure D.A D.A Y}
  {e : X ⟶ X} {f : Y ⟶ Y} {κ : X ⊗ D.T ⟶ D.T ⊗ X} {κ' : D.T ⊗ X ⟶ X ⊗ D.T}
  {s : Y ⊗ D.T ⟶ D.T ⊗ Y} {s' : D.T ⊗ Y ⟶ Y ⊗ D.T}

/-- A loop round a part absorbs the idempotent of the part. -/
theorem comp_loop (h : IsPartCrossing D P i e κ κ') (E : X ⟶ X) :
    e ≫ loop θ (X ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') =
      loop θ (X ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') := by
  rw [← loop_whiskerRight_comp, ← whisker_exchange_assoc, reassoc_of% h.below]

/-- **A loop round a part is widened past a strand on the right.** -/
theorem loop_pair_right (h : IsPartCrossing D P i e κ κ') (hs : D.IsCrossing Q i s)
    (hb : D.bendCrossing s ≫ reversedWeight D Q ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar s' =
      contraction (dualActLeft D.bimodule.actLeft) Q.actLeft ≫
        (D.Tᘁ : C) ◁ reversedWeight D Q)
    {E L : X ⟶ X} (hE : loop θ (X ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') = e ≫ L) :
    loop θ ((X ⊗ Y) ◁ D.bubbleWeight ≫ crossPair κ s ≫ D.T ◁ (E ▷ Y) ≫ crossPairBar κ' s') =
      glue P Q e (𝟙 Y) ≫ L ▷ Y := by
  have hκ : IsBalancedPairing P.actRight D.bimodule.actLeft κ := by
    rw [← h.crossing.below_comp]
    exact (contraction_isBalanced P.actRight_mul D.bimodule.mul_actLeft).comp _
  rw [loop_widen_right hs hb hκ, hE, comp_whiskerRight, glue,
    ← reassoc_of% whiskerRight_contraction_comm (Q := Q) h.right]
  simp

/-- **A loop round a part is widened past an object that the line passes.** -/
theorem loop_pass_line {E L : X ⟶ X} (S : C)
    (hE : loop θ (X ◁ D.bubbleWeight ≫ κ ≫ D.T ◁ E ≫ κ') = e ≫ L) :
    loop θ ((X ⊗ S) ◁ D.bubbleWeight ≫
        crossPair κ (crossLeftwards (decide (i = 0)) D.T S).hom ≫ D.T ◁ (E ▷ S) ≫
          crossPairBar κ' (crossLeftwards (decide (i = 0)) D.T S).inv) = e ▷ S ≫ L ▷ S := by
  rw [← comp_whiskerRight, ← hE]
  exact loop_widen_line _ S κ E κ'

/-- **A loop round a part is widened past a part on the left.** -/
theorem loop_pair_left (h : IsPartCrossing D P i e κ κ') (h' : IsPartCrossing D Q i f s s')
    {E L : Y ⟶ Y} (hE : loop θ (Y ◁ D.bubbleWeight ≫ s ≫ D.T ◁ E ≫ s') = f ≫ L) :
    loop θ ((X ⊗ Y) ◁ D.bubbleWeight ≫ crossPair κ s ≫ D.T ◁ (X ◁ E) ≫ crossPairBar κ' s') =
      e ▷ Y ≫ X ◁ f ≫ X ◁ L ≫ contraction P.actRight Q.actLeft := by
  rw [loop_crossPair_left h D.bubbleWeight s h'.crossingBar.left, hE,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Maps absorb the idempotent of two parts next to each other piece by piece. -/
theorem absorb_glue (h : IsPartCrossing D P i e κ κ') (h' : IsPartCrossing D Q i f s s')
    {Z Z' : C} {ι : Z ⟶ X ⊗ Y} {π : X ⊗ Y ⟶ Z'} (hι : ι ≫ glue P Q e f = ι)
    (hπ : glue P Q e f ≫ π = π) :
    ι ≫ e ▷ Y = ι ∧ ι ≫ X ◁ f = ι ∧ contraction P.actRight Q.actLeft ≫ π = π := by
  have ce := whiskerRight_contraction_comm (Q := Q) h.right
  have cf := whiskerLeft_snd_contraction_comm (P := P) h'.left
  have cI : contraction P.actRight Q.actLeft ≫ contraction P.actRight Q.actLeft =
      contraction P.actRight Q.actLeft :=
    contraction_comp D.comul_mul P.actRight_one P.actRight_mul
      (contraction_isBalanced P.actRight_mul Q.mul_actLeft)
  have g₁ : glue P Q e f ≫ e ▷ Y = glue P Q e f := by
    simp only [glue, Category.assoc]
    rw [← ce, whisker_exchange_assoc, ← comp_whiskerRight_assoc, h.idem]
  have g₂ : glue P Q e f ≫ X ◁ f = glue P Q e f := by
    simp only [glue, Category.assoc]
    rw [← cf, ← MonoidalCategory.whiskerLeft_comp_assoc, h'.idem]
  have g₃ : contraction P.actRight Q.actLeft ≫ glue P Q e f = glue P Q e f := by
    simp only [glue]
    rw [← reassoc_of% ce, ← reassoc_of% cf, cI]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hι, Category.assoc, g₁]
  · rw [← hι, Category.assoc, g₂]
  · rw [← hπ, reassoc_of% g₃]

end IsPartCrossing

end FieldTheoryResults.Orbifold

end
