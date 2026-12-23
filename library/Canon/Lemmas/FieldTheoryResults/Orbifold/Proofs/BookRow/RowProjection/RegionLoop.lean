/-
A loop of a line round a part of a row.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Part
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleLoop
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Bend

/-!
# Loops round some of the strands

A loop of a line round a coupon may be widened to enclose a further strand that passes the
coupon.  On the left this costs the contraction between the strand and the coupon's source; on
the right the strand gets the weights with which the bent crossing is undone.

## Main results

* `FieldTheoryResults.Orbifold.loop_crossPair_left`: a strand on the left.
* `FieldTheoryResults.Orbifold.loop_bend_right`: the two crossings of a strand on the right, bent.
* `FieldTheoryResults.Orbifold.loop_crossPair_right`, `loop_pass_right`: a strand on the right.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

section Left

variable {L M M' : C} {P : BimoduleStructure D.A D.A L} {Q : BimoduleStructure D.A D.A M'}
  {i : Fin 2} {e : L ⟶ L} {t : L ⊗ D.T ⟶ D.T ⊗ L} {t' : D.T ⊗ L ⟶ L ⊗ D.T}

/-- **A loop widened by a part on the left.** -/
theorem loop_crossPair_left (h : IsPartCrossing D P i e t t') (w : D.T ⟶ D.T)
    (κ : M ⊗ D.T ⟶ D.T ⊗ M) {κ' : D.T ⊗ M' ⟶ M' ⊗ D.T}
    (hκ : actFirstLeft D.bimodule.actLeft M' ≫ κ' = D.A ◁ κ' ≫ actFirstLeft Q.actLeft D.T)
    (E : M ⟶ M') :
    loop θ ((L ⊗ M) ◁ w ≫ crossPair t κ ≫ D.T ◁ (L ◁ E) ≫ crossPairBar t' κ') =
      e ▷ M ≫ L ◁ loop θ (M ◁ w ≫ κ ≫ D.T ◁ E ≫ κ') ≫ contraction P.actRight Q.actLeft := by
  rw [← loop_whiskerLeft, ← loop_comp_whiskerRight, ← loop_whiskerRight_comp]
  congr 1
  have hc : contraction P.actRight (actFirstLeft D.bimodule.actLeft M') ≫ L ◁ κ' =
      L ◁ κ' ≫ contraction P.actRight (actFirstLeft Q.actLeft D.T) := by
    simpa using (contraction_natural (f := 𝟙 L) (r := P.actRight) (r' := P.actRight) (by simp)
      hκ.symm).symm
  calc
    _ = (L ⊗ M) ◁ w ≫ (α_ L M D.T).hom ≫ L ◁ κ ≫ (α_ L D.T M).inv ≫
        (L ⊗ D.T) ◁ E ≫ (t ≫ t') ▷ M' ≫ (α_ L D.T M').hom ≫ L ◁ κ' ≫ (α_ L M' D.T).inv := by
      simp only [crossPair, crossPairBar, Category.assoc, comp_whiskerRight]
      rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, ← whisker_exchange_assoc]
    _ = (α_ L M D.T).hom ≫ L ◁ (M ◁ w ≫ κ ≫ D.T ◁ E) ≫ e ▷ (D.T ⊗ M') ≫
        contraction P.actRight (actFirstLeft D.bimodule.actLeft M') ≫ L ◁ κ' ≫
          (α_ L M' D.T).inv := by
      rw [h.comp_bar, contraction_actFirstLeft]
      simp
    _ = _ := by
      rw [reassoc_of% hc, ← whisker_exchange_assoc, contraction_actFirstLeft]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
        ← whisker_exchange_assoc, ← whisker_exchange_assoc]

end Left

section Right

variable {R R' : C} {M M' : C}

/-- **The crossings of a strand on the right of a loop, bent round.** -/
theorem loop_bend_right (F : M ⊗ D.T ⟶ M' ⊗ D.T) (t : R ⊗ D.T ⟶ D.T ⊗ R)
    (t' : D.T ⊗ R' ⟶ R' ⊗ D.T) (g : R ⟶ R') :
    loop θ ((α_ M R D.T).hom ≫ M ◁ t ≫ (α_ M D.T R).inv ≫ F ▷ R ≫ (α_ M' D.T R).hom ≫
        M' ◁ (D.T ◁ g ≫ t') ≫ (α_ M' R' D.T).inv) =
      𝟙 (M ⊗ R) ⊗≫ M ◁ η_ D.T (D.Tᘁ : C) ▷ R ⊗≫ F ▷ ((D.Tᘁ : C) ⊗ R) ⊗≫
        M' ◁ D.T ◁ (D.bendCrossing t ≫ g ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar t') ⊗≫
          M' ◁ evaluationTwisted θ D.T ▷ R' ⊗≫ 𝟙 (M' ⊗ R') := by
  have below : η_ D.T (D.Tᘁ : C) ▷ R ⊗≫ D.T ◁ D.bendCrossing t =
      (𝟙 _ : 𝟙_ C ⊗ R ⟶ _) ⊗≫ R ◁ η_ D.T (D.Tᘁ : C) ⊗≫ t ▷ (D.Tᘁ : C) ⊗≫
        (𝟙 _ : _ ⟶ D.T ⊗ (R ⊗ (D.Tᘁ : C))) := by
    simp only [bendCrossing]
    calc
      _ = 𝟙 _ ⊗≫ (η_ D.T (D.Tᘁ : C) ▷ (R ⊗ 𝟙_ C) ≫
            (D.T ⊗ (D.Tᘁ : C)) ◁ (R ◁ η_ D.T (D.Tᘁ : C))) ⊗≫
          (D.T ⊗ (D.Tᘁ : C)) ◁ t ▷ (D.Tᘁ : C) ⊗≫
            D.T ◁ ε_ D.T (D.Tᘁ : C) ▷ (R ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ (R ◁ η_ D.T (D.Tᘁ : C)) ⊗≫
          (η_ D.T (D.Tᘁ : C) ▷ ((R ⊗ D.T) ⊗ (D.Tᘁ : C)) ≫
            (D.T ⊗ (D.Tᘁ : C)) ◁ (t ▷ (D.Tᘁ : C))) ⊗≫
          D.T ◁ ε_ D.T (D.Tᘁ : C) ▷ (R ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ (R ◁ η_ D.T (D.Tᘁ : C)) ⊗≫ t ▷ (D.Tᘁ : C) ⊗≫
          (η_ D.T (D.Tᘁ : C) ▷ D.T ⊗≫ D.T ◁ ε_ D.T (D.Tᘁ : C)) ▷ (R ⊗ (D.Tᘁ : C)) ⊗≫
            𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have above : D.T ◁ D.bendCrossingBar t' ⊗≫ evaluationTwisted θ D.T ▷ R' =
      (𝟙 _ : D.T ⊗ (R' ⊗ (D.Tᘁ : C)) ⟶ _) ⊗≫ t' ▷ (D.Tᘁ : C) ⊗≫
        R' ◁ evaluationTwisted θ D.T ⊗≫ (𝟙 _ : _ ⟶ 𝟙_ C ⊗ R') := by
    simp only [bendCrossingBar]
    calc
      _ = 𝟙 _ ⊗≫ D.T ◁ TensorCat.coevaluationTwisted θ D.T ▷ (R' ⊗ (D.Tᘁ : C)) ⊗≫
          (D.T ⊗ (D.Tᘁ : C)) ◁ t' ▷ (D.Tᘁ : C) ⊗≫
            ((D.T ⊗ (D.Tᘁ : C)) ◁ (R' ◁ evaluationTwisted θ D.T) ≫
              evaluationTwisted θ D.T ▷ (R' ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ D.T ◁ TensorCat.coevaluationTwisted θ D.T ▷ (R' ⊗ (D.Tᘁ : C)) ⊗≫
          ((D.T ⊗ (D.Tᘁ : C)) ◁ (t' ▷ (D.Tᘁ : C)) ≫
            evaluationTwisted θ D.T ▷ ((R' ⊗ D.T) ⊗ (D.Tᘁ : C))) ⊗≫
            𝟙_ C ◁ (R' ◁ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (D.T ◁ TensorCat.coevaluationTwisted θ D.T ≫ (α_ D.T (D.Tᘁ : C) D.T).inv ≫
            evaluationTwisted θ D.T ▷ D.T) ▷ (R' ⊗ (D.Tᘁ : C)) ⊗≫ t' ▷ (D.Tᘁ : C) ⊗≫
          𝟙_ C ◁ (R' ◁ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [twisted_zigzag D.isRibbon]; monoidal
  symm
  calc
    _ = 𝟙 _ ⊗≫ M ◁ η_ D.T (D.Tᘁ : C) ▷ R ⊗≫
        (F ▷ ((D.Tᘁ : C) ⊗ R) ≫ (M' ⊗ D.T) ◁ D.bendCrossing t) ⊗≫
          M' ◁ D.T ◁ (g ▷ (D.Tᘁ : C)) ⊗≫
            M' ◁ (D.T ◁ D.bendCrossingBar t' ⊗≫ evaluationTwisted θ D.T ▷ R') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η_ D.T (D.Tᘁ : C) ▷ R ⊗≫ D.T ◁ D.bendCrossing t) ⊗≫
        F ▷ (R ⊗ (D.Tᘁ : C)) ⊗≫ M' ◁ D.T ◁ (g ▷ (D.Tᘁ : C)) ⊗≫
          M' ◁ (D.T ◁ D.bendCrossingBar t' ⊗≫ evaluationTwisted θ D.T ▷ R') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [below, above]
      simp only [loop]
      monoidal

variable {t : R ⊗ D.T ⟶ D.T ⊗ R} {t' : D.T ⊗ R ⟶ R ⊗ D.T} {g : R ⟶ R}

/-- **A loop widened by a strand that only passes on the right.** -/
theorem loop_pass_right (F : M ⊗ D.T ⟶ M' ⊗ D.T)
    (hb : D.bendCrossing t ≫ g ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar t' = (D.Tᘁ : C) ◁ g) :
    loop θ ((α_ M R D.T).hom ≫ M ◁ t ≫ (α_ M D.T R).inv ≫ F ▷ R ≫ (α_ M' D.T R).hom ≫
        M' ◁ (D.T ◁ g ≫ t') ≫ (α_ M' R D.T).inv) = loop θ F ⊗ₘ g := by
  rw [loop_bend_right, hb, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ M ◁ η_ D.T (D.Tᘁ : C) ▷ R ⊗≫ F ▷ (D.Tᘁ : C) ▷ R ⊗≫
        ((M' ⊗ (D.T ⊗ (D.Tᘁ : C))) ◁ g ≫ (M' ◁ evaluationTwisted θ D.T) ▷ R) ⊗≫
          𝟙 (M' ⊗ R) := by monoidal
    _ = _ := by rw [whisker_exchange]; simp only [loop]; monoidal

variable {Q : BimoduleStructure D.A D.A R}

/-- **A loop widened by a strand on the right**: its weight `g` is the one with which the bent
crossing is undone. -/
theorem loop_crossPair_right {rM : M ⊗ D.A ⟶ M} (F : M ⊗ D.T ⟶ M' ⊗ D.T)
    (hF : IsBalancedPairing rM D.bimodule.actLeft F)
    (hb : D.bendCrossing t ≫ g ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar t' =
      contraction (dualActLeft D.bimodule.actLeft) Q.actLeft ≫ (D.Tᘁ : C) ◁ g) :
    loop θ ((α_ M R D.T).hom ≫ M ◁ t ≫ (α_ M D.T R).inv ≫ F ▷ R ≫ (α_ M' D.T R).hom ≫
        M' ◁ (D.T ◁ g ≫ t') ≫ (α_ M' R D.T).inv) =
      contraction rM Q.actLeft ≫ (loop θ F ⊗ₘ g) := by
  rw [loop_bend_right, hb, MonoidalCategory.tensorHom_def]
  have cup : η_ D.T (D.Tᘁ : C) ▷ R ⊗≫
      D.T ◁ contraction (dualActLeft D.bimodule.actLeft) Q.actLeft =
      (𝟙 _ : 𝟙_ C ⊗ R ⟶ _) ⊗≫ (η[D.A] ≫ Δ[D.A]) ▷ R ⊗≫
        D.A ◁ η_ D.T (D.Tᘁ : C) ▷ (D.A ⊗ R) ⊗≫
          D.bimodule.actLeft ▷ (D.Tᘁ : C) ▷ (D.A ⊗ R) ⊗≫
            D.T ◁ (D.Tᘁ : C) ◁ Q.actLeft ⊗≫
              (𝟙 _ : _ ⟶ D.T ⊗ ((D.Tᘁ : C) ⊗ R)) := by
    simp only [contraction_eq, dualActLeft]
    calc
      _ = 𝟙 _ ⊗≫ (η_ D.T (D.Tᘁ : C) ▷ (𝟙_ C ⊗ R) ≫
            (D.T ⊗ (D.Tᘁ : C)) ◁ ((η[D.A] ≫ Δ[D.A]) ▷ R)) ⊗≫
          (D.T ⊗ (D.Tᘁ : C) ⊗ D.A) ◁ η_ D.T (D.Tᘁ : C) ▷ (D.A ⊗ R) ⊗≫
            D.T ◁ (D.Tᘁ : C) ◁ D.bimodule.actLeft ▷ (D.Tᘁ : C) ▷ (D.A ⊗ R) ⊗≫
              D.T ◁ ε_ D.T (D.Tᘁ : C) ▷ ((D.Tᘁ : C) ⊗ D.A ⊗ R) ⊗≫
                D.T ◁ (D.Tᘁ : C) ◁ Q.actLeft ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η[D.A] ≫ Δ[D.A]) ▷ R ⊗≫
          (η_ D.T (D.Tᘁ : C) ▷ ((D.A ⊗ 𝟙_ C) ⊗ (D.A ⊗ R)) ≫
            (D.T ⊗ (D.Tᘁ : C)) ◁ ((D.A ◁ η_ D.T (D.Tᘁ : C)) ▷ (D.A ⊗ R))) ⊗≫
            D.T ◁ (D.Tᘁ : C) ◁ D.bimodule.actLeft ▷ (D.Tᘁ : C) ▷ (D.A ⊗ R) ⊗≫
              D.T ◁ ε_ D.T (D.Tᘁ : C) ▷ ((D.Tᘁ : C) ⊗ D.A ⊗ R) ⊗≫
                D.T ◁ (D.Tᘁ : C) ◁ Q.actLeft ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (η[D.A] ≫ Δ[D.A]) ▷ R ⊗≫ D.A ◁ η_ D.T (D.Tᘁ : C) ▷ (D.A ⊗ R) ⊗≫
          (η_ D.T (D.Tᘁ : C) ▷ (((D.A ⊗ D.T) ⊗ (D.Tᘁ : C)) ⊗ (D.A ⊗ R)) ≫
            (D.T ⊗ (D.Tᘁ : C)) ◁ (D.bimodule.actLeft ▷ (D.Tᘁ : C) ▷ (D.A ⊗ R))) ⊗≫
              D.T ◁ ε_ D.T (D.Tᘁ : C) ▷ ((D.Tᘁ : C) ⊗ D.A ⊗ R) ⊗≫
                D.T ◁ (D.Tᘁ : C) ◁ Q.actLeft ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (η[D.A] ≫ Δ[D.A]) ▷ R ⊗≫ D.A ◁ η_ D.T (D.Tᘁ : C) ▷ (D.A ⊗ R) ⊗≫
          D.bimodule.actLeft ▷ (D.Tᘁ : C) ▷ (D.A ⊗ R) ⊗≫
            (η_ D.T (D.Tᘁ : C) ▷ D.T ⊗≫ D.T ◁ ε_ D.T (D.Tᘁ : C)) ▷
              ((D.Tᘁ : C) ⊗ D.A ⊗ R) ⊗≫ D.T ◁ (D.Tᘁ : C) ◁ Q.actLeft ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hm : (M ◁ D.bimodule.actLeft) ≫ F = (α_ M D.A D.T).inv ≫ rM ▷ D.T ≫ F := by
    unfold IsBalancedPairing at hF
    rw [hF, Iso.inv_hom_id_assoc]
  calc
    _ = 𝟙 _ ⊗≫ M ◁ η_ D.T (D.Tᘁ : C) ▷ R ⊗≫
        (F ▷ ((D.Tᘁ : C) ⊗ R) ≫
          (M' ⊗ D.T) ◁ contraction (dualActLeft D.bimodule.actLeft) Q.actLeft) ⊗≫
          M' ◁ D.T ◁ (D.Tᘁ : C) ◁ g ⊗≫ M' ◁ evaluationTwisted θ D.T ▷ R ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η_ D.T (D.Tᘁ : C) ▷ R ⊗≫
          D.T ◁ contraction (dualActLeft D.bimodule.actLeft) Q.actLeft) ⊗≫
        F ▷ ((D.Tᘁ : C) ⊗ R) ⊗≫
          M' ◁ D.T ◁ (D.Tᘁ : C) ◁ g ⊗≫ M' ◁ evaluationTwisted θ D.T ▷ R ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η[D.A] ≫ Δ[D.A]) ▷ R ⊗≫ M ◁ D.A ◁ η_ D.T (D.Tᘁ : C) ▷ (D.A ⊗ R) ⊗≫
        ((M ◁ D.bimodule.actLeft) ▷ (D.Tᘁ : C) ▷ (D.A ⊗ R) ⊗≫
          ((M ⊗ D.T) ◁ (D.Tᘁ : C) ◁ Q.actLeft ≫ F ▷ ((D.Tᘁ : C) ⊗ R))) ⊗≫
          M' ◁ D.T ◁ (D.Tᘁ : C) ◁ g ⊗≫ M' ◁ evaluationTwisted θ D.T ▷ R ⊗≫ 𝟙 _ := by
      rw [cup]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η[D.A] ≫ Δ[D.A]) ▷ R ⊗≫ M ◁ D.A ◁ η_ D.T (D.Tᘁ : C) ▷ (D.A ⊗ R) ⊗≫
        (M ◁ D.bimodule.actLeft ≫ F) ▷ (D.Tᘁ : C) ▷ (D.A ⊗ R) ⊗≫
          (((M' ⊗ D.T) ⊗ (D.Tᘁ : C)) ◁ (Q.actLeft ≫ g) ≫
            ((α_ M' D.T (D.Tᘁ : C)).hom ≫ M' ◁ evaluationTwisted θ D.T ≫ (ρ_ M').hom) ▷ R) ⊗≫
          𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η[D.A] ≫ Δ[D.A]) ▷ R ⊗≫
        ((M ⊗ D.A) ◁ η_ D.T (D.Tᘁ : C) ≫ rM ▷ (D.T ⊗ (D.Tᘁ : C))) ▷ (D.A ⊗ R) ⊗≫
        F ▷ (D.Tᘁ : C) ▷ (D.A ⊗ R) ⊗≫
          ((α_ M' D.T (D.Tᘁ : C)).hom ≫ M' ◁ evaluationTwisted θ D.T ≫ (ρ_ M').hom) ▷
            (D.A ⊗ R) ⊗≫ M' ◁ (Q.actLeft ≫ g) := by
      rw [hm, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η[D.A] ≫ Δ[D.A]) ▷ R ⊗≫ rM ▷ (D.A ⊗ R) ⊗≫
        (loop θ F ▷ (D.A ⊗ R) ≫ M' ◁ Q.actLeft) ⊗≫ M' ◁ g := by
      rw [whisker_exchange]; simp only [loop]; monoidal
    _ = _ := by
      rw [← whisker_exchange, contraction_eq]; monoidal

end Right

end FieldTheoryResults.Orbifold

end
