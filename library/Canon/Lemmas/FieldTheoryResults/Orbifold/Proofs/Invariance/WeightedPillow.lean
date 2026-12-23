/-
Weighted pillows of a special orbifold datum.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.WeightedTurned
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.Pillow

/-!
# Weighted pillows

Two opposite tetrahedra on three faces at their last vertex in the machine's order, the first of
the dual graph, with `ψ²` on the three edges there have the value `φ⁻²` on the remaining face.

## Main results

* `FieldTheoryResults.Orbifold.pillow_reversed`: the identity.
* `FieldTheoryResults.Orbifold.hasWeightedPillow`: the pillows.
-/

open Function Finset
open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT TensorCat
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.Pillow (layer)

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ)

/-- The trace over the first line of its contraction with the second through the second sheet,
with the weights of the two other regions. -/
theorem loopLeft_contraction_snd :
    loopLeft θ ((D.weightAt 0 ≫ D.weightLeft) ▷ D.T ≫
        contraction (D.actAt 1) D.bimodule.actLeft) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • D.weightLeft := by
  let T' : C := (D.Tᘁ : C)
  let g := D.psi.hom ≫ D.psi.hom
  have hg : IsCentralEnd g := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  let w := D.weightAt 0 ≫ D.weightLeft
  let e : 𝟙_ C ⟶ D.A ⊗ D.A := η[D.A] ≫ Δ[D.A]
  have hbub : (λ_ D.A).inv ≫ TensorCat.coevaluationTwisted θ D.T ▷ D.A ≫
      (α_ T' D.T D.A).hom ≫ T' ◁ (w ▷ D.A ≫ D.actAt 1) ≫ ε_ D.T T' =
        ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (g ≫ ε[D.A]) := by
    have hw : (D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom ≫ D.leftWeight.hom ≫
        D.leftWeight.hom = w := by
      rw [← Category.assoc]; rfl
    rw [← hw]
    simp only [g, Category.assoc]
    exact D.bubble_zero_fst
  calc
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ≫
          T' ◁ (w ≫ (ρ_ D.T).inv ≫ D.T ◁ e)) ▷ D.T ⊗≫
        ((T' ◁ D.actAt 1) ▷ (D.A ⊗ D.T) ≫ (T' ⊗ D.T) ◁ D.bimodule.actLeft) ⊗≫
          ε_ D.T T' ▷ D.T ⊗≫ 𝟙 _ := by
      simp only [loopLeft, contraction_eq, w, e, T']
      monoidal
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ≫
          T' ◁ (w ≫ (ρ_ D.T).inv ≫ D.T ◁ e)) ▷ D.T ⊗≫
        (T' ◁ D.actAt 1) ▷ (D.A ⊗ D.T) ⊗≫
          ((T' ⊗ D.T) ◁ D.bimodule.actLeft ≫ ε_ D.T T' ▷ D.T) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((TensorCat.coevaluationTwisted θ D.T ≫ T' ◁ w) ▷ 𝟙_ C ≫ (T' ⊗ D.T) ◁ e) ▷ D.T ⊗≫
        (T' ◁ D.actAt 1 ≫ ε_ D.T T') ▷ (D.A ⊗ D.T) ⊗≫ D.bimodule.actLeft := by
      rw [whisker_exchange]; monoidal
    _ = (λ_ D.T).inv ≫ (e ≫ ((λ_ D.A).inv ≫ TensorCat.coevaluationTwisted θ D.T ▷ D.A ≫
          (α_ T' D.T D.A).hom ≫ T' ◁ (w ▷ D.A ≫ D.actAt 1) ≫ ε_ D.T T') ▷ D.A ≫
            (λ_ D.A).hom) ▷ D.T ≫ D.bimodule.actLeft := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [hbub, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        CrossingObject.copairing_counit hg, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul, weightLeft_eq]
      rfl

/-- **The pillow at the first vertex**: `α` and `ᾱ` with `ψ²` on the three edges there, closed up
along the first of their common faces, are `φ⁻²` times the identity. -/
theorem pillow_reversed :
    loopLeft θ (D.alpha ≫ D.weightLeft ▷ D.T ≫ D.T ◁ D.weightLeft ≫ D.T ◁ D.weightAt 0 ≫
        D.alphaBar) = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • 𝟙 D.T := by
  let C1 := contraction (D.actAt 1) D.bimodule.actLeft
  let W := D.weightAt 0 ≫ D.weightLeft
  have hout : D.alpha ≫ D.T ◁ D.weightLeft ≫ D.alphaBar = C1 ≫ D.T ◁ D.weightLeftInv :=
    D.alpha_alphaBar
  have hab : D.T ◁ D.weightAt 0 ≫ D.alphaBar = D.alphaBar ≫ D.weightAt 0 ▷ D.T := by
    simp only [weightAt_eq]; exact alphaBar_edge_ab D _
  have had : D.weightLeft ▷ D.T ≫ D.alphaBar = D.alphaBar ≫ D.weightLeft ▷ D.T := by
    simp only [weightLeft_eq]; exact alphaBar_edge_ad D _
  have hW : W ▷ D.T ≫ C1 = C1 ≫ W ▷ D.T := by
    refine whiskerRight_comp_contraction D ?_
    simp only [W, comp_whiskerRight, Category.assoc, weightLeft_eq,
      actLeftBy_actRight (D.actLeft_actAt 1)]
    rw [weightAt_eq_sheetWeight, comp_whiskerRight, Category.assoc,
      reassoc_of% D.actAt_sheetWeight 0 1, reassoc_of% D.actAt_sheetWeight 0 1, Category.assoc]
  have hc : D.weightLeft ≫ D.weightAt 0 = W := by
    simp only [W, weightLeft_eq, weightAt_eq]
    exact D.actLeftBy_actAtBy_comm 0 _ _
  have h : D.alpha ≫ D.weightLeft ▷ D.T ≫ D.T ◁ D.weightLeft ≫ D.T ◁ D.weightAt 0 ≫
      D.alphaBar = (W ▷ D.T ≫ C1) ≫ D.T ◁ D.weightLeftInv := by
    rw [hab, ← whisker_exchange_assoc, reassoc_of% had, ← comp_whiskerRight, hc,
      reassoc_of% hout, hW, Category.assoc, whisker_exchange]
  rw [h, loopLeft_comp_whiskerLeft, loopLeft_contraction_snd, Linear.smul_comp,
    weightLeft_weightLeftInv]

/-- A coupon of `α` with the powers of the edges at the new vertex of a pillow. -/
theorem datumCoupon_pillow :
    datumCoupon D false (fun _ j => if j = 3 then 2 else 0) =
      D.alpha ≫ D.weightLeft ▷ D.T ≫ D.T ◁ D.weightLeft ≫ D.T ◁ D.weightAt 0 := by
  have hl : lowRow (reversedExponent fun _ j : Fin 4 => if j = 3 then 2 else 0) = 0 := by
    simp [lowRow, reversedExponent, Row.single_zero]
  have hh : highRow (reversedExponent fun _ j : Fin 4 => if j = 3 then 2 else 0) =
      Row.single 0 0 2 + Row.single 1 0 2 + Row.single 1 1 2 := by
    simp [highRow, reversedExponent, Row.single_zero]
  simp only [datumCoupon, Bool.false_eq_true, if_false, couponLabel, orientedCoupon, if_true, hl,
    hh, weightedCoupon, rowWeight_zero, Category.id_comp, rowWeight_add, rowWeight_single_zero,
    rowWeight_single_one, regionWeight_zero_sq, regionWeight_one_sq, Category.assoc]

variable (hθ : TensorCat.IsRibbon θ)

/-- **Weighted pillows.** -/
theorem hasWeightedPillow (σ : Bool) : HasWeightedPillow D hθ σ := by
  intro g₀
  let E : Fin 4 → Fin 4 → ℕ := fun _ j => if j = 3 then 2 else 0
  have key : ∀ F : D.T ⊗ D.T ⟶ D.T ⊗ D.T,
      @Pivotal.leftPartialTrace C _ _ D.T (D.Tᘁ : C) _ (twistedPairing θ D.T) D.T D.T F =
        loopLeft θ F := fun F => by
    simp only [Pivotal.leftPartialTrace, loopLeft, ← coevaluationTwisted_eq_pairing hθ]
  have hval : loopLeft θ (datumCoupon D false E ≫ datumCoupon D true 0) =
      (((D.phi ^ 2)⁻¹ : kˣ) : k) • 𝟙 D.T := by
    rw [datumCoupon_pillow, datumCoupon_zero, if_pos rfl]
    simpa [zpow_neg] using pillow_reversed D
  cases σ
  · refine ⟨0, E, fun x y _ => by simp [E], hasColouredPillow_of_partialTrace hθ _ _ ?_⟩
    rw [key]
    exact hval
  · refine ⟨E, 0, fun x y _ => by simp [E], hasColouredPillow_of_partialTrace hθ _ _ ?_⟩
    rw [key]
    exact hval

end FieldTheoryResults.Orbifold

end
