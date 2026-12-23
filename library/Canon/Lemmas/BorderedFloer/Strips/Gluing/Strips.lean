/-
The neck made of strips.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Neck
import Canon.Lemmas.BorderedFloer.Strips.Gluing.SystemEnd
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedCutoffs
import Canon.Lemmas.FloerAnalysis.TR.LinearisedFredholm

/-!
# The neck of strips

Finitely many strips, one for each point of the middle generator, make a neck, on sections and on
`L^p`: cut-offs of the time commute with translations up to moving them.  The jet of a cut off
section is the cut off jet, so a first order operator commutes with a cut-off up to its slope.

## Main definitions

* `BorderedFloer.Strips.Gluing.piIsometry`: one isometry on every strip.

## Main results

* `BorderedFloer.Strips.Gluing.isNeck_neckMul`, `isNeck_neckValueMul`: the necks.
* `BorderedFloer.Strips.Gluing.jet_neckMul`, `jetOp_cut_sub`: cut off jets under an operator.
-/

open scoped ENNReal Topology
open MeasureTheory Set FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

/-- An isometry applied on each strip. -/
def piIsometry (γ : Type*) [Fintype γ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E ≃ₗᵢ[ℝ] E) : (γ → E) ≃ₗᵢ[ℝ] (γ → E) where
  toLinearEquiv := LinearEquiv.piCongrRight fun _ => S.toLinearEquiv
  norm_map' w := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => ?_)
    · exact (S.norm_map (w m)).trans_le (norm_le_pi_norm w m)
    · exact (S.norm_map (w m)).symm.trans_le
        (norm_le_pi_norm ((LinearEquiv.piCongrRight fun _ : γ => S.toLinearEquiv) w) m)

@[simp]
theorem piIsometry_apply {γ : Type*} [Fintype γ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : E ≃ₗᵢ[ℝ] E) (w : γ → E) (m : γ) : piIsometry γ S w m = S (w m) :=
  rfl

theorem timeTranslate_neg_cancel (c : ℝ) (a : slowFunctions) :
    timeTranslate c (timeTranslate (-c) a) = a := by
  refine Subtype.ext (funext fun t => ?_)
  rw [coe_timeTranslate, coe_timeTranslate, add_neg_cancel_right]

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : Type*} [Fintype γ]

/-- The neck of sections. -/
theorem isNeck_neckMul {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) :
    IsNeck (W := γ → TR.StripSections d p) (neckMul γ hW)
      (fun c => piIsometry γ (hW.shiftEquiv c)) where
  cut_shift c a w := funext fun m => by
    simp only [neckMul, piMul_apply, piIsometry_apply]
    show jetMul hW a (hW.shift c (w m)) = hW.shift c _
    rw [shift_jetMul hW c, timeTranslate_neg_cancel]
  norm_cut_le a _ h₁ h₂ := norm_piMul_le (norm_jetMul_le hW a h₁ h₂)

/-- The neck of classes in `L^p`. -/
theorem isNeck_neckValueMul :
    IsNeck (W := γ → Lp (Fin d → ℂ) p (volume.restrict strip)) (neckValueMul d p γ)
      (fun c => piIsometry γ
        (GLUA.translationEquiv GLUA.isTimeInvariant_strip c (Fin d → ℂ))) where
  cut_shift c a w := funext fun m => by
    have := translation_timeMul (hμ := GLUA.isTimeInvariant_strip) (p := p) (V := Fin d → ℂ) c
      (timeTranslate (-c) a) (w m)
    rw [timeTranslate_neg_cancel] at this
    exact this.symm
  norm_cut_le a D h₁ h₂ :=
    (norm_piMul_le (norm_timeMul_le a h₁)).trans (le_add_of_nonneg_right
      ((abs_nonneg _).trans (h₂ 0)))

omit [Fintype γ] in
/-- The jet of a cut off section of the neck. -/
theorem jet_neckMul {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) (a : slowFunctions)
    (w : γ → TR.StripSections d p) (m : γ) :
    ⇑(CR.jet (neckMul γ hW a w m)) =ᵐ[volume.restrict strip]
      fun x => GLUA.cutField (a : ℝ → ℝ) x (CR.jet (w m) x) := by
  rw [neckMul, piMul_apply]
  exact coeFn_jetMul hW a (w m)

/-- A cut off jet under the operator of the coefficients `J`, `A`. -/
theorem jetOp_cut_sub (J A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (u v : ℝ)
    (a b c : Fin d → ℂ) :
    u • b + J (u • c + v • a) + A (u • a) - u • (b + J c + A a) = v • J a := by
  simp only [map_add, map_smul, smul_add]
  abel

end BorderedFloer.Strips.Gluing
