/-
Increments with small readings are absorbed by the linearisation of a glued equation.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Remainder
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Map

/-!
# Absorption for glued equations

Each strip absorbs the increments whose parameter and values are small, and the readings and the
gluing are bounded operators.  So a glued equation absorbs the increments whose parameter and
readings are small, whatever their norm.

## Main results

* `BorderedFloer.Strips.Gluing.exists_absorb_gluedMap`: the estimate.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

open Linear

variable {ι : Type*} [Fintype ι] {d : ℕ} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] {p : ℝ≥0∞} [Fact (1 ≤ p)] {r G : ι → ι → Transfer d}
  {a : ι → TR.LeadCoeff d Q} {b : ι → TR.ZeroCoeff d Q} {U : Set Q} {ρ R : ι → ℝ}

set_option maxSynthPendingDepth 3 in
/-- **Absorption by a glued equation.**  Near a point of the domain an increment with small
parameter and small readings changes the glued equation by the derivative at that point up to a
small multiple of its norm. -/
theorem exists_absorb_gluedMap (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j)) (hU : IsOpen U)
    {z₀ : Q × (ι → TR.StripSections d p)} (hz₀ : z₀ ∈ gluedDomain r U ρ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ m > 0, ∀ᶠ z in 𝓝 z₀, ∀ e : Q × (ι → TR.StripSections d p), ‖e.1‖ ≤ m →
      (∀ j x, ‖CR.rep (combine r p e.2 j) x‖ ≤ m) →
      ‖Strips.gluedMap r G a b (z + e) - Strips.gluedMap r G a b z -
          fderiv ℝ (Strips.gluedMap r G a b) z₀ e‖ ≤ κ * ‖e‖ := by
  -- a bound for the readings and the gluing
  set L : ℝ := ‖combineValue (d := d) G p‖ * (1 + ∑ j, ‖readAt (p := p) (Q := Q) r j‖)
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => norm_nonneg _))
  obtain ⟨ε, hε, hεL⟩ : ∃ ε > 0, L * ε ≤ κ := ⟨κ / (L + 1), by positivity, by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hκ.le]⟩
  choose m hm hev using fun j => exists_absorb_stripMap hp hp' (h j) (hz₀.2 j) hε
  obtain ⟨m₀, hm₀, hm₀j⟩ : ∃ m₀ > 0, ∀ j, m₀ ≤ m j := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, hι.elim⟩
    · obtain ⟨j₀, -, hj₀⟩ := Finset.univ.exists_min_image m Finset.univ_nonempty
      exact ⟨m j₀, hm j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
  refine ⟨m₀, hm₀, ?_⟩
  filter_upwards [eventually_all.2 fun j =>
    ((readAt (p := p) (Q := Q) r j).continuous.tendsto z₀).eventually (hev j)] with z hz e he₁ he₂
  rw [fderiv_gluedMap hp hp' h hU hz₀]
  simp only [Strips.gluedMap, ← map_sub]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (?_ : _ ≤ ε * ((1 + ∑ j, ‖readAt (p := p) (Q := Q) r j‖) * ‖e‖)) (norm_nonneg _)) ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    simp only [Pi.sub_apply, map_add]
    refine (hz j (readAt r j e) (he₁.trans (hm₀j j)) fun x => (he₂ j x).trans (hm₀j j)).trans ?_
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_) hε.le
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (Finset.single_le_sum (f := fun j => ‖readAt (p := p) (Q := Q) r j‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ j)).trans (by linarith)
  · calc ‖combineValue (d := d) G p‖ * (ε * ((1 + ∑ j, ‖readAt (p := p) (Q := Q) r j‖) * ‖e‖))
        = L * ε * ‖e‖ := by ring
      _ ≤ κ * ‖e‖ := mul_le_mul_of_nonneg_right hεL (norm_nonneg _)

end BorderedFloer.Strips.Gluing
