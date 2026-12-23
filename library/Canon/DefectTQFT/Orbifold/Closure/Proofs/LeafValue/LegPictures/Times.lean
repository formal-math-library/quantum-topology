/-
The times of the picture of two layers.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.CoreBounds
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes

/-!
# The times of two layers along a band

On a sheet the time over the flat part is a function of the height alone, rising to one half at
the upper end.  The levels and widths of the picture of two layers are chosen among these times,
and the legs towards the ends are slowed down so that they stop short of them.

## Main definitions

* `FurtherProofs.Orbifold.heightTime`: the distance of the time from one half at a height.

## Main results

* `FurtherProofs.Orbifold.strictMonoOn_heightTime`: it rises with the height.
* `FurtherProofs.Orbifold.exists_slowed`: a slower parameter.
-/

open Set Filter Function Topology FieldTheoryResults.Orbifold
open BordismB (collarProfile collarProfileInv)
open Canon.HandlebodyProfile (edge edge_pos)
open Canon.StandardSurface (sign)
open RibbonGraphB (outward)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ} {μ : ℝ} {cl : ℝ → ℝ}

/-- **The distance from the middle time** of a flat point of a height. -/
def heightTime (cl : ℝ → ℝ) (h : ℝ) : ℝ :=
  √(edge - cl h) / (2 * √edge)

theorem heightTime_nonneg (cl : ℝ → ℝ) (h : ℝ) : 0 ≤ heightTime cl h :=
  div_nonneg (Real.sqrt_nonneg _) (by positivity)

/-- On a sheet the signed distance of such a time is the distance. -/
theorem sheetTime_flat (c : Bool) (h : ℝ) :
    sheetTime c (1 / 2 + sign c * √(edge - cl h) / (2 * √edge)) = heightTime cl h ∧
      |1 / 2 + sign c * √(edge - cl h) / (2 * √edge) - 1 / 2| = heightTime cl h := by
  have h0 := heightTime_nonneg cl h
  cases c <;>
    simp [sheetTime, heightTime, outward, sign, abs_of_nonneg (Real.sqrt_nonneg _), neg_div,
      abs_neg, abs_div, abs_of_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg edge))]

/-- The distance rises with the height. -/
theorem strictMonoOn_heightTime (hc : IsBandLevel g μ cl) :
    StrictMonoOn (heightTime cl) (Icc 0 1) := fun h hh h' hh' hlt =>
  div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (sub_pos.2 (hc.lt_edge hh)).le
    (by linarith [hc.strictAntiOn hh hh' hlt])) (by positivity [edge_pos])

/-- It ends at one half. -/
theorem heightTime_one (hc : IsBandLevel g μ cl) : heightTime cl 1 = 1 / 2 := by
  have : (√edge : ℝ) ≠ 0 := (Real.sqrt_pos.2 edge_pos).ne'
  rw [heightTime, hc.one, sub_zero]
  field_simp

theorem heightTime_lt_half (hc : IsBandLevel g μ cl) {h : ℝ} (hh : h ∈ Ico (0 : ℝ) 1) :
    heightTime cl h < 1 / 2 :=
  heightTime_one hc ▸ strictMonoOn_heightTime hc (Ico_subset_Icc_self hh)
    (right_mem_Icc.2 zero_le_one) hh.2

/-- A lifted level is farther from the middle time. -/
theorem heightTime_le_lifted {μ₀ : ℝ} {cl₀ : ℝ → ℝ} (hc₀ : IsBandLevel g μ₀ cl₀) {e h : ℝ}
    (he : 0 ≤ e) (he₁ : e ≤ 1) (hh : h ∈ Ioc (1 / 2 : ℝ) 1)
    (hcl : cl h = cl₀ (1 - collarProfile (e * collarProfileInv (1 - h)))) :
    heightTime cl₀ h ≤ heightTime cl h := by
  have h0 : 0 ≤ collarProfileInv (1 - h) :=
    BordismB.collarProfileInv_nonneg (by linarith [hh.2]) (by linarith [hh.1])
  have hprof : collarProfile (e * collarProfileInv (1 - h)) ≤ 1 - h := by
    have key : collarProfile (e * collarProfileInv (1 - h)) ≤
        collarProfile (collarProfileInv (1 - h)) := by
      rw [collarProfile, collarProfile,
        div_le_div_iff₀ (by linarith [mul_nonneg he h0]) (by linarith)]
      linarith [mul_le_of_le_one_left h0 he₁]
    rwa [BordismB.collarProfile_collarProfileInv (show 1 - h < 1 / 2 by linarith [hh.1])] at key
  have hnn := BordismB.collarProfile_nonneg (mul_nonneg he h0)
  have hle : h ≤ 1 - collarProfile (e * collarProfileInv (1 - h)) := by linarith
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by positivity)
  have hcl' := hc₀.strictAntiOn.antitoneOn (a := h) ⟨by linarith [hh.1], hh.2⟩
    (b := 1 - collarProfile (e * collarProfileInv (1 - h)))
    ⟨by linarith [hh.1], by linarith⟩ hle
  linarith

/-- **A slower parameter**: the identity up to a place short of one, and ending short of one but
as near to it as wanted. -/
theorem exists_slowed {a t₁ : ℝ} (ha : a < 1) (ht₁ : t₁ < 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t ≤ a, φ t = t) ∧ (∀ t, φ t ≤ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv φ t) ∧ φ 1 ∈ Ioo t₁ 1 := by
  have hk : ContDiff ℝ ∞ fun t => expNegInvGlue (t - a) :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hk.continuous_deriv (by simp)).continuousOn (s := Icc (0 : ℝ) 1)
  have hpos : 0 < expNegInvGlue (1 - a) := expNegInvGlue.pos_of_pos (sub_pos.2 ha)
  obtain ⟨b, ⟨hb, hbM⟩, hbt⟩ := Filter.nonempty_of_mem (inter_mem
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (|M| + 1) by positivity))
    (Ioo_mem_nhdsGT (div_pos (sub_pos.2 ht₁) hpos)))
  refine ⟨fun t => t - b * expNegInvGlue (t - a), contDiff_id.sub (contDiff_const.mul hk),
    fun t ht => by simp [expNegInvGlue.zero_of_nonpos (show t - a ≤ 0 by linarith)],
    fun t => sub_le_self _ (mul_nonneg hb.le (expNegInvGlue.nonneg _)), fun t ht => ?_, ?_, ?_⟩
  · have hd := ((hasDerivAt_id t).sub
      (((hk.differentiable (by simp) t).hasDerivAt).const_mul b)).deriv
    rw [show (fun t => t - b * expNegInvGlue (t - a)) =
      id - fun t => b * expNegInvGlue (t - a) from rfl, hd]
    have hl := (le_abs_self _).trans ((hM t ht).trans (le_abs_self M))
    have h1 : b * (|M| + 1) < 1 := (lt_div_iff₀ (by positivity)).1 hbM
    nlinarith [abs_nonneg M]
  · have := (lt_div_iff₀ hpos).1 hbt.2
    simp only
    linarith
  · simp only
    linarith [mul_pos hb hpos]

end FurtherProofs.Orbifold

end
