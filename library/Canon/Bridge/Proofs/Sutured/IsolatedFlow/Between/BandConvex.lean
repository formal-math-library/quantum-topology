/-
A curve between the edges with both ends in the band about the sheet stays in it.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Increase
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.SlabZero

/-!
# The band about the sheet is convex along orbits

At the edges of the band of slopes `|τ| ≤ 4` the slope increases along the field between the
edges.  So a curve that does not turn, one with positive real part of `φ` once it is next to the
sheet, does not come back into the band after it has left it.

## Main results

* `Canon.Sutured.BetweenData.segment_mem_band`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h s : N → ℝ} {φ : N → ℂ}

/-- A point of the right half circle is in the band exactly when its slope is at most four. -/
theorem abs_slope_le_four_iff {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ = 1) (hre : -1 < w.re) :
    |SlabAngle.slope r w| ≤ 4 ↔ Real.cos (slabAngle r 4) ≤ w.re := by
  have hcirc : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
  have hpos : 0 < r * (1 + w.re) := mul_pos hr (by linarith)
  rw [SlabAngle.slope, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, slabAngle, Real.cos_two_mul,
    Real.cos_sq_arctan, sub_le_iff_le_add, mul_one_div, div_le_iff₀ (by positivity)]
  constructor <;> intro h1
  · have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith

variable [IsManifold (𝓡 3) ∞ N] (B : BetweenData h s φ)

namespace BetweenData

/-- At the edges of the band the slope increases along the field between the edges. -/
theorem rateAlong_slope_edge_pos {r : ℝ} (hr : 0 < r) {Z : N → EuclideanSpace ℝ (Fin 3)} {x : N}
    (hx : 0 ≤ h x) (hz : B.zone ≤ (φ x).re) (hZ : Z x = B.field r x)
    (h4 : |SlabAngle.slope r (φ x)| = 4) :
    0 < rateAlong Z (fun y => SlabAngle.slope r (φ y)) x := by
  have h2 : 1 / 2 ≤ (φ x).re := B.zone_mem.1.le.trans hz
  have ht : turnRate Z φ x = (1 + (φ x).re) / 4 := by
    have e : turnRate Z φ x = turnRate (B.field r) φ x := by simp only [turnRate, rateAlong, hZ]
    rw [e, B.turn_field, B.turn_base x hx hz, B.turn_across x hx hz,
      SlabAngle.speedShift_inner h2 h4.le, SlabProfile.speed_of_four_le h4.ge,
      SlabProfile.slowing_of_four_le h4.ge]
    ring
  rw [B.rateAlong_slope Z hr.ne' hx (by linarith), ht]
  positivity

include B in
/-- A curve of such a field in the right half plane has the slope with its rate as derivative. -/
private theorem hasDerivWithinAt_slope_comp {r : ℝ} (hr : 0 < r)
    {Z : N → EuclideanSpace ℝ (Fin 3)} {c : ℝ → N} {S : Set ℝ}
    (hc : IsMIntegralCurveOn (I := 𝓡 3) c (fun y => Z y) S) {u : ℝ} (hu : u ∈ S)
    (hre : -1 < (φ (c u)).re) :
    HasDerivWithinAt (fun v => SlabAngle.slope r (φ (c v)))
      (rateAlong Z (fun y => SlabAngle.slope r (φ y)) (c u)) S u := by
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => SlabAngle.slope r (φ y)) (c u) :=
    MDifferentiableAt.comp (c u) ((SlabAngle.contDiffAt_slope hr.ne'
      hre.ne').differentiableAt (by simp)).mdifferentiableAt
      (B.contMDiff_map.mdifferentiable (by simp) (c u))
  have h1 := hf.hasMFDerivAt.comp_hasMFDerivWithinAt u (hc u hu)
  rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at h1
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => SlabAngle.slope r (φ y)) (c u)
  have h2 : HasFDerivWithinAt (fun v => SlabAngle.slope r (φ (c v)))
      (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (c u)))) S u := h1
  exact h2.hasDerivWithinAt.congr_deriv (congrArg L (one_smul ℝ (Z (c u))))

variable {ε r : ℝ} (hr : 0 < r) (hzone : B.zone ≤ Real.cos (slabAngle r 4))
  {Z : N → EuclideanSpace ℝ (Fin 3)}
  (hZ : ∀ x, 0 ≤ h x → Real.cos (slabAngle r 4) ≤ (φ x).re → Z x = B.field r x)
  (hturn : ∀ (c : ℝ → N) (a b : ℝ), (∀ t ∈ Icc a b, c t ∈ B.between ε) →
    IsMIntegralCurveOn (I := 𝓡 3) c (fun y => Z y) (Icc a b) →
    ∀ u ∈ Icc a b, B.zone ≤ (φ (c u)).re → ∀ t ∈ Icc a b, 0 < (φ (c t)).re)

include hr hzone hZ in
/-- An edge of the band is crossed upwards only: a slope of `±4` that is reached stays so. -/
theorem le_slope_of_le {c : ℝ → N} {a b : ℝ} (hin : ∀ t ∈ Icc a b, c t ∈ B.between ε)
    (hc : IsMIntegralCurveOn (I := 𝓡 3) c (fun y => Z y) (Icc a b))
    (hre : ∀ t ∈ Icc a b, -1 < (φ (c t)).re) {k : ℝ} (hk : |k| = 4)
    (ha : k ≤ SlabAngle.slope r (φ (c a))) :
    ∀ t ∈ Icc a b, k ≤ SlabAngle.slope r (φ (c t)) := by
  intro t ht
  have hd := fun u (hu : u ∈ Icc a b) => B.hasDerivWithinAt_slope_comp hr hc hu (hre u hu)
  refine neg_le_neg_iff.1 (image_le_of_deriv_right_lt_deriv_boundary'
    (f := fun u => -SlabAngle.slope r (φ (c u)))
    (f' := fun u => -rateAlong Z (fun y => SlabAngle.slope r (φ y)) (c u))
    (B := fun _ => -k) (B' := fun _ => 0)
    (fun u hu => (hd u hu).neg.continuousWithinAt)
    (fun u hu => (hd u (Ico_subset_Icc_self hu)).neg.mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)) (neg_le_neg ha) continuousOn_const
    (fun u _ => hasDerivWithinAt_const u _ _) (fun u hu e => ?_) ht)
  have hu' := Ico_subset_Icc_self hu
  have h4 : |SlabAngle.slope r (φ (c u))| = 4 := by rw [neg_inj.1 e, hk]
  have hK := (abs_slope_le_four_iff hr (B.norm_eq_one (c u) (hin u hu').1).self_of_nhds
    (hre u hu')).1 h4.le
  exact neg_lt_zero.2 (B.rateAlong_slope_edge_pos hr (hin u hu').1 (hzone.trans hK)
    (hZ _ (hin u hu').1 hK) h4)

include hr hzone hZ hturn

/-- **The band is convex along curves without turn.**  A curve between the edges of a field that
is the one between the edges in the band and has no turn, with both ends in the band, stays in
it. -/
theorem segment_mem_band {c : ℝ → N} {a b : ℝ} (hin : ∀ t ∈ Icc a b, c t ∈ B.between ε)
    (hc : IsMIntegralCurveOn (I := 𝓡 3) c (fun y => Z y) (Icc a b))
    (ha : Real.cos (slabAngle r 4) ≤ (φ (c a)).re)
    (hb : Real.cos (slabAngle r 4) ≤ (φ (c b)).re) :
    ∀ t ∈ Icc a b, Real.cos (slabAngle r 4) ≤ (φ (c t)).re := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hpos := hturn c a b hin hc a (left_mem_Icc.2 hab) (hzone.trans ha)
  have hre : ∀ u ∈ Icc a b, -1 < (φ (c u)).re := fun u hu => by linarith [hpos u hu]
  have hiff : ∀ u ∈ Icc a b, |SlabAngle.slope r (φ (c u))| ≤ 4 ↔
      Real.cos (slabAngle r 4) ≤ (φ (c u)).re := fun u hu =>
    abs_slope_le_four_iff hr (B.norm_eq_one (c u) (hin u hu).1).self_of_nhds (hre u hu)
  refine (hiff t ht).1 (abs_le.2 ⟨B.le_slope_of_le hr hzone hZ hin hc hre (by norm_num)
    (abs_le.1 ((hiff a (left_mem_Icc.2 hab)).2 ha)).1 t ht, ?_⟩)
  set σ : ℝ → ℝ := fun u => SlabAngle.slope r (φ (c u))
  set σ' : ℝ → ℝ := fun u => rateAlong Z (fun y => SlabAngle.slope r (φ y)) (c u)
  have hd : ∀ u ∈ Icc a b, HasDerivWithinAt σ (σ' u) (Icc a b) u := fun u hu =>
    B.hasDerivWithinAt_slope_comp hr hc hu (hre u hu)
  have hg : ∀ w ∈ Icc (-b) (-a), HasDerivWithinAt (fun w => σ (-w)) (-σ' (-w))
      (Icc (-b) (-a)) w := fun w hw =>
    ((hd (-w) ⟨le_neg.1 hw.2, neg_le.1 hw.1⟩).comp w (hasDerivAt_neg w).hasDerivWithinAt
      fun v hv => ⟨le_neg.1 hv.2, neg_le.1 hv.1⟩).congr_deriv (by ring)
  have h1 := image_le_of_deriv_right_lt_deriv_boundary' (f := fun w => σ (-w))
    (f' := fun w => -σ' (-w)) (B := fun _ => (4 : ℝ)) (B' := fun _ => 0)
    (fun w hw => (hg w hw).continuousWithinAt)
    (fun w hw => (hg w (Ico_subset_Icc_self hw)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hw))
    (by simpa using (abs_le.1 ((hiff b (right_mem_Icc.2 hab)).2 hb)).2) continuousOn_const
    (fun w _ => hasDerivWithinAt_const w _ _)
    (fun w hw e => neg_lt_zero.2 ?_)
    (show -t ∈ Icc (-b) (-a) from ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩)
  · simpa using h1
  · have hw' : -w ∈ Icc a b := ⟨le_neg.1 hw.2.le, neg_le.1 hw.1⟩
    have h4 : |σ (-w)| = 4 := by rw [e]; norm_num
    exact B.rateAlong_slope_edge_pos hr (hin _ hw').1 (hzone.trans ((hiff _ hw').1 h4.le))
      (hZ _ (hin _ hw').1 ((hiff _ hw').1 h4.le)) h4

end BetweenData

end Canon.Sutured

end
