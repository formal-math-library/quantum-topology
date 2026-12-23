import Canon.Lemmas.AdditionalLemmas.NormalDiscs.UnitNormal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extending a germ along an axis

A map of `ℝ⁴` near a point of the first coordinate axis is straight if it keeps the axis and the
plane of the first two coordinates, fixes the third unit vector along the axis, and is regular.  Its
germ extends to a map that is straight along the whole axis and, away from the given point, changes
the last three coordinates by signs only.

## Main results

* `AdditionalLemmas.exists_contDiff_deriv_ne_zero`: the case of a function on the line.
* `AdditionalLemmas.IsStraightAt.exists_extension`: the extension.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

open NormalDiscs (E₄)

/-- A germ of a function on the line with nonzero derivative extends to a function whose derivative
has no zero. -/
theorem exists_contDiff_deriv_ne_zero {φ : ℝ → ℝ} {u₀ : ℝ}
    (hφ : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ φ u) (hd : deriv φ u₀ ≠ 0) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ u, deriv k u ≠ 0) ∧ k =ᶠ[𝓝 u₀] φ := by
  have h1 : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ (deriv φ) u := hφ.mono fun u hu =>
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h2 : ∀ᶠ u in 𝓝 u₀, 0 < deriv φ u * deriv φ u₀ :=
    (h1.self_of_nhds.continuousAt.mul_const _).eventually
      (lt_mem_nhds (mul_self_pos.2 hd))
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (hφ.and (h1.and h2))
  let θ : ContDiffBump u₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
  let g (u : ℝ) : ℝ := θ u * deriv φ u + (1 - θ u) * deriv φ u₀
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun u => ?_
    by_cases hu : u ∈ ball u₀ r
    · exact (θ.contDiffAt.mul (h3 u hu).2.1).add
        ((contDiffAt_const.sub θ.contDiffAt).mul contDiffAt_const)
    · refine (contDiffAt_const (c := deriv φ u₀)).congr_of_eventuallyEq ?_
      have hu' : u ∈ (closedBall u₀ (r / 2))ᶜ := fun h =>
        hu (closedBall_subset_ball (by linarith) h)
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hu'] with v hv
      have : θ v = 0 := θ.zero_of_le_dist (le_of_not_ge hv)
      simp [g, this]
  have hg0 (u : ℝ) : 0 < g u * deriv φ u₀ := by
    have h4 : g u * deriv φ u₀ =
        θ u * (deriv φ u * deriv φ u₀) + (1 - θ u) * (deriv φ u₀ * deriv φ u₀) := by ring
    have h5 := mul_self_pos.2 hd
    rw [h4]
    by_cases hu : u ∈ ball u₀ r
    · have h6 := (h3 u hu).2.2
      rcases θ.nonneg.eq_or_lt with h7 | h7
      · rw [← h7]
        linarith
      · have := θ.le_one (x := u)
        nlinarith [mul_pos h7 h6, mul_nonneg (sub_nonneg.2 this) h5.le]
    · have : θ u = 0 := θ.zero_of_le_dist (by
        have : r ≤ dist u u₀ := not_lt.1 hu
        show r / 2 ≤ _
        linarith)
      rw [this]
      linarith
  have hk (u : ℝ) : HasDerivAt (fun u => φ u₀ + ∫ x in u₀..u, g x) (g u) u :=
    ((hg.continuous.integral_hasStrictDerivAt u₀ u).hasDerivAt).const_add _
  have hk' : deriv (fun u => φ u₀ + ∫ x in u₀..u, g x) = g := funext fun u => (hk u).deriv
  refine ⟨fun u => φ u₀ + ∫ x in u₀..u, g x, contDiff_infty_iff_deriv.2
    ⟨fun u => (hk u).differentiableAt, hk'.symm ▸ hg⟩, fun u h => ?_, ?_⟩
  · rw [hk'] at h
    simpa [h] using hg0 u
  · filter_upwards [ball_mem_nhds u₀ (show 0 < r / 3 by positivity)] with u hu
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball u₀ (r / 3)).isPreconnected
      (fun v _ => (hk v).differentiableAt.differentiableWithinAt)
      (fun v hv => ((h3 v (ball_subset_ball (by linarith) hv)).1.differentiableAt
        (by simp)).differentiableWithinAt) (fun v hv => ?_) (mem_ball_self (by positivity))
      (by simp) hu
    rw [hk']
    have : θ v = 1 := θ.one_of_mem_closedBall (ball_subset_closedBall hv)
    simp [g, this]

/-- The coordinates as linear functions. -/
abbrev pr (i : Fin (3 + 1)) : E₄ →L[ℝ] ℝ := EuclideanSpace.proj i

/-- A point of the first coordinate axis. -/
def axisPoint (u : ℝ) : E₄ := EuclideanSpace.single 0 u

/-- The axis as a multiple of the first unit vector. -/
theorem axisPoint_eq : axisPoint = fun u : ℝ => u • (EuclideanSpace.single 0 1 : E₄) := by
  funext u
  ext i
  simp [axisPoint]

/-- The velocity of the axis. -/
theorem hasDerivAt_axisPoint (u : ℝ) : HasDerivAt axisPoint (EuclideanSpace.single 0 1) u := by
  rw [axisPoint_eq]
  simpa using (hasDerivAt_id u).smul_const (EuclideanSpace.single 0 1 : E₄)

/-- The axis is smooth. -/
theorem contDiff_axisPoint : ContDiff ℝ ∞ axisPoint := by
  rw [axisPoint_eq]
  exact contDiff_id.smul contDiff_const

/-- A map of `ℝ⁴` near a point of the first coordinate axis that carries the axis and the plane of
the first two coordinates into themselves, fixes the third unit vector along the axis and is regular
at the point. -/
structure IsStraightAt (F : E₄ → E₄) (u : ℝ) : Prop where
  contDiffAt : ∀ᶠ y in 𝓝 (axisPoint u), ContDiffAt ℝ ∞ F y
  plane : ∀ᶠ y in 𝓝 (axisPoint u), y 2 = 0 → y 3 = 0 → F y 2 = 0 ∧ F y 3 = 0
  axis : ∀ᶠ v in 𝓝 u, F (axisPoint v) 1 = 0
  fderiv_single : ∀ᶠ v in 𝓝 u, fderiv ℝ F (axisPoint v) (EuclideanSpace.single 2 1) =
    EuclideanSpace.single 2 1
  injective : Function.Injective (fderiv ℝ F (axisPoint u))

/-- The derivative of a function that vanishes at a point, times a function of the first coordinate.
The function need not be differentiable where the factor vanishes. -/
theorem hasFDerivAt_cutoff {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {f : E₄ → ℝ} {c : E₄ →L[ℝ] ℝ}
    {q : E₄} (h : f q = 0 ∧ HasFDerivAt f c q ∨ ∀ᶠ v in 𝓝 (q 0), θ v = 0) :
    HasFDerivAt (fun y => θ (y 0) * f y) (θ (q 0) • c) q := by
  have h0 : HasFDerivAt (fun y : E₄ => θ (y 0)) (deriv θ (q 0) • pr 0) q :=
    ((hθ.differentiable (by simp) (q 0)).hasDerivAt).comp_hasFDerivAt q (pr 0).hasFDerivAt
  rcases h with ⟨hf, h⟩ | h
  · have h1 := h0.fun_mul h
    rw [hf, zero_smul, add_zero] at h1
    exact h1
  · have h1 : θ (q 0) = 0 := h.self_of_nhds
    rw [h1, zero_smul]
    refine (hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq ?_
    have h2 : Tendsto (fun y : E₄ => y 0) (𝓝 q) (𝓝 (q 0)) := (pr 0).continuous.continuousAt
    filter_upwards [h2.eventually h] with y hy
    rw [hy, zero_mul]

/-- Every vector of `ℝ⁴` in coordinates. -/
theorem eq_sum_single (v : E₄) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 + v 3 • EuclideanSpace.single 3 1 := by
  ext i
  fin_cases i <;> simp

/-- A component that vanishes along a line has derivative zero along it. -/
theorem fderiv_apply_eq_zero {F : E₄ → E₄} {q e : E₄} {i : Fin (3 + 1)}
    (hF : DifferentiableAt ℝ F q) (h : ∀ᶠ s in 𝓝 (0 : ℝ), F (q + s • e) i = 0) :
    fderiv ℝ F q e i = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => q + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
  have h2 : HasFDerivAt F (fderiv ℝ F q) (q + (0 : ℝ) • e) := by
    simpa using hF.hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => F (q + s • e) i) (fderiv ℝ F q e i) 0 :=
    ((pr i).hasFDerivAt.comp_hasDerivAt 0 (h2.comp_hasDerivAt 0 h1))
  exact h3.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h)

section Regular

variable {F : E₄ → E₄} {u : ℝ}

/-- Such a map is differentiable at the point. -/
theorem IsStraightAt.differentiableAt (h : IsStraightAt F u) : DifferentiableAt ℝ F (axisPoint u) :=
  h.contDiffAt.self_of_nhds.differentiableAt (by simp)

/-- Moving along the axis. -/
theorem axisPoint_add_smul (u s : ℝ) :
    axisPoint u + s • EuclideanSpace.single 0 1 = axisPoint (u + s) := by
  ext i
  fin_cases i <;> simp [axisPoint]

/-- The differential at a point of the axis is triangular. -/
theorem fderiv_apply_of_straight (hF : DifferentiableAt ℝ F (axisPoint u))
    (hp : ∀ᶠ y in 𝓝 (axisPoint u), y 2 = 0 → y 3 = 0 → F y 2 = 0 ∧ F y 3 = 0)
    (ha : ∀ᶠ v in 𝓝 u, F (axisPoint v) 1 = 0)
    (hn : fderiv ℝ F (axisPoint u) (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1)
    (v : E₄) :
    fderiv ℝ F (axisPoint u) v 3 =
        v 3 * fderiv ℝ F (axisPoint u) (EuclideanSpace.single 3 1) 3 ∧
      fderiv ℝ F (axisPoint u) v 2 =
        v 2 + v 3 * fderiv ℝ F (axisPoint u) (EuclideanSpace.single 3 1) 2 ∧
      fderiv ℝ F (axisPoint u) v 1 =
        v 1 * fderiv ℝ F (axisPoint u) (EuclideanSpace.single 1 1) 1 +
          v 3 * fderiv ℝ F (axisPoint u) (EuclideanSpace.single 3 1) 1 ∧
      fderiv ℝ F (axisPoint u) v 0 =
        v 0 * fderiv ℝ F (axisPoint u) (EuclideanSpace.single 0 1) 0 +
          v 1 * fderiv ℝ F (axisPoint u) (EuclideanSpace.single 1 1) 0 +
          v 3 * fderiv ℝ F (axisPoint u) (EuclideanSpace.single 3 1) 0 := by
  have hl (e : E₄) : Tendsto (fun s : ℝ => axisPoint u + s • e) (𝓝 0) (𝓝 (axisPoint u)) := by
    have : Continuous fun s : ℝ => axisPoint u + s • e := by fun_prop
    simpa using this.tendsto 0
  have h0 (e : E₄) (h2 : e 2 = 0) (h3 : e 3 = 0) :
      fderiv ℝ F (axisPoint u) e 2 = 0 ∧ fderiv ℝ F (axisPoint u) e 3 = 0 := by
    constructor <;> refine fderiv_apply_eq_zero hF ?_ <;>
      filter_upwards [(hl e).eventually hp] with s hs
    · exact (hs (by simp [axisPoint, h2]) (by simp [axisPoint, h3])).1
    · exact (hs (by simp [axisPoint, h2]) (by simp [axisPoint, h3])).2
  have h2 : fderiv ℝ F (axisPoint u) (EuclideanSpace.single 0 1) 1 = 0 := by
    refine fderiv_apply_eq_zero hF ?_
    have : Tendsto (fun s : ℝ => u + s) (𝓝 0) (𝓝 u) := by
      simpa using (continuous_const.add continuous_id).tendsto (0 : ℝ) (f := fun s : ℝ => u + s)
    filter_upwards [this.eventually ha] with s hs
    rwa [axisPoint_add_smul]
  have hv : fderiv ℝ F (axisPoint u) v =
      v 0 • fderiv ℝ F (axisPoint u) (EuclideanSpace.single 0 1) +
      v 1 • fderiv ℝ F (axisPoint u) (EuclideanSpace.single 1 1) + v 2 • EuclideanSpace.single 2 1 +
      v 3 • fderiv ℝ F (axisPoint u) (EuclideanSpace.single 3 1) := by
    conv_lhs => rw [eq_sum_single v]
    simp only [map_add, map_smul, hn]
  obtain ⟨h3, h4⟩ := h0 (EuclideanSpace.single 0 1) (by simp) (by simp)
  obtain ⟨h5, h6⟩ := h0 (EuclideanSpace.single 1 1) (by simp) (by simp)
  rw [hv]
  simp [h2, h3, h4, h5, h6]

end Regular

/-- The sign of a nonzero number. -/
theorem exists_sign {b : ℝ} (hb : b ≠ 0) : ∃ s : ℝ, s * s = 1 ∧ ∀ a, 0 < a * b → 0 < a * s := by
  rcases hb.lt_or_gt with h | h
  · exact ⟨-1, by norm_num, fun a ha => by nlinarith [neg_of_mul_pos_left ha h.le]⟩
  · exact ⟨1, by norm_num, fun a ha => by simpa using pos_of_mul_pos_left ha h.le⟩

/-- **Extending a germ along an axis.**  The germ of a straight map at a point of the axis extends
to a map that is straight along the axis and diagonal away from the point. -/
theorem IsStraightAt.exists_extension {F : E₄ → E₄} {u₀ : ℝ} (h : IsStraightAt F u₀) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (G : E₄ → E₄) (k : ℝ → ℝ) (s t : ℝ), G =ᶠ[𝓝 (axisPoint u₀)] F ∧ ContDiff ℝ ∞ k ∧
      (∀ u, deriv k u ≠ 0) ∧ s * s = 1 ∧ t * t = 1 ∧
      (∀ y, δ ≤ |y 0 - u₀| → G y = !₂[k (y 0), s * y 1, y 2, t * y 3]) ∧
      ∀ u, IsStraightAt G u := by
  let L (u : ℝ) : E₄ →L[ℝ] E₄ := fderiv ℝ F (axisPoint u)
  have hax : Continuous axisPoint := contDiff_axisPoint.continuous
  have hLc : ContinuousAt L u₀ :=
    ContinuousAt.comp (f := axisPoint) (g := fderiv ℝ F)
      (h.contDiffAt.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt hax.continuousAt
  have hLi (e : E₄) (i : Fin (3 + 1)) : ContinuousAt (fun u => L u e i) u₀ :=
    (pr i).continuous.continuousAt.comp (hLc.clm_apply continuousAt_const)
  -- the diagonal entries
  have hL₀ := fderiv_apply_of_straight h.differentiableAt h.plane h.axis
    h.fderiv_single.self_of_nhds
  have hsurj : Function.Surjective (L u₀) :=
    (LinearMap.injective_iff_surjective (f := (L u₀).toLinearMap)).1 h.injective
  have h3 : L u₀ (EuclideanSpace.single 3 1) 3 ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := hsurj (EuclideanSpace.single 3 1)
    have h1 : L u₀ v 3 = v 3 * L u₀ (EuclideanSpace.single 3 1) 3 := (hL₀ v).1
    rw [hv, h0] at h1
    simp at h1
  have h1 : L u₀ (EuclideanSpace.single 1 1) 1 ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := hsurj (EuclideanSpace.single 1 1)
    have h4 : L u₀ v 3 = v 3 * L u₀ (EuclideanSpace.single 3 1) 3 := (hL₀ v).1
    have h5 : L u₀ v 1 = v 1 * L u₀ (EuclideanSpace.single 1 1) 1 +
      v 3 * L u₀ (EuclideanSpace.single 3 1) 1 := (hL₀ v).2.2.1
    rw [hv] at h4 h5
    have h6 : v 3 = 0 := by simpa [h3] using h4.symm
    rw [h0, h6] at h5
    simp at h5
  have h0 : L u₀ (EuclideanSpace.single 0 1) 0 ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := hsurj (EuclideanSpace.single 0 1)
    have h4 : L u₀ v 3 = v 3 * L u₀ (EuclideanSpace.single 3 1) 3 := (hL₀ v).1
    have h5 : L u₀ v 1 = v 1 * L u₀ (EuclideanSpace.single 1 1) 1 +
      v 3 * L u₀ (EuclideanSpace.single 3 1) 1 := (hL₀ v).2.2.1
    have h7 : L u₀ v 0 = v 0 * L u₀ (EuclideanSpace.single 0 1) 0 +
      v 1 * L u₀ (EuclideanSpace.single 1 1) 0 +
      v 3 * L u₀ (EuclideanSpace.single 3 1) 0 := (hL₀ v).2.2.2
    rw [hv] at h4 h5 h7
    have h6 : v 3 = 0 := by simpa [h3] using h4.symm
    rw [h6] at h5 h7
    have h8 : v 1 = 0 := by simpa [h1] using h5.symm
    rw [h0, h8] at h7
    simp at h7
  -- the first component along the axis
  have hφ (u : ℝ) (hu : ContDiffAt ℝ ∞ F (axisPoint u)) :
      HasDerivAt (fun u => F (axisPoint u) 0) (L u (EuclideanSpace.single 0 1) 0) u :=
    (pr 0).hasFDerivAt.comp_hasDerivAt u
      ((hu.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_axisPoint u))
  obtain ⟨k, hk, hk', hkF⟩ := exists_contDiff_deriv_ne_zero (φ := fun u => F (axisPoint u) 0)
    (u₀ := u₀) (((hax.tendsto u₀).eventually h.contDiffAt).mono fun u hu => by
      exact (pr 0).contDiff.contDiffAt.comp u (hu.comp u contDiff_axisPoint.contDiffAt))
    (by rw [(hφ u₀ h.contDiffAt.self_of_nhds).deriv]; exact h0)
  obtain ⟨s, hs, hs'⟩ := exists_sign h1
  obtain ⟨t, ht, ht'⟩ := exists_sign h3
  -- the interval on which the two maps are mixed
  have hev : ∀ᶠ u in 𝓝 u₀, ((∀ᶠ y in 𝓝 (axisPoint u), ContDiffAt ℝ ∞ F y) ∧
      (∀ᶠ y in 𝓝 (axisPoint u), y 2 = 0 → y 3 = 0 → F y 2 = 0 ∧ F y 3 = 0) ∧
      (∀ᶠ v in 𝓝 u, F (axisPoint v) 1 = 0) ∧
      L u (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1) ∧
      0 < L u (EuclideanSpace.single 1 1) 1 * s ∧ 0 < L u (EuclideanSpace.single 3 1) 3 * t := by
    filter_upwards [(hax.tendsto u₀).eventually h.contDiffAt.eventually_nhds,
      (hax.tendsto u₀).eventually h.plane.eventually_nhds, h.axis.eventually_nhds, h.fderiv_single,
      ((hLi (EuclideanSpace.single 1 1) 1).mul_const _).eventually
        (lt_mem_nhds (mul_self_pos.2 h1)),
      ((hLi (EuclideanSpace.single 3 1) 3).mul_const _).eventually
        (lt_mem_nhds (mul_self_pos.2 h3))] with u e1 e2 e3 e4 e5 e6
    exact ⟨⟨e1, e2, e3, e4⟩, hs' _ e5, ht' _ e6⟩
  obtain ⟨r, hr, hgood⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and (ball_mem_nhds u₀ hδ))
  let θ : ContDiffBump u₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have hθ (u : ℝ) : u ∈ ball u₀ r ∨ ∀ᶠ v in 𝓝 u, θ v = 0 := by
    by_cases hu : u ∈ ball u₀ r
    · exact .inl hu
    · have hu' : u ∈ (closedBall u₀ (r / 2))ᶜ := fun h =>
        hu (closedBall_subset_ball (by linarith) h)
      exact .inr (mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds hu') fun v hv =>
        θ.zero_of_le_dist (le_of_not_ge hv))
  let G (y : E₄) : E₄ := !₂[k (y 0) + θ (y 0) * (F y 0 - F (axisPoint (y 0)) 0),
    s * y 1 + θ (y 0) * (F y 1 - s * y 1), y 2 + θ (y 0) * (F y 2 - y 2),
    t * y 3 + θ (y 0) * (F y 3 - t * y 3)]
  have hGb (y : E₄) (hy : θ (y 0) = 0) : G y = !₂[k (y 0), s * y 1, y 2, t * y 3] := by
    simp [G, hy]
  have h00 : Continuous fun y : E₄ => y 0 := (pr 0).continuous
  have hq0 (u : ℝ) : axisPoint u 0 = u := by simp [axisPoint]
  have hq (u : ℝ) : axisPoint u 1 = 0 ∧ axisPoint u 2 = 0 ∧ axisPoint u 3 = 0 := by simp [axisPoint]
  have h0t (u : ℝ) : Tendsto (fun y : E₄ => y 0) (𝓝 (axisPoint u)) (𝓝 u) := by
    simpa [hq0] using h00.tendsto (axisPoint u)
  have hbs : ContDiff ℝ ∞ fun y : E₄ => (!₂[k (y 0), s * y 1, y 2, t * y 3] : E₄) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact hk.comp (pr 0).contDiff
    · exact contDiff_const.mul (pr 1).contDiff
    · exact (pr 2).contDiff
    · exact contDiff_const.mul (pr 3).contDiff
  have hGs (u : ℝ) : ∀ᶠ y in 𝓝 (axisPoint u), ContDiffAt ℝ ∞ G y := by
    rcases hθ u with hu | hu
    · have h5 := (hgood u hu).1.1.1
      filter_upwards [h5, ((hax.tendsto u).comp (h0t u)).eventually h5] with y hy hy'
      have h6 (i : Fin (3 + 1)) : ContDiffAt ℝ ∞ (fun y => F y i) y :=
        (pr i).contDiff.contDiffAt.comp y hy
      have h7 : ContDiffAt ℝ ∞ (fun y : E₄ => F (axisPoint (y 0)) 0) y :=
        (pr 0).contDiff.contDiffAt.comp y
          (hy'.comp y (contDiff_axisPoint.comp (pr 0).contDiff).contDiffAt)
      have h8 : ContDiffAt ℝ ∞ (fun y : E₄ => θ (y 0)) y :=
        (θ.contDiff.comp (pr 0).contDiff).contDiffAt
      refine contDiffAt_piLp' 2 fun i => ?_
      fin_cases i
      · exact (hk.comp (pr 0).contDiff).contDiffAt.add (h8.mul ((h6 0).sub h7))
      · exact (contDiff_const.mul (pr 1).contDiff).contDiffAt.add
          (h8.mul ((h6 1).sub (contDiff_const.mul (pr 1).contDiff).contDiffAt))
      · exact (pr 2).contDiff.contDiffAt.add (h8.mul ((h6 2).sub (pr 2).contDiff.contDiffAt))
      · exact (contDiff_const.mul (pr 3).contDiff).contDiffAt.add
          (h8.mul ((h6 3).sub (contDiff_const.mul (pr 3).contDiff).contDiffAt))
    · filter_upwards [((h0t u).eventually hu).eventually_nhds] with y hy
      exact hbs.contDiffAt.congr_of_eventuallyEq (hy.mono hGb)
  have hGd (u : ℝ) (v : E₄) : fderiv ℝ G (axisPoint u) v =
      !₂[deriv k u * v 0 + θ u * (L u v 0 - L u (EuclideanSpace.single 0 1) 0 * v 0),
        s * v 1 + θ u * (L u v 1 - s * v 1), v 2 + θ u * (L u v 2 - v 2),
        t * v 3 + θ u * (L u v 3 - t * v 3)] := by
    have hGi (i : Fin (3 + 1)) : HasFDerivAt (fun y => G y i)
        ((pr i).comp (fderiv ℝ G (axisPoint u))) (axisPoint u) :=
      (pr i).hasFDerivAt.comp (axisPoint u)
        ((hGs u).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hc (f : E₄ → ℝ) (c : E₄ →L[ℝ] ℝ)
        (h : u ∈ ball u₀ r → f (axisPoint u) = 0 ∧ HasFDerivAt f c (axisPoint u)) :
        HasFDerivAt (fun y => θ (y 0) * f y) (θ u • c) (axisPoint u) := by
      have h5 := hasFDerivAt_cutoff θ.contDiff (f := f) (c := c) (q := axisPoint u)
        ((hθ u).imp h fun h => by rwa [hq0])
      rwa [hq0] at h5
    have hF (hu : u ∈ ball u₀ r) (i : Fin (3 + 1)) :
        HasFDerivAt (fun y => F y i) ((pr i).comp (L u)) (axisPoint u) :=
      (pr i).hasFDerivAt.comp (axisPoint u)
        ((hgood u hu).1.1.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hpl (hu : u ∈ ball u₀ r) : F (axisPoint u) 2 = 0 ∧ F (axisPoint u) 3 = 0 :=
      (hgood u hu).1.1.2.1.self_of_nhds (by simp [axisPoint]) (by simp [axisPoint])
    have hF0 (hu : u ∈ ball u₀ r) : HasFDerivAt (fun y : E₄ => F (axisPoint (y 0)) 0)
        (L u (EuclideanSpace.single 0 1) 0 • pr 0) (axisPoint u) := by
      have h5 : HasDerivAt (fun u => F (axisPoint u) 0) (L u (EuclideanSpace.single 0 1) 0)
          (axisPoint u 0) := by
        rw [hq0]
        exact hφ u (hgood u hu).1.1.1.self_of_nhds
      exact h5.comp_hasFDerivAt (axisPoint u) (pr 0).hasFDerivAt
    have hk0 : HasFDerivAt (fun y : E₄ => k (y 0)) (deriv k u • pr 0) (axisPoint u) := by
      have h5 : HasDerivAt k (deriv k u) (axisPoint u 0) := by
        rw [hq0]
        exact (hk.differentiable (by simp) u).hasDerivAt
      exact h5.comp_hasFDerivAt (axisPoint u) (pr 0).hasFDerivAt
    have e0 := (hGi 0).unique (hk0.add (hc _ _ fun hu => ⟨by simp [hq0], (hF hu 0).sub (hF0 hu)⟩))
    have e1 := (hGi 1).unique (((pr 1).hasFDerivAt.const_mul s).add (hc _ _ fun hu =>
      ⟨by simp [(hgood u hu).1.1.2.2.1.self_of_nhds, hq],
        (hF hu 1).sub ((pr 1).hasFDerivAt.const_mul s)⟩))
    have e2 := (hGi 2).unique ((pr 2).hasFDerivAt.add (hc _ _ fun hu =>
      ⟨by simp [hpl hu, hq], (hF hu 2).sub (pr 2).hasFDerivAt⟩))
    have e3 := (hGi 3).unique (((pr 3).hasFDerivAt.const_mul t).add (hc _ _ fun hu =>
      ⟨by simp [hpl hu, hq], (hF hu 3).sub ((pr 3).hasFDerivAt.const_mul t)⟩))
    ext i
    fin_cases i
    · simpa using congrArg (fun f : E₄ →L[ℝ] ℝ => f v) e0
    · simpa using congrArg (fun f : E₄ →L[ℝ] ℝ => f v) e1
    · simpa using congrArg (fun f : E₄ →L[ℝ] ℝ => f v) e2
    · simpa using congrArg (fun f : E₄ →L[ℝ] ℝ => f v) e3
  refine ⟨G, k, s, t, ?_, hk, hk', hs, ht, fun y hy => hGb y ?_, fun u => ⟨hGs u, ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [(h0t u₀).eventually hkF,
      (h0t u₀).eventually (ball_mem_nhds u₀ (show 0 < r / 3 by positivity))] with y hy hy'
    have h5 : θ (y 0) = 1 := θ.one_of_mem_closedBall (ball_subset_closedBall hy')
    ext i
    fin_cases i <;> simp [G, h5, hy]
  · refine θ.zero_of_le_dist (le_of_not_gt fun h5 => ?_)
    have h6 := (hgood (y 0) (mem_ball.2 (h5.trans (show r / 2 < r by linarith)))).2
    exact absurd hy (not_le.2 (by rwa [Real.dist_eq] at h6))
  · rcases hθ u with hu | hu
    · filter_upwards [(hgood u hu).1.1.2.1] with y hy h2 h3
      simp [G, h2, h3, hy h2 h3]
    · filter_upwards [(h0t u).eventually hu] with y hy h2 h3
      simp [G, h2, h3, hy]
  · refine Eventually.of_forall fun v => ?_
    rcases hθ v with hv | hv
    · simp [G, hq, (hgood v hv).1.1.2.2.1.self_of_nhds]
    · simp [G, hq, hq0, hv.self_of_nhds]
  · refine Eventually.of_forall fun v => ?_
    rw [hGd]
    rcases hθ v with hv | hv
    · rw [(hgood v hv).1.1.2.2.2]
      ext i
      fin_cases i <;> simp
    · rw [hv.self_of_nhds]
      ext i
      fin_cases i <;> simp
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hGd] at hv
    have e0 := congrArg (fun w : E₄ => w 0) hv
    have e1 := congrArg (fun w : E₄ => w 1) hv
    have e2 := congrArg (fun w : E₄ => w 2) hv
    have e3 := congrArg (fun w : E₄ => w 3) hv
    simp only [Matrix.cons_val, PiLp.zero_apply] at e0 e1 e2 e3
    have hpos (x a b : ℝ) (hb : b * b = 1) (ha : u ∈ ball u₀ r → 0 < a * b)
        (h : b * x + θ u * (a * x - b * x) = 0) : x = 0 := by
      have h5 : ((1 - θ u) + θ u * (a * b)) * x = 0 := by
        linear_combination b * h + (θ u - 1) * x * hb
      refine (mul_eq_zero.1 h5).resolve_left (ne_of_gt ?_)
      rcases hθ u with hu | hu
      · have h6 := ha hu
        have h7 := θ.nonneg (x := u)
        have h8 := θ.le_one (x := u)
        rcases h8.eq_or_lt with h9 | h9
        · rw [h9]
          linarith
        · nlinarith [mul_nonneg h7 h6.le]
      · rw [hu.self_of_nhds]
        norm_num
    have hL (hu : u ∈ ball u₀ r) := fderiv_apply_of_straight
      ((hgood u hu).1.1.1.self_of_nhds.differentiableAt (by simp)) (hgood u hu).1.1.2.1
      (hgood u hu).1.1.2.2.1 (hgood u hu).1.1.2.2.2 v
    have h3' : v 3 = 0 := hpos _ (L u (EuclideanSpace.single 3 1) 3) t ht
      (fun hu => (hgood u hu).1.2.2) (by
        rcases hθ u with hu | hu
        · have h5 : L u v 3 = v 3 * L u (EuclideanSpace.single 3 1) 3 := (hL hu).1
          rw [h5] at e3
          linear_combination e3
        · simpa [hu.self_of_nhds] using e3)
    have h2' : v 2 = 0 := by
      rcases hθ u with hu | hu
      · have h5 : L u v 2 = v 2 := by simpa [h3'] using (hL hu).2.1
        simpa [h5] using e2
      · simpa [hu.self_of_nhds] using e2
    have h1' : v 1 = 0 := hpos _ (L u (EuclideanSpace.single 1 1) 1) s hs
      (fun hu => (hgood u hu).1.2.1) (by
        rcases hθ u with hu | hu
        · have h5 : L u v 1 = v 1 * L u (EuclideanSpace.single 1 1) 1 := by
            simpa [h3'] using (hL hu).2.2.1
          rw [h5] at e1
          linear_combination e1
        · simpa [hu.self_of_nhds] using e1)
    have h0' : v 0 = 0 := by
      have h5 : deriv k u * v 0 = 0 := by
        rcases hθ u with hu | hu
        · have h5 : L u v 0 = v 0 * L u (EuclideanSpace.single 0 1) 0 := by
            simpa [h3', h1'] using (hL hu).2.2.2
          rw [h5] at e0
          linarith
        · simpa [hu.self_of_nhds] using e0
      exact (mul_eq_zero.1 h5).resolve_left (hk' u)
    ext i
    fin_cases i
    exacts [h0', h1', h2', h3']

end AdditionalLemmas
