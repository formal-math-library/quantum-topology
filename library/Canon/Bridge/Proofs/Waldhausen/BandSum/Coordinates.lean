/-
Coordinates about the core of a band.
-/
import Canon.Bridge.Proofs.Waldhausen.Diagonal
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.BandChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Coordinates about the core of a band

The logarithm turns the annulus of a band into a periodic strip, and a band chart extends the two
coordinates, radius and angle, to an open set of the manifold.

## Main definitions

* `WaldhausenSphere.Band.strip`: the strip of a band, of period one along the core.
* `WaldhausenSphere.Band.Tube a`: a band chart; `radial` and `angle` are its coordinates.
* `WaldhausenSphere.Band.IsTransverse a b`: the velocities are independent at common core points.

## Main results

* `WaldhausenSphere.Band.exists_tube`: tubes exist.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

/-- The logarithm of a point of the annulus with radial coordinate `p.1` and angle `p.2`. -/
def stripCoord (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + ((2 * π * p.2 : ℝ) : ℂ) * Complex.I

/-- The real part of a strip point is its radial coordinate. -/
@[simp] theorem stripCoord_re (p : ℝ × ℝ) : (stripCoord p).re = p.1 := by simp [stripCoord]

/-- The imaginary part of a strip point is `2π` times its angle. -/
@[simp] theorem stripCoord_im (p : ℝ × ℝ) : (stripCoord p).im = 2 * π * p.2 := by
  simp [stripCoord]

/-- The coordinates of the strip are smooth. -/
theorem contDiff_stripCoord : ContDiff ℝ ∞ stripCoord :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

namespace Band

/-- The strip of a band: its annulus in logarithmic coordinates, of period one along the core. -/
def strip (a : Band h) (p : ℝ × ℝ) : N := a.toFun (Complex.exp (stripCoord p))

/-- The strip up to radial coordinate `log 2` lands in the annulus. -/
theorem exp_stripCoord_mem {p : ℝ × ℝ} (hp : |p.1| < Real.log 2) :
    ‖Complex.exp (stripCoord p)‖ ∈ Ioo (1 / 2 : ℝ) 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hp
  rw [Complex.norm_exp, stripCoord_re]
  refine ⟨?_, (Real.exp_lt_exp.2 h2).trans_eq (Real.exp_log two_pos)⟩
  refine Eq.trans_lt ?_ (Real.exp_lt_exp.2 h1)
  rw [Real.exp_neg, Real.exp_log two_pos, one_div]

/-- The strip is smooth where it lands in the annulus. -/
theorem contMDiffAt_strip (a : Band h) {p : ℝ × ℝ} (hp : |p.1| < Real.log 2) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ a.strip p :=
  (a.contMDiffOn.contMDiffAt ((isOpen_Ioo.preimage continuous_norm).mem_nhds
    (exp_stripCoord_mem hp))).comp p contDiff_stripCoord.cexp.contMDiff.contMDiffAt

/-- The strip lies in the surface. -/
theorem map_strip (a : Band h) {p : ℝ × ℝ} (hp : |p.1| < Real.log 2) : h (a.strip p) = 0 :=
  a.map_eq_zero _ (exp_stripCoord_mem hp)

/-- The strip has period one. -/
theorem strip_add_int (a : Band h) (x y : ℝ) (n : ℤ) : a.strip (x, y + n) = a.strip (x, y) := by
  have he : stripCoord (x, y + n) = stripCoord (x, y) + n * (2 * π * Complex.I) := by
    simp [stripCoord]
    ring
  simp [strip, he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]

/-- Points of the strip agree only by the period. -/
theorem strip_eq_strip_iff (a : Band h) {p q : ℝ × ℝ} (hp : |p.1| < Real.log 2)
    (hq : |q.1| < Real.log 2) :
    a.strip p = a.strip q ↔ p.1 = q.1 ∧ ∃ n : ℤ, p.2 = q.2 + n := by
  refine ⟨fun he => ?_, fun ⟨h1, n, h2⟩ => ?_⟩
  · obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (a.injOn (exp_stripCoord_mem hp) (exp_stripCoord_mem hq) he)
    have h1 := congrArg Complex.re hn
    have h2 := congrArg Complex.im hn
    simp at h1 h2
    exact ⟨h1, n, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩
  · rw [show p = (q.1, q.2 + n) from Prod.ext h1 h2, a.strip_add_int]

/-- The core is the middle of the strip. -/
theorem strip_zero (a : Band h) (y : ℝ) : a.strip (0, y) = a.toFun (Circle.exp (2 * π * y)) := by
  simp [strip, stripCoord, Circle.coe_exp]

/-- The middle of the strip runs through the core. -/
theorem range_strip_zero (a : Band h) : (range fun y : ℝ => a.strip (0, y)) = a.core := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), (a.strip_zero y).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨z.arg / (2 * π), ?_⟩
    have hz' := Complex.norm_mul_exp_arg_mul_I z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at hz'
    simp only [strip_zero, Circle.coe_exp, mul_div_cancel₀ _ Real.two_pi_pos.ne', hz']

/-- The cores of two bands cross transversely wherever they meet. -/
def IsTransverse (a b : Band h) : Prop :=
  ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → a.toFun z = b.toFun w →
    LinearIndependent ℝ ![a.velocity z, b.velocity w]

/-- Transversality is symmetric. -/
theorem IsTransverse.symm {a b : Band h} (hab : a.IsTransverse b) : b.IsTransverse a := by
  intro z w hz hw heq
  have := hab w z hw hz heq.symm
  rw [LinearIndependent.pair_iff] at this ⊢
  intro s t hst
  exact (this t s (by rwa [add_comm] at hst)).symm

/-- A chart about a band in which the surface is the middle plane and `h` is the height. -/
structure Tube (a : Band h) where
  /-- The width of the strip covered. -/
  width : ℝ
  /-- The height of the chart. -/
  height : ℝ
  width_pos : 0 < width
  width_lt : width < Real.log 2
  height_pos : 0 < height
  /-- The chart. -/
  chart : OpenPartialHomeomorph (ℂ × ℝ) N
  source_eq : chart.source =
    {p | ‖p.1‖ ∈ Ioo (Real.exp (-width)) (Real.exp width) ∧ |p.2| < height}
  chart_zero : ∀ z : ℂ, ‖z‖ ∈ Ioo (Real.exp (-width)) (Real.exp width) → chart (z, 0) = a.toFun z
  height_eq : ∀ p ∈ chart.source, h (chart p) = p.2
  contMDiffOn_chart : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ chart chart.source
  contMDiffOn_symm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ chart.symm chart.target

/-- Bands of a regular zero set have tubes. -/
theorem exists_tube [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (a : Band h) : Nonempty a.Tube := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨δ, hδ, β, hsrc, hzero, hheight, hs, hs'⟩ := Canon.Chartwise.exists_bandChart hh hreg
    (r := 1 / 2) (R := 2) (r' := Real.exp (-(Real.log 2 / 2))) (R' := Real.exp (Real.log 2 / 2))
    (by
      refine Eq.trans_lt ?_ (Real.exp_lt_exp.2 (show -Real.log 2 < -(Real.log 2 / 2) by linarith))
      rw [Real.exp_neg, Real.exp_log two_pos, one_div])
    ((Real.exp_lt_exp.2 (show Real.log 2 / 2 < Real.log 2 by linarith)).trans_eq
      (Real.exp_log two_pos))
    a.contMDiffOn a.injOn a.exists_leftInverse a.map_eq_zero
  exact ⟨⟨Real.log 2 / 2, δ, by positivity, by linarith, hδ, β, hsrc, hzero, hheight, hs, hs'⟩⟩

namespace Tube

variable {a : Band h} (T : a.Tube)

/-- The open set covered by the tube. -/
def dom : Set N := T.chart.target

/-- The domain of a band chart is open. -/
theorem isOpen_dom : IsOpen T.dom := T.chart.open_target

/-- The radial coordinate. -/
def radial (x : N) : ℝ := Real.log ‖(T.chart.symm x).1‖

/-- The angle, read near the angle `y₀`. -/
def angle (y₀ : ℝ) (x : N) : ℝ :=
  y₀ + (Complex.log ((T.chart.symm x).1 / Complex.exp (stripCoord (0, y₀)))).im / (2 * π)

/-- A radius within the width of a tube is below the logarithm of two. -/
theorem abs_lt_log {x : ℝ} (hx : |x| < T.width) : |x| < Real.log 2 := hx.trans T.width_lt

/-- The strip of the given width is the middle of the chart. -/
theorem exp_stripCoord_mem {p : ℝ × ℝ} (hp : |p.1| < T.width) :
    ((Complex.exp (stripCoord p), 0) : ℂ × ℝ) ∈ T.chart.source ∧
      T.chart (Complex.exp (stripCoord p), 0) = a.strip p := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hp
  have hn : ‖Complex.exp (stripCoord p)‖ ∈ Ioo (Real.exp (-T.width)) (Real.exp T.width) := by
    rw [Complex.norm_exp, stripCoord_re]
    exact ⟨Real.exp_lt_exp.2 h1, Real.exp_lt_exp.2 h2⟩
  refine ⟨?_, T.chart_zero _ hn⟩
  rw [T.source_eq]
  exact ⟨hn, by simpa using T.height_pos⟩

/-- The strip of the given width lies in the tube, with its first coordinate as radius. -/
theorem strip_mem {p : ℝ × ℝ} (hp : |p.1| < T.width) :
    a.strip p ∈ T.dom ∧ T.radial (a.strip p) = p.1 := by
  obtain ⟨h1, h2⟩ := T.exp_stripCoord_mem hp
  refine ⟨h2 ▸ T.chart.map_source h1, ?_⟩
  rw [radial, ← h2, T.chart.left_inv h1, Complex.norm_exp, stripCoord_re, Real.log_exp]

/-- The first coordinate of a point of the tube is non-zero, its radius less than the width. -/
theorem abs_radial_lt {x : N} (hx : x ∈ T.dom) :
    (T.chart.symm x).1 ≠ 0 ∧ |T.radial x| < T.width := by
  have h1 := T.chart.map_target hx
  rw [T.source_eq] at h1
  obtain ⟨⟨h2, h3⟩, -⟩ := h1
  have hpos : 0 < ‖(T.chart.symm x).1‖ := (Real.exp_pos _).trans h2
  refine ⟨norm_pos_iff.1 hpos, abs_lt.2 ⟨?_, ?_⟩⟩
  · exact (Real.lt_log_iff_exp_lt hpos).2 h2
  · exact (Real.log_lt_iff_lt_exp hpos).2 h3

/-- The radius is smooth in the tube. -/
theorem contMDiffAt_radial {x : N} (hx : x ∈ T.dom) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ T.radial x := by
  have h0 := (T.abs_radial_lt hx).1
  have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => Real.log ‖p.1‖) (T.chart.symm x) :=
    (((contDiffAt_norm ℝ h0).comp (T.chart.symm x) contDiffAt_fst).log (norm_ne_zero_iff.2 h0))
  exact h1.contMDiffAt.comp x (T.contMDiffOn_symm.contMDiffAt (T.isOpen_dom.mem_nhds hx))

/-- The radius and the angle are the logarithm of the first coordinate in the chart. -/
theorem exp_stripCoord_angle {x : N} (hx : x ∈ T.dom) (y₀ : ℝ) :
    Complex.exp (stripCoord (T.radial x, T.angle y₀ x)) = (T.chart.symm x).1 := by
  set w := (T.chart.symm x).1
  set c := Complex.exp (stripCoord (0, y₀))
  have hw : w ≠ 0 := (T.abs_radial_lt hx).1
  have hc : ‖c‖ = 1 := by simp [c, Complex.norm_exp]
  have hq : stripCoord (T.radial x, T.angle y₀ x) =
      Complex.log (w / c) + stripCoord (0, y₀) := by
    apply Complex.ext
    · simp [radial, Complex.log_re, w, hc]
    · have : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
      simp [angle, w, c]
      field_simp
      ring
  rw [hq, Complex.exp_add, Complex.exp_log (div_ne_zero hw (Complex.exp_ne_zero _))]
  exact div_mul_cancel₀ w (Complex.exp_ne_zero _)

/-- A point of the surface in the tube is the strip at its coordinates. -/
theorem strip_angle {x : N} (hx : x ∈ T.dom) (h0 : h x = 0) (y₀ : ℝ) :
    a.strip (T.radial x, T.angle y₀ x) = x := by
  have h2 : (T.chart.symm x).2 = 0 := by
    rw [← T.height_eq _ (T.chart.map_target hx), T.chart.right_inv hx, h0]
  have h3 := (T.exp_stripCoord_mem (p := (T.radial x, T.angle y₀ x)) (T.abs_radial_lt hx).2).2
  rw [← h3, T.exp_stripCoord_angle hx, ← h2, Prod.mk.eta, T.chart.right_inv hx]

/-- The angle at a point of the middle of the strip, read near itself, is that point's. -/
theorem angle_strip (y : ℝ) : T.angle y (a.strip (0, y)) = y := by
  obtain ⟨h1, h2⟩ := T.exp_stripCoord_mem (p := (0, y)) (by simpa using T.width_pos)
  rw [angle, ← h2, T.chart.left_inv h1]
  simp

/-- The angle read near `y` is smooth near that point of the core. -/
theorem contMDiffAt_angle (y : ℝ) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (T.angle y) (a.strip (0, y)) := by
  obtain ⟨h1, h2⟩ := T.exp_stripCoord_mem (p := (0, y)) (by simpa using T.width_pos)
  have hx : a.strip (0, y) ∈ T.dom := (T.strip_mem (p := (0, y)) (by simpa using T.width_pos)).1
  set c := Complex.exp (stripCoord (0, y))
  have hval : (T.chart.symm (a.strip (0, y))).1 = c := by rw [← h2, T.chart.left_inv h1]
  have hd : ContDiffAt ℝ ∞
      (fun p : ℂ × ℝ => y + (Complex.log (p.1 / c)).im / (2 * π))
      (T.chart.symm (a.strip (0, y))) := by
    refine contDiffAt_const.add (((Complex.imCLM.contDiff.contDiffAt.comp _
      (ContDiffAt.comp (g := Complex.log) _ ((Complex.contDiffAt_log (n := ∞) ?_).restrict_scalars
          ℝ)
        (contDiffAt_fst.div_const c)))).div_const _)
    rw [hval, div_self (Complex.exp_ne_zero _)]
    simp
  exact hd.contMDiffAt.comp _ (T.contMDiffOn_symm.contMDiffAt (T.isOpen_dom.mem_nhds hx))

end Tube

end Band

end WaldhausenSphere
