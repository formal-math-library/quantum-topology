/-
The strong maximum principle on an open subset of a space with charts in the complex plane.
-/
import Canon.Lemmas.FloerAnalysis.REG.PlaneCalculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The strong maximum principle on punctured surfaces

A `C²` function `g` on an open subset of `ℂ` with `Δg ≥ a g_x + b g_y`, for continuous `a` and `b`,
is constant near every point where it attains its maximum.  The proof is Hopf's: a barrier
`exp (-α |w - c|²) - exp (-α ρ²)` on a disc that touches the maximum set in one point.  On a space
with charts in `ℂ` the same holds for functions with this inequality in every chart, so on a
preconnected open set they are constant once they attain the maximum.

## Main results

* `EmbeddedContact.eventually_eq_of_le_planeLaplacian`: the local statement.
* `EmbeddedContact.eqOn_of_isSubharmonicChartwise`: the statement on a surface.
-/

open Filter Set Metric FloerAnalysis
open scoped Topology

noncomputable section

namespace EmbeddedContact

/-- The Laplacian of a function on `ℂ`. -/
def complexLaplacian (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  dirDeriv 1 (dirDeriv 1 g) w + dirDeriv Complex.I (dirDeriv Complex.I g) w

/-- Near every point of `Ω` the function is `C²` and satisfies `a g_x + b g_y ≤ Δg` with
continuous `a` and `b`. -/
def IsSubharmonicOn (g : ℂ → ℝ) (Ω : Set ℂ) : Prop :=
  ContDiffOn ℝ 2 g Ω ∧ ∀ w ∈ Ω, ∃ a b : ℂ → ℝ, ContinuousAt a w ∧ ContinuousAt b w ∧
    ∀ᶠ v in 𝓝 w, a v * dirDeriv 1 g v + b v * dirDeriv Complex.I g v ≤ complexLaplacian g v

/-- The second derivative of a sum in one direction. -/
theorem dirDeriv_dirDeriv_add {e w : ℂ} {f g : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f w)
    (hg : ContDiffAt ℝ 2 g w) :
    dirDeriv e (dirDeriv e fun v => f v + g v) w =
      dirDeriv e (dirDeriv e f) w + dirDeriv e (dirDeriv e g) w := by
  have hev : dirDeriv e (fun v => f v + g v) =ᶠ[𝓝 w]
      fun v => dirDeriv e f v + dirDeriv e g v := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with q h1 h2
    exact dirDeriv_add (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  rw [(dirDeriv_congr hev).eq_of_nhds]
  exact dirDeriv_add
    ((contDiffAt_dirDeriv (m := 1) hf (by norm_num)).differentiableAt (by norm_num))
    ((contDiffAt_dirDeriv (m := 1) hg (by norm_num)).differentiableAt (by norm_num))

/-- The exponential barrier about `c`. -/
def barrier (c : ℂ) (α ρ ε : ℝ) (v : ℂ) : ℝ :=
  ε * (Real.exp (-α * ‖v - c‖ ^ 2) - Real.exp (-α * ρ ^ 2))

theorem contDiff_barrier (c : ℂ) (α ρ ε : ℝ) : ContDiff ℝ 2 (barrier c α ρ ε) :=
  contDiff_const.mul (((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).sub
    contDiff_const)

/-- The derivative of the barrier in a direction. -/
theorem hasFDerivAt_norm_sub_sq (c v : ℂ) :
    HasFDerivAt (fun u : ℂ => ‖u - c‖ ^ 2) (2 • innerSL ℝ (v - c)) v := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) v).sub_const c).norm_sq
  simpa using h

theorem dirDeriv_barrier (c : ℂ) (α ρ ε : ℝ) (e v : ℂ) :
    dirDeriv e (barrier c α ρ ε) v =
      ε * Real.exp (-α * ‖v - c‖ ^ 2) * (-α * (2 * inner ℝ (v - c) e)) := by
  have h := ((((hasFDerivAt_norm_sub_sq c v).const_mul (-α)).exp).sub_const
    (Real.exp (-α * ρ ^ 2))).const_mul ε
  show fderiv ℝ (fun u => ε * (Real.exp (-α * ‖u - c‖ ^ 2) - Real.exp (-α * ρ ^ 2))) v e = _
  rw [h.fderiv]
  simp
  ring

theorem dirDeriv_dirDeriv_barrier (c : ℂ) (α ρ ε : ℝ) (e v : ℂ) :
    dirDeriv e (dirDeriv e (barrier c α ρ ε)) v =
      ε * Real.exp (-α * ‖v - c‖ ^ 2) *
        (4 * α ^ 2 * inner ℝ (v - c) e ^ 2 - 2 * α * ‖e‖ ^ 2) := by
  have hi : HasFDerivAt (fun u : ℂ => inner ℝ (u - c) e) (innerSL ℝ e) v := by
    have := ((innerSL ℝ e).hasFDerivAt (x := v - c)).comp v ((hasFDerivAt_id v).sub_const c)
    simpa [Function.comp_def, real_inner_comm] using this
  have he := ((hasFDerivAt_norm_sub_sq c v).const_mul (-α)).exp
  have h := (he.const_mul ε).mul ((hi.const_mul 2).const_mul (-α))
  show fderiv ℝ (dirDeriv e (barrier c α ρ ε)) v e = _
  rw [show dirDeriv e (barrier c α ρ ε) = fun u =>
    ε * Real.exp (-α * ‖u - c‖ ^ 2) * (-α * (2 * inner ℝ (u - c) e)) from
      funext (dirDeriv_barrier c α ρ ε e)]
  erw [h.fderiv]
  simp
  ring

/-- The signs at a local maximum of the function with the barrier contradict each other. -/
theorem false_of_barrier_signs {a b X Y R C α ε E L₁ L₂ L : ℝ} (hE : 0 < E) (hε : 0 < ε)
    (hα : 0 < α) (hR : 0 ≤ R) (hXY : X ^ 2 + Y ^ 2 = R ^ 2) (hab : |a| + |b| ≤ C)
    (h : L₁ + ε * E * (4 * α ^ 2 * X ^ 2 - 2 * α) + (L₂ + ε * E * (4 * α ^ 2 * Y ^ 2 - 2 * α)) ≤ L)
    (hi : a * -(ε * E * (-α * (2 * X))) + b * -(ε * E * (-α * (2 * Y))) + L ≤ L₁ + L₂)
    (hp : 0 < 4 * α ^ 2 * R ^ 2 - 4 * α - C * (2 * α * R)) : False := by
  have hX : |X| ≤ R := abs_le.2 ⟨by nlinarith [sq_nonneg Y], by nlinarith [sq_nonneg Y]⟩
  have hY : |Y| ≤ R := abs_le.2 ⟨by nlinarith [sq_nonneg X], by nlinarith [sq_nonneg X]⟩
  have hL : |a * X + b * Y| ≤ C * R := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |a| * |X| + |b| * |Y| ≤ |a| * R + |b| * R := add_le_add
          (mul_le_mul_of_nonneg_left hX (abs_nonneg a))
          (mul_le_mul_of_nonneg_left hY (abs_nonneg b))
      _ ≤ C * R := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hab hR
  have hm := mul_le_mul_of_nonneg_left (abs_le.1 hL).1
    (show (0 : ℝ) ≤ ε * E * (2 * α) by positivity)
  have hpos := mul_pos (mul_pos hε hE) hp
  have e : ε * E * (4 * α ^ 2 * X ^ 2 + 4 * α ^ 2 * Y ^ 2) = ε * E * (4 * α ^ 2 * R ^ 2) := by
    rw [← hXY]; ring
  nlinarith

/-- Hopf's lemma: the maximum set has no point that touches a disc free of it. -/
theorem false_of_touching {Ω : Set ℂ} {g : ℂ → ℝ} (hΩ : IsOpen Ω) (hg : IsSubharmonicOn g Ω)
    {m : ℝ} (hle : ∀ v ∈ Ω, g v ≤ m) {c z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hz : z ∈ Ω)
    (hzρ : ‖z - c‖ = ρ) (hgz : g z = m)
    (hlt : ∀ v ∈ Ω, ‖v - c‖ ≤ ρ → v ≠ z → g v < m) : False := by
  obtain ⟨a, b, ha, hb, hineq⟩ := hg.2 z hz
  set C := |a z| + |b z| + 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hev : ∀ᶠ v in 𝓝 z, v ∈ Ω ∧ |a v| + |b v| ≤ C ∧
      a v * dirDeriv 1 g v + b v * dirDeriv Complex.I g v ≤ complexLaplacian g v := by
    filter_upwards [hΩ.mem_nhds hz, ((ha.abs.add hb.abs).eventually
      (eventually_le_nhds (show |a z| + |b z| < C by linarith))), hineq] with v h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set r := min (δ / 2) (ρ / 2) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hin : ∀ v ∈ closedBall z r, v ∈ Ω ∧ |a v| + |b v| ≤ C ∧
      a v * dirDeriv 1 g v + b v * dirDeriv Complex.I g v ≤ complexLaplacian g v := fun v hv =>
    hball (lt_of_le_of_lt (mem_closedBall.1 hv) (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
  -- on the outer part of the small circle inside the disc the function stays below the maximum
  set P := sphere z r ∩ closedBall c ρ with hP
  have hPc : IsCompact P := (isCompact_sphere z r).inter_right isClosed_closedBall
  have hgc : ContinuousOn g Ω := hg.1.continuousOn
  obtain ⟨δ', hδ', hPle⟩ : ∃ δ' > 0, ∀ v ∈ P, g v ≤ m - δ' := by
    rcases P.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun v hv => absurd (h ▸ hv) (notMem_empty v)⟩
    have hsub : P ⊆ Ω := fun v hv => (hin v (sphere_subset_closedBall hv.1)).1
    obtain ⟨v₀, hv₀, hmax⟩ := hPc.exists_isMaxOn h (hgc.mono hsub)
    refine ⟨m - g v₀, ?_, fun v hv => by linarith [show g v ≤ g v₀ from hmax hv]⟩
    refine sub_pos.2 (hlt v₀ (hsub hv₀) (mem_closedBall_iff_norm.1 hv₀.2) fun e => ?_)
    have h1 := mem_sphere.1 hv₀.1
    rw [e, dist_self] at h1
    linarith
  obtain ⟨α, hα0, hα⟩ : ∃ α : ℝ, 0 < α ∧ ∀ R : ℝ, ρ / 2 ≤ R → R ≤ 2 * ρ →
      0 < 4 * α ^ 2 * R ^ 2 - 4 * α - C * (2 * α * R) := by
    refine ⟨(4 + 4 * C * ρ + 1) / ρ ^ 2, by positivity, fun R hR hR' => ?_⟩
    set α := (4 + 4 * C * ρ + 1) / ρ ^ 2
    have hα : α * ρ ^ 2 = 4 + 4 * C * ρ + 1 := div_mul_cancel₀ _ (by positivity)
    have hα0 : 0 < α := by positivity
    have h4 : α * ρ ^ 2 ≤ 4 * α * R ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hR 2) hα0.le]
    have h5 : C * (2 * R) ≤ 4 * C * ρ := by nlinarith [mul_le_mul_of_nonneg_left hR' hC0]
    nlinarith
  set ε := δ' / 2 with hε
  set φ : ℂ → ℝ := fun v => g v + barrier c α ρ ε v with hφ
  have hφc : ContinuousOn φ (closedBall z r) :=
    (hgc.mono fun v hv => (hin v hv).1).add (contDiff_barrier c α ρ ε).continuous.continuousOn
  have hzval : φ z = m := by simp [hφ, barrier, hzρ, hgz]
  have hbd : ∀ v ∈ sphere z r, φ v ≤ m := fun v hv => by
    by_cases h : ‖v - c‖ ≤ ρ
    · have h1 := hPle v ⟨hv, mem_closedBall_iff_norm.2 h⟩
      have h2 : Real.exp (-α * ‖v - c‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖v - c‖])
      simp only [hφ, barrier]
      nlinarith [Real.exp_pos (-α * ρ ^ 2)]
    · have h2 : Real.exp (-α * ‖v - c‖ ^ 2) ≤ Real.exp (-α * ρ ^ 2) :=
        Real.exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ hρ.le (not_le.1 h).le 2])
      simp only [hφ, barrier]
      nlinarith [hle v (hin v (sphere_subset_closedBall hv)).1]
  obtain ⟨v₀, hv₀, hloc⟩ : ∃ v₀ ∈ ball z r, IsLocalMax φ v₀ := by
    obtain ⟨v₁, hv₁, hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn
      ⟨z, mem_closedBall_self hr0.le⟩ hφc
    by_cases h : v₁ ∈ ball z r
    · exact ⟨v₁, h,
        hmax.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds h) ball_subset_closedBall)⟩
    · have hsph : v₁ ∈ sphere z r := by
        rw [mem_sphere]
        exact le_antisymm (mem_closedBall.1 hv₁) (not_lt.1 fun e => h (mem_ball.2 e))
      refine ⟨z, mem_ball_self hr0, ?_⟩
      refine IsMaxOn.isLocalMax (s := closedBall z r) (fun v hv => ?_) (closedBall_mem_nhds z hr0)
      exact (hmax hv).trans ((hbd v₁ hsph).trans hzval.ge)
  obtain ⟨hvΩ, hvC, hvi⟩ := hin v₀ (ball_subset_closedBall hv₀)
  have hd : ContDiffAt ℝ 2 g v₀ := hg.1.contDiffAt (hΩ.mem_nhds hvΩ)
  have hb2 : ContDiffAt ℝ 2 (barrier c α ρ ε) v₀ := (contDiff_barrier c α ρ ε).contDiffAt
  have hgrad : ∀ e, dirDeriv e g v₀ = -dirDeriv e (barrier c α ρ ε) v₀ := fun e => by
    have h := dirDeriv_add (e := e) (hd.differentiableAt (by norm_num))
      (hb2.differentiableAt (by norm_num))
    rw [show dirDeriv e φ v₀ = 0 by simp [dirDeriv, hloc.fderiv_eq_zero]] at h
    linarith
  have hsec : ∀ e, dirDeriv e (dirDeriv e g) v₀ +
      dirDeriv e (dirDeriv e (barrier c α ρ ε)) v₀ ≤ 0 := fun e => by
    rw [← dirDeriv_dirDeriv_add hd hb2]
    exact dirDeriv_dirDeriv_nonpos_of_isLocalMax (hd.add hb2) hloc
  have h1 := hsec 1
  have h2 := hsec Complex.I
  rw [hgrad, hgrad, dirDeriv_barrier, dirDeriv_barrier] at hvi
  rw [dirDeriv_dirDeriv_barrier] at h1 h2
  simp only [complexLaplacian] at hvi
  set R := ‖v₀ - c‖
  set X := inner ℝ (v₀ - c) (1 : ℂ)
  set Y := inner ℝ (v₀ - c) Complex.I
  have hXY : X ^ 2 + Y ^ 2 = R ^ 2 := by
    simp [X, Y, R, Complex.inner, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hR1 : ρ / 2 ≤ R ∧ R ≤ 2 * ρ := by
    have h3 : ‖v₀ - z‖ < r := mem_ball_iff_norm.1 hv₀
    have h4 := min_le_right (δ / 2) (ρ / 2)
    have h5 := norm_sub_norm_le (z - c) (v₀ - c)
    have h6 := norm_sub_norm_le (v₀ - c) (z - c)
    rw [show z - c - (v₀ - c) = -(v₀ - z) by ring, norm_neg] at h5
    rw [show v₀ - c - (z - c) = v₀ - z by ring] at h6
    constructor <;> linarith
  simp only [norm_one, Complex.norm_I, one_pow, mul_one] at h1 h2
  refine false_of_barrier_signs (L₁ := dirDeriv 1 (dirDeriv 1 g) v₀)
    (L₂ := dirDeriv Complex.I (dirDeriv Complex.I g) v₀) (L := 0)
    (Real.exp_pos (-α * R ^ 2)) (half_pos hδ') hα0
    (norm_nonneg _) hXY hvC ?_ ?_ (hα R hR1.1 hR1.2)
  · exact (add_le_add h1 h2).trans (add_zero (0 : ℝ)).le
  · rw [add_zero]
    exact hvi

/-- Near a point where it attains its maximum such a function is constant. -/
theorem eventually_eq_of_le_planeLaplacian {Ω : Set ℂ} {g : ℂ → ℝ} (hΩ : IsOpen Ω)
    (hg : IsSubharmonicOn g Ω) {w : ℂ} (hw : w ∈ Ω) (hmax : ∀ v ∈ Ω, g v ≤ g w) :
    ∀ᶠ v in 𝓝 w, g v = g w := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hΩ w hw
  refine Metric.eventually_nhds_iff.2 ⟨r / 4, by linarith, fun w₁ hw₁ => ?_⟩
  by_contra hne
  have hK : closedBall w (r / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hsub
  set Z := closedBall w (r / 2) ∩ g ⁻¹' {g w} with hZ
  have hZc : IsCompact Z :=
    (isCompact_closedBall w (r / 2)).of_isClosed_subset
      ((hg.1.continuousOn.mono hK).preimage_isClosed_of_isClosed isClosed_closedBall
        isClosed_singleton) inter_subset_left
  obtain ⟨z, hzZ, hzd⟩ := hZc.exists_infDist_eq_dist
    ⟨w, mem_closedBall_self (by linarith), rfl⟩ w₁
  set d := dist w₁ z with hd
  have hdw : d ≤ dist w₁ w :=
    hzd ▸ infDist_le_dist_of_mem ⟨mem_closedBall_self (by linarith), rfl⟩
  have hw₁K : w₁ ∈ closedBall w (r / 2) := mem_closedBall.2 (by linarith)
  have hd0 : 0 < d := dist_pos.2 fun e => hne (e ▸ hzZ.2)
  set c := (w₁ + z) / 2 with hc
  have hzc : ‖z - c‖ = d / 2 := by
    rw [show z - c = (z - w₁) / 2 by rw [hc]; ring, norm_div, hd, dist_eq_norm, norm_sub_rev]
    simp
  refine false_of_touching hΩ hg hmax (half_pos hd0) (hK hzZ.1) hzc hzZ.2 fun v hv hvc hvz => ?_
  refine lt_of_le_of_ne (hmax v hv) fun hgv => hvz ?_
  have h1 : dist w₁ c = d / 2 := by
    rw [dist_eq_norm, show w₁ - c = -(z - c) by rw [hc]; ring, norm_neg, hzc]
  have hvw₁ : dist w₁ v ≤ d := by
    have := dist_triangle w₁ c v
    rw [dist_comm c v, dist_eq_norm v c] at this
    linarith
  have hvZ : v ∈ Z := by
    refine ⟨mem_closedBall.2 ?_, hgv⟩
    have := dist_triangle v w₁ w
    rw [dist_comm v w₁] at this
    linarith
  have h2 : d ≤ dist w₁ v := hzd ▸ infDist_le_dist_of_mem hvZ
  -- both triangles are degenerate, so the point is `z`
  have hn1 : ‖(w₁ - c) - (v - c)‖ = d := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    linarith
  have hn2 : ‖w₁ - c‖ = d / 2 := by rw [← dist_eq_norm]; exact h1
  have hpar := parallelogram_law_with_norm ℝ (w₁ - c) (v - c)
  rw [hn1, hn2] at hpar
  have hsum : ‖w₁ - c + (v - c)‖ = 0 := by
    nlinarith [norm_nonneg (w₁ - c + (v - c)), norm_nonneg (v - c)]
  have := norm_eq_zero.1 hsum
  rw [hc] at this
  linear_combination this

section Surface

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]

/-- In every chart the function satisfies the inequality on the set. -/
def IsSubharmonicChartwise (G : D → ℝ) (U : Set D) : Prop :=
  ∀ z : D, IsSubharmonicOn (fun w => G ((chartAt ℂ z).symm w))
    ((chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' U)

theorem IsSubharmonicChartwise.continuousOn {G : D → ℝ} {U : Set D} (hU : IsOpen U)
    (h : IsSubharmonicChartwise G U) : ContinuousOn G U := fun z hz => by
  set φ := chartAt ℂ z
  have hs : z ∈ φ.source := mem_chart_source ℂ z
  have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' U) := φ.isOpen_inter_preimage_symm hU
  have hc := (h z).1.continuousOn.continuousAt
    (hO.mem_nhds ⟨φ.map_source hs, by simpa [φ.left_inv hs] using hz⟩)
  refine ((hc.comp (φ.continuousAt hs)).congr ?_).continuousWithinAt
  filter_upwards [φ.open_source.mem_nhds hs] with y hy
  exact congrArg G (φ.left_inv hy)

/-- **Strong maximum principle.**  On a preconnected open set such a function that attains its
maximum is constant. -/
theorem eqOn_of_isSubharmonicChartwise {G : D → ℝ} {U : Set D} (hU : IsOpen U)
    (hUc : IsPreconnected U) (h : IsSubharmonicChartwise G U) {z₀ : D} (hz₀ : z₀ ∈ U)
    (hmax : ∀ z ∈ U, G z ≤ G z₀) {z : D} (hz : z ∈ U) : G z = G z₀ := by
  set A := {y | y ∈ U ∧ G y = G z₀} with hA
  set B := U ∩ G ⁻¹' ({G z₀} : Set ℝ)ᶜ with hB
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun y ⟨hy, hyv⟩ => by
    set φ := chartAt ℂ y
    have hs : y ∈ φ.source := mem_chart_source ℂ y
    have hv := eventually_eq_of_le_planeLaplacian (φ.isOpen_inter_preimage_symm hU) (h y)
      (w := φ y) ⟨φ.map_source hs, by simpa [φ.left_inv hs] using hy⟩
      fun v hv => (hmax _ hv.2).trans (by rw [φ.left_inv hs, hyv])
    filter_upwards [(φ.continuousAt hs).eventually hv, φ.open_source.mem_nhds hs,
      hU.mem_nhds hy] with p hp hps hpU
    change G (φ.symm (φ p)) = G (φ.symm (φ y)) at hp
    rw [φ.left_inv hps, φ.left_inv hs] at hp
    exact ⟨hpU, hp.trans hyv⟩
  have hBo : IsOpen B :=
    (h.continuousOn hU).isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have := hUc.subset_left_of_subset_union hAo hBo
    (disjoint_left.2 fun y hy hy' => hy'.2 hy.2)
    (fun y hy => (em (G y = G z₀)).imp (fun e => ⟨hy, e⟩) fun e => ⟨hy, e⟩) ⟨z₀, hz₀, hz₀, rfl⟩
  exact (this hz).2

end Surface

end EmbeddedContact

end
