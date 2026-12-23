/-
Curves of the adapted hyperboloid structure lie in the sphere `η = 0`.
-/
import Canon.Lemmas.EmbeddedContact.EndEstimate
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Subharmonic
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Plane
import Canon.Lemmas.EmbeddedContact.Translation
import Canon.Lemmas.RiemannSurface.Trap
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Curves with positive ends at the circle

For the adapted structure of the hyperboloid form the height of a curve attains no maximum, a curve
whose ends are at the circle lies over the sphere `η = 0`, and there `ξ exp a` is constant; so a
curve with positive ends at the circle lies in a translate of the plane.

## Main results

* `EmbeddedContact.Hyperboloid.two_eq_zero`.
* `EmbeddedContact.Hyperboloid.exists_subset_translate_plane`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm FloerAnalysis

noncomputable section

namespace EmbeddedContact.Hyperboloid

variable {u : Parametrisation Space3} (hu : u.IsCurve form adaptedStructure)
include hu

omit hu in
/-- Near every point of a surface there are others. -/
theorem exists_mem_ne {s : Set u.Domain} {p : u.Domain} (hs : s ∈ 𝓝 p) : ∃ z ∈ s, z ≠ p := by
  set φ := chartAt ℂ p
  have hp : p ∈ φ.source := mem_chart_source ℂ p
  have h : φ.symm ⁻¹' s ∈ 𝓝 (φ p) :=
    (φ.continuousAt_symm (φ.map_source hp)).preimage_mem_nhds (by rwa [φ.left_inv hp])
  obtain ⟨w, ⟨hw, hwt⟩, hne⟩ := Filter.nonempty_of_mem (inter_mem (nhdsWithin_le_nhds
    (inter_mem h (φ.open_target.mem_nhds (φ.map_source hp))))
    (self_mem_nhdsWithin (a := φ p) (s := {φ p}ᶜ)))
  exact ⟨φ.symm w, hw, fun e => hne (by rw [mem_singleton_iff, ← e, φ.right_inv hwt])⟩

/-- The punctured surface is connected. -/
theorem isPreconnected_interior : IsPreconnected u.interior := by
  obtain ⟨-, hT2, hconn, -⟩ := hu
  have := RiemannSurface.Trap.isPreconnected_sdiff_finite isOpen_univ
    (isPreconnected_univ (α := u.Domain)) u.punctures.finite_toSet
  rwa [← compl_eq_univ_sdiff] at this

theorem isOpen_interior_of_isCurve : IsOpen u.interior := by
  have := hu.2.1
  exact u.punctures.finite_toSet.isClosed.isOpen_compl

/-- A function that is subharmonic along the curve and attains its maximum is constant. -/
theorem eq_of_subharmonic_max {G : u.Domain → ℝ} (hG : IsSubharmonicChartwise G u.interior)
    {z₀ : u.Domain} (hz₀ : z₀ ∈ u.interior) (hmax : ∀ z ∈ u.interior, G z ≤ G z₀) {z : u.Domain}
    (hz : z ∈ u.interior) : G z = G z₀ :=
  eqOn_of_isSubharmonicChartwise (isOpen_interior_of_isCurve hu) (isPreconnected_interior hu) hG
    hz₀ hmax hz

/-- The height is not constant. -/
theorem not_height_const (c : ℝ) : ¬ ∀ z ∈ u.interior, (u.map z).1 = c := fun hc => by
  obtain ⟨z, hz, -, himm⟩ := hu.2.2.2.2.2.2.2
  set φ := chartAt ℂ z
  have hzs : z ∈ φ.source := mem_chart_source ℂ z
  have hw : φ z ∈ chartDomain u z :=
    ⟨φ.map_source hzs, by simpa [φ, φ.left_inv hzs] using hz⟩
  have hev : chartHeight u z =ᶠ[𝓝 (φ z)] fun _ => c :=
    mem_of_superset ((isOpen_chartDomain_of_isCurve hu z).mem_nhds hw) fun v hv => hc _ hv.2
  have h1 : ∀ e, dirDeriv e (chartHeight u z) (φ z) = 0 := fun e => by
    simp [dirDeriv, hev.fderiv_eq]
  have h2 : complexLaplacian (chartHeight u z) (φ z) = 0 := by
    have hd : ∀ e : ℂ, dirDeriv e (fun _ : ℂ => c) = fun _ => 0 := fun e =>
      funext fun v => by simp [dirDeriv]
    rw [complexLaplacian, (dirDeriv_congr (dirDeriv_congr hev)).eq_of_nhds,
      (dirDeriv_congr (dirDeriv_congr hev)).eq_of_nhds, hd, hd]
    simp [dirDeriv]
  rw [laplacian_chartHeight hu hw] at h2
  obtain ⟨ax, ay, -, -⟩ := chartEquations hu hw
  set f := dirDeriv 1 (chartPoint u z) (φ z)
  set p := chartPoint u z (φ z)
  have hS := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero (stretch_pos p).ne')
  have s1 : frameCoord₁ p f = 0 := by nlinarith [sq_nonneg (frameCoord₂ p f)]
  have s2 : frameCoord₂ p f = 0 := by nlinarith [sq_nonneg (frameCoord₁ p f)]
  have hb : form p (fun _ => f) = 0 := by linarith [h1 Complex.I]
  refine one_ne_zero (himm 1 ((dirDeriv_chart_self hu hz 1).1.trans (h1 1)) ?_)
  rw [(dirDeriv_chart_self hu hz 1).2]
  show f = 0
  rw [eq_frame_sum p f, hb, s1, s2]
  simp

/-- The height attains no maximum. -/
theorem not_height_max {z₀ : u.Domain} (hz₀ : z₀ ∈ u.interior) :
    ¬ ∀ z ∈ u.interior, (u.map z).1 ≤ (u.map z₀).1 := fun h =>
  not_height_const hu _ fun _ hz =>
    eq_of_subharmonic_max hu (isSubharmonicChartwise_height hu) hz₀ h hz

/-- Some end is positive; in particular there is a puncture. -/
theorem exists_positive_end : ∃ p ∈ u.punctures, ∃ C m, u.IsEnd form p 1 C m := by
  by_contra hne
  obtain ⟨hc, hT2, -, -, -, -, hend, z₁, hz₁, -⟩ := id hu
  obtain ⟨z₀, hz₀, hmax⟩ := u.exists_forall_le
    ((isSubharmonicChartwise_height hu).continuousOn (isOpen_interior_of_isCurve hu)) hz₁
    fun q hq => by
      obtain ⟨σ, C, m, he⟩ := hend q hq
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact absurd ⟨q, hq, C, m, he⟩ hne
      · filter_upwards [he.eventually_height (-(u.map z₁).1)] with z hz hzq
        have := hz hzq
        simp at this
        linarith
  exact not_height_max hu hz₀ hmax

/-- A curve with its ends at the circle lies over the sphere `η = 0`. -/
theorem two_eq_zero (hend : ∀ p ∈ u.punctures, ∃ σ m, u.IsEnd form p σ (range circle) m)
    {z : u.Domain} (hz : z ∈ u.interior) : (u.map z).2 2 = 0 := by
  by_contra hne
  have hc := hu.1
  have hT2 := hu.2.1
  set G : u.Domain → ℝ := fun y => potentialFun (u.map y).2 ^ 2 with hG
  have hpos : 0 < G z := by
    refine pow_two_pos_of_ne_zero ?_
    have := Identity.total_pos (level₃_sq_le (u.map z).2)
    exact mul_ne_zero hne this.ne'
  have hsmall : ∀ q ∈ u.punctures, ∀ᶠ y in 𝓝 q, y ≠ q → G y < G z := fun q hq => by
    obtain ⟨σ, m, he⟩ := hend q hq
    have h0 : ∀ x ∈ range circle, potentialFun x ^ 2 = 0 := by
      rintro _ ⟨t, rfl⟩
      simp [potentialFun, Identity.potential, circle]
    filter_upwards [he.eventually_near_orbit
      ((contDiff_potentialFun.continuous).pow 2) h0 hpos] with y hy hyq
    exact lt_of_abs_lt (hy hyq)
  have hsub := isSubharmonicChartwise_potential_sq hu
  obtain ⟨z₀, hz₀, hmax⟩ :=
    u.exists_forall_le (hsub.continuousOn (isOpen_interior_of_isCurve hu)) hz hsmall
  obtain ⟨q, hq, -⟩ := exists_positive_end hu
  have hfin : (u.punctures : Set u.Domain) \ {q} ∈ (𝓝 q) → False := fun h => by
    obtain ⟨y, hy, -⟩ := exists_mem_ne h
    exact (mem_of_mem_nhds h).2 rfl
  have hnot : {y | y ∉ (u.punctures : Set u.Domain) \ {q}} ∈ 𝓝 q :=
    ((u.punctures.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds
      fun h => h.2 rfl
  obtain ⟨y, ⟨hy, hy'⟩, hyq⟩ := exists_mem_ne (inter_mem (hsmall q hq) hnot)
  have hyi : y ∈ u.interior := fun h => hy' ⟨h, hyq⟩
  have h1 := eq_of_subharmonic_max hu hsub hz₀ hmax hyi
  have h2 := eq_of_subharmonic_max hu hsub hz₀ hmax hz
  exact (hy hyq).ne (h1.trans h2.symm)

/-- Over the sphere the product `ξ exp a` is constant. -/
theorem level_mul_exp_eq (h0 : ∀ z ∈ u.interior, (u.map z).2 2 = 0) {z z' : u.Domain}
    (hz : z ∈ u.interior) (hz' : z' ∈ u.interior) :
    level₃ (u.map z).2 * Real.exp (u.map z).1 = level₃ (u.map z').2 * Real.exp (u.map z').1 := by
  have hO := isOpen_interior_of_isCurve hu
  set G : u.Domain → ℝ := fun y => level₃ (u.map y).2 * Real.exp (u.map y).1
  have hloc : ∀ y ∈ u.interior, ∀ᶠ x in 𝓝 y, G x = G y := fun y hy => by
    set φ := chartAt ℂ y
    have hys : y ∈ φ.source := mem_chart_source ℂ y
    have hΩ := isOpen_chartDomain_of_isCurve hu y
    have hw : φ y ∈ chartDomain u y :=
      ⟨φ.map_source hys, by simpa [φ, φ.left_inv hys] using hy⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ _ hw
    set g : ℂ → ℝ := fun v => level₃ (chartPoint u y v) * Real.exp (chartHeight u y v)
    have hd : ∀ v ∈ chartDomain u y, HasFDerivAt g (0 : ℂ →L[ℝ] ℝ) v := fun v hv => by
      have hH : (fun w => chartPoint u y w 2) =ᶠ[𝓝 v] fun _ => (0 : ℝ) :=
        mem_of_superset (hΩ.mem_nhds hv) fun w hw => h0 _ hw.2
      have e0 : ∀ e, dirDeriv e (fun w => chartPoint u y w 2) v = 0 := fun e => by
        simp [dirDeriv, hH.fderiv_eq]
      have hval : chartPoint u y v 2 = 0 := h0 _ hv.2
      obtain ⟨k1, k2⟩ := firstOrder hu hv
      simp only [e0, hval] at k1 k2
      obtain ⟨hA, hf, -⟩ := hasFDerivAt_chart hu hv
      have hX := (contDiff_level₃.differentiable (by simp) (chartPoint u y v)).hasFDerivAt.comp v
        (hf.differentiableAt (by simp)).hasFDerivAt
      have hmul := hX.mul (hA.differentiableAt (by simp)).hasFDerivAt.exp
      have hX' : fderiv ℝ (fun w => level₃ (chartPoint u y w)) v = _ := hX.fderiv
      simp only [dirDeriv, hX'] at k1 k2
      refine hmul.congr_fderiv (ContinuousLinearMap.ext fun e => ?_)
      have he : e = e.re • (1 : ℂ) + e.im • Complex.I := by apply Complex.ext <;> simp
      rw [he]
      simp only [map_add, map_smul]
      simp at k1 k2 ⊢
      linear_combination (e.re * Real.exp (chartHeight u y v)) * k1 +
        (e.im * Real.exp (chartHeight u y v)) * k2
    have hconst : ∀ v ∈ Metric.ball (φ y) r, g v = g (φ y) := fun v hv =>
      (convex_ball (φ y) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun w hw => (hd w (hball hw)).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, (hd w (hball hw)).fderiv])
        hv (Metric.mem_ball_self hr)
    filter_upwards [(φ.continuousAt hys).preimage_mem_nhds (Metric.ball_mem_nhds _ hr),
      φ.open_source.mem_nhds hys] with x hx hxs
    have h := hconst _ hx
    simp only [g, chartPoint, chartHeight] at h
    rw [φ.left_inv hxs, φ.left_inv hys] at h
    exact h
  have hA : IsOpen {y | y ∈ u.interior ∧ G y = G z'} := isOpen_iff_mem_nhds.2 fun y hy => by
    filter_upwards [hloc y hy.1, hO.mem_nhds hy.1] with x hx hxi
    exact ⟨hxi, hx.trans hy.2⟩
  have hB : IsOpen {y | y ∈ u.interior ∧ G y ≠ G z'} := isOpen_iff_mem_nhds.2 fun y hy => by
    filter_upwards [hloc y hy.1, hO.mem_nhds hy.1] with x hx hxi
    exact ⟨hxi, hx ▸ hy.2⟩
  exact ((isPreconnected_interior hu).subset_left_of_subset_union hA hB
    (disjoint_left.2 fun y hy hy' => hy'.2 hy.2)
    (fun y hy => (em (G y = G z')).imp (fun e => ⟨hy, e⟩) fun e => ⟨hy, e⟩)
    ⟨z', hz', hz', rfl⟩ hz).2

/-- Over the sphere a nonpositive constant is impossible for positive ends. -/
theorem level_pos (h0 : ∀ z ∈ u.interior, (u.map z).2 2 = 0)
    (hpos : ∀ p ∈ u.punctures, ∃ C m, u.IsEnd form p 1 C m) {z₁ : u.Domain}
    (hz₁ : z₁ ∈ u.interior) : 0 < level₃ (u.map z₁).2 := by
  by_contra hle
  push Not at hle
  have hc := hu.1
  have hT2 := hu.2.1
  set K := level₃ (u.map z₁).2 * Real.exp (u.map z₁).1
  have hK : K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le
  have hlow : ∀ z ∈ u.interior, K ^ 2 < Real.exp (u.map z).1 ^ 2 := fun z hz => by
    have e : level₃ (u.map z).2 * Real.exp (u.map z).1 = K := level_mul_exp_eq hu h0 hz hz₁
    have he := Real.exp_pos (u.map z).1
    have hl : -1 < level₃ (u.map z).2 := by
      have hD := one_add_radiusSq_pos (u.map z).2
      rw [level₃, h0 z hz, root_zero, one_mul, lt_div_iff₀ hD]
      linarith
    have hl' : level₃ (u.map z).2 ≤ 0 := nonpos_of_mul_nonpos_left (e ▸ hK) he
    rw [← e]
    have hsq : 0 < 1 - level₃ (u.map z).2 ^ 2 := by nlinarith
    nlinarith [mul_pos (mul_pos he he) hsq]
  set G : u.Domain → ℝ := fun z => -Real.log (Real.exp (u.map z).1 ^ 2 - K ^ 2)
  have hsub : IsSubharmonicChartwise G u.interior := fun y => by
    have hΩ := isOpen_chartDomain_of_isCurve hu y
    have hA := contDiffOn_chartHeight hu (z₀ := y)
    refine ⟨((((hA.exp).pow 2).sub contDiffOn_const).log
        fun v hv => (sub_pos.2 (hlow _ hv.2)).ne').neg.of_le (by norm_cast), fun w hw =>
      ⟨fun _ => 0, fun _ => 0, continuousAt_const, continuousAt_const, ?_⟩⟩
    filter_upwards [hΩ.mem_nhds hw] with v hv
    rw [zero_mul, zero_mul, add_zero]
    have hv' : K ^ 2 < Real.exp (chartHeight u y v) ^ 2 := hlow _ hv.2
    set A := chartHeight u y
    set D := fun r => Real.exp (A r) ^ 2 - K ^ 2
    have first : ∀ r ∈ chartDomain u y, ∀ e, dirDeriv e (fun r => -Real.log (D r)) r =
        -(2 * Real.exp (A r) ^ 2 / D r) * dirDeriv e A r := fun r hr e => by
      have h := (((((hA.contDiffAt (hΩ.mem_nhds hr)).differentiableAt
        (by simp)).hasFDerivAt.exp).pow 2).sub_const (K ^ 2)).log (sub_pos.2 (hlow _ hr.2)).ne' |>.neg
      show fderiv ℝ (fun r => -Real.log (D r)) r e = _
      erw [h.fderiv]
      simp [dirDeriv, D]
      ring
    have second : ∀ e, dirDeriv e (dirDeriv e fun r => -Real.log (D r)) v =
        -(2 * Real.exp (A v) ^ 2 / D v) * dirDeriv e (dirDeriv e A) v +
          4 * K ^ 2 * Real.exp (A v) ^ 2 / D v ^ 2 * dirDeriv e A v ^ 2 := fun e => by
      have h1 :=
        (((hA.contDiffAt (hΩ.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt.exp).pow 2
      have h2 := ((h1.const_mul 2).mul ((hasDerivAt_inv (sub_pos.2 hv').ne').comp_hasFDerivAt v
        (h1.sub_const (K ^ 2)))).neg
      have h3 := ((contDiffAt_dirDeriv (e := e) (m := 1) (hA.contDiffAt (hΩ.mem_nhds hv))
        (by norm_cast)).differentiableAt (by norm_num)).hasFDerivAt
      have h := (h2.mul h3).congr_of_eventuallyEq
        (f₁ := dirDeriv e fun r => -Real.log (D r))
        (mem_of_superset (hΩ.mem_nhds hv) fun r hr => by
          simpa [D, div_eq_mul_inv] using first r hr e)
      show fderiv ℝ (dirDeriv e fun r => -Real.log (D r)) v e = _
      rw [h.fderiv]
      have hne : Real.exp (A v) ^ 2 - K ^ 2 ≠ 0 := (sub_pos.2 hv').ne'
      simp [dirDeriv, D]
      field_simp
      ring
    show 0 ≤ complexLaplacian (fun r => -Real.log (D r)) v
    have hL := laplacian_chartHeight hu hv
    obtain ⟨ax, ay, q1, q2⟩ := chartEquations hu hv
    set f := dirDeriv 1 (chartPoint u y) v
    set p := chartPoint u y v
    have hp : p 2 = 0 := h0 _ hv.2
    obtain ⟨c1, -⟩ := two_and_levelDeriv p f
    obtain ⟨c2, -⟩ := two_and_levelDeriv p (dirDeriv Complex.I (chartPoint u y) v)
    have z2 : ∀ e, dirDeriv e (chartPoint u y) v 2 = 0 := fun e => by
      rw [← (dirDeriv_height_level hu hv e).1]
      have hH : (fun w => chartPoint u y w 2) =ᶠ[𝓝 v] fun _ => (0 : ℝ) :=
        mem_of_superset (hΩ.mem_nhds hv) fun w hw => h0 _ hw.2
      simp [dirDeriv, hH.fderiv_eq]
    rw [z2, ← neg_neg (form p fun _ => f), ← ay] at c1
    rw [z2, q1, q2, ← ax] at c2
    have hlev : level₃ p * Real.exp (A v) = K := level_mul_exp_eq hu h0 hv.2 hz₁
    have hq := sq_zeta p
    rw [hp] at hq
    have hst : stretch p = 1 := by simp [stretch, hp]
    rw [hst] at c1 c2 hL
    simp only [complexLaplacian] at hL ⊢
    rw [second, second]
    have hne : D v ≠ 0 := (sub_pos.2 hv').ne'
    rw [show dirDeriv Complex.I (dirDeriv Complex.I A) v = 2 * 1 *
      (frameCoord₁ p f ^ 2 + frameCoord₂ p f ^ 2) - dirDeriv 1 (dirDeriv 1 A) v by linarith]
    refine le_of_eq ?_
    simp only [D] at hne ⊢
    field_simp
    rw [← hlev]
    linear_combination (-(4 * Real.exp (A v) ^ 4)) * ((frameCoord₁ p f ^ 2 + frameCoord₂ p f ^ 2) *
        hq + (zetaRe p * frameCoord₁ p f + zetaIm p * frameCoord₂ p f -
          level₃ p * dirDeriv 1 A v) * c2 +
        (zetaRe p * frameCoord₂ p f - zetaIm p * frameCoord₁ p f +
          level₃ p * dirDeriv Complex.I A v) * c1)
  obtain ⟨z₀, hz₀, hmax⟩ := u.exists_forall_le (hsub.continuousOn (isOpen_interior_of_isCurve hu))
    hz₁ fun q hq => by
      obtain ⟨C, m, he⟩ := hpos q hq
      set R := Real.exp (u.map z₁).1 ^ 2
      filter_upwards [he.eventually_height (max (u.map z₁).1 0)] with z hz hzq
      have hlt := hz hzq
      simp at hlt
      have hmono : Real.exp (u.map z₁).1 < Real.exp (u.map z).1 := Real.exp_lt_exp.2 hlt.1
      refine neg_lt_neg (Real.log_lt_log (sub_pos.2 (hlow z₁ hz₁)) ?_)
      nlinarith [Real.exp_pos (u.map z₁).1]
  refine not_height_const hu (u.map z₀).1 fun z hz => Real.exp_injective ?_
  have h := eq_of_subharmonic_max hu hsub hz₀ hmax hz
  have h' := Real.log_injOn_pos (sub_pos.2 (hlow z hz)) (sub_pos.2 (hlow z₀ hz₀)) (neg_inj.1 h)
  exact (sq_eq_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).1 (sub_left_inj.1 h')

/-- **A curve with positive ends at the circle lies in a translate of the plane.** -/
theorem exists_subset_translate_plane
    (hend : ∀ p ∈ u.punctures, ∃ m, u.IsEnd form p 1 (range circle) m) :
    ∃ c : ℝ, (u.shift c).image ⊆ range planeFun := by
  have h0 : ∀ z ∈ u.interior, (u.map z).2 2 = 0 := fun z hz =>
    two_eq_zero hu (fun p hp => ⟨1, hend p hp⟩) hz
  obtain ⟨z₁, hz₁, -⟩ := hu.2.2.2.2.2.2.2
  have hl := level_pos hu h0 (fun p hp => ⟨_, hend p hp⟩) hz₁
  set K := level₃ (u.map z₁).2 * Real.exp (u.map z₁).1
  have hK : 0 < K := mul_pos hl (Real.exp_pos _)
  refine ⟨-Real.log K, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨_, (planeFun_eq_iff _ _).2 ⟨?_, rfl⟩⟩
  have e : level₃ (u.map z).2 * Real.exp (u.map z).1 = K := level_mul_exp_eq hu h0 hz hz₁
  have hlev : level₃ (u.map z).2 = (1 - radiusSq (u.map z).2) / (1 + radiusSq (u.map z).2) := by
    rw [level₃, h0 z hz, root_zero, one_mul]
  apply Complex.ext
  · show (1 - radiusSq (u.map z).2) / (1 + radiusSq (u.map z).2) -
      Real.exp (-((u.map z).1 + -Real.log K)) = 0
    rw [← hlev, neg_add, neg_neg, Real.exp_add, Real.exp_log hK, ← e, Real.exp_neg]
    field_simp
    ring
  · exact h0 z hz

end EmbeddedContact.Hyperboloid

end
