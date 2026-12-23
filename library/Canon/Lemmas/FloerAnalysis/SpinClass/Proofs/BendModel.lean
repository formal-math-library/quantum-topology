/-
A field along which the model of a bend increases, with linear critical points and explicit
curves in the planes of the two ovals.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendOvals

/-!
# The field of a bend

The height of the model of a bend increases along `(u, v, w) ↦ ((u ^ 2 - 1) / 2, v, -w)`.  In the
coordinate `ξ = (σ u - 1) / (σ u + 1)` the field is linear about either critical point
`(σ, 0, 0)`, and in the plane of the oval of the sign `σ` the curves of `σ` times the field are
`ξ = ξ₀ e ^ t`, `y = y₀ e ^ t`.  So the curves that leave the lower critical point meet the level
just in the one oval, and those that end in the upper one just in the other.

## Main results

* `FloerAnalysis.BendLevel.fderiv_height_climb_pos`: the height increases along the field.
* `FloerAnalysis.BendLevel.exists_axisChart`: the field is linear about the critical points.
* `FloerAnalysis.BendLevel.exists_curve_from_ovalLoop`: the curve from an oval to its point.
* `FloerAnalysis.BendLevel.exists_curve_to_ovalLoop`: the curve from near the point to the oval.
-/

noncomputable section

open Real Set Filter Canon Canon.BirthModel
open scoped ContDiff Topology

namespace FloerAnalysis.BendLevel

/-- The field along which the model of a bend increases. -/
def climb (p : Space) : Space := !₂[(p 0 ^ 2 - 1) / 2, p 1, -p 2]

/-- The field is smooth. -/
theorem contDiff_climb : ContDiff ℝ ∞ climb := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [climb] <;> fun_prop

/-- The field vanishes at the two critical points. -/
theorem climb_axisPoint {σ : ℝ} (hσ : σ ^ 2 = 1) : climb (axisPoint σ) = 0 := by
  ext i
  fin_cases i <;> simp [climb, axisPoint, hσ]

/-- The height increases along the field off the two critical points. -/
theorem fderiv_height_climb_pos {p : Space} (hp : p ≠ axisPoint 1) (hp' : p ≠ axisPoint (-1)) :
    0 < fderiv ℝ (height 1 (-1) 0) p (climb p) := by
  have h := fderiv_height_field_pos (s := 1) (s' := -1) (one_pow 2) (by norm_num)
    (left_mem_Icc.2 zero_le_one) hp hp'
  set e : Space := !₂[0, p 1, -p 2] with he
  have hsum : climb p = (2 : ℝ)⁻¹ • (field 1 (-1) p + e) := by
    ext i
    fin_cases i <;> simp [climb, field, e] <;> ring
  suffices 0 ≤ fderiv ℝ (height 1 (-1) 0) p e by
    rw [hsum, map_smul, map_add, smul_eq_mul]
    positivity
  have hH : fderiv ℝ (height 1 (-1) 0) p e =
      -2 * p 0 * fderiv ℝ cutoff p e + 2 * (p 1 ^ 2 + p 2 ^ 2) := by
    rw [(hasFDerivAt_height 1 (-1) 0 p).fderiv]
    simp [e]
    ring
  rw [hH]
  by_cases hflat : ‖p‖ ^ 2 < 1024 ∨ 2048 < ‖p‖ ^ 2
  · rw [fderiv_cutoff_eq_zero hflat]
    simp
    positivity
  push Not at hflat
  have hN : HasFDerivAt (fun q : Space => 2 - ‖q‖ ^ 2 / 1024)
      (-((2 : ℝ) / 1024) • innerSL ℝ p) p := by
    refine ((((hasStrictFDerivAt_norm_sq p).hasFDerivAt).mul_const
      (1024 : ℝ)⁻¹).const_sub 2).congr_fderiv ?_
    ext q; simp; ring
  have hd := ((smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)).hasDerivAt
    (x := 2 - ‖p‖ ^ 2 / 1024)).comp_hasFDerivAt p hN
  rw [show fderiv ℝ cutoff p = _ from hd.fderiv]
  set D := deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024)
  have hD0 : 0 ≤ D := smoothTransition.monotone.deriv_nonneg
  have hD : D ≤ 2 := deriv_smoothTransition_le_two _
  have hpe : inner ℝ p e = p 1 ^ 2 - p 2 ^ 2 := by
    simp [e, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hpe]
  have hu : |p 0| ≤ 46 := abs_le_of_sq_le_sq
    (by nlinarith [norm_sq_eq p, planeSq_nonneg p]) (by norm_num)
  have habs : |p 0 * D| ≤ 92 := by
    rw [abs_mul, abs_of_nonneg hD0]
    nlinarith [abs_nonneg (p 0)]
  have hQ : |p 1 ^ 2 - p 2 ^ 2| ≤ p 1 ^ 2 + p 2 ^ 2 :=
    abs_le.2 ⟨by nlinarith [sq_nonneg (p 1)], by nlinarith [sq_nonneg (p 2)]⟩
  have hprod : |p 0 * D * (p 1 ^ 2 - p 2 ^ 2)| ≤ 92 * (p 1 ^ 2 + p 2 ^ 2) := by
    rw [abs_mul]
    gcongr
  nlinarith [(abs_le.1 hprod).1, sq_nonneg (p 1), sq_nonneg (p 2)]

/-- **Linear critical points.**  About the critical point of the sign `σ` the field is linear in
smooth coordinates. -/
theorem exists_axisChart {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ e : OpenPartialHomeomorph Space Space, axisPoint σ ∈ e.source ∧ e (axisPoint σ) = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ p ∈ e.source, fderiv ℝ e p (climb p) = !₂[σ * e p 0, e p 1, -e p 2] := by
  have hinv : ∀ p : Space, 0 < σ * p 0 + 1 → (σ * p 0 - 1) / (σ * p 0 + 1) < 1 := fun p hp => by
    rw [div_lt_one hp]; linarith
  have hback : ∀ y : Space, y 0 < 1 →
      0 < σ * (σ * ((1 + y 0) / (1 - y 0))) + 1 := fun y hy => by
    rw [← mul_assoc, ← pow_two, hσ, one_mul, div_add_one (by linarith)]
    exact div_pos (by linarith) (by linarith)
  let e : OpenPartialHomeomorph Space Space :=
    { toFun := fun p => !₂[(σ * p 0 - 1) / (σ * p 0 + 1), p 1, p 2]
      invFun := fun y => !₂[σ * ((1 + y 0) / (1 - y 0)), y 1, y 2]
      source := {p | 0 < σ * p 0 + 1}
      target := {y | y 0 < 1}
      map_source' := fun p hp => by simpa using hinv p hp
      map_target' := fun y hy => by simpa using hback y hy
      left_inv' := fun p hp => by
        replace hp : 0 < σ * p 0 + 1 := hp
        ext i
        fin_cases i <;> simp
        field_simp
        ring_nf
        linear_combination 2 * p 0 * hσ
      right_inv' := fun y hy => by
        replace hy : y 0 < 1 := hy
        have h1 : 1 - y 0 ≠ 0 := by linarith
        ext i
        fin_cases i <;> simp
        rw [← mul_assoc, ← pow_two, hσ, one_mul]
        field_simp
        ring
      open_source := isOpen_lt continuous_const (by fun_prop)
      open_target := isOpen_lt (by fun_prop) continuous_const
      continuousOn_toFun := by
        refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
        fin_cases i <;> simp <;> fun_prop (disch := exact fun p hp => ne_of_gt hp)
      continuousOn_invFun := by
        refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
        fin_cases i <;> simp <;>
          fun_prop (disch := exact fun y (hy : y 0 < 1) => sub_ne_zero.2 hy.ne') }
  have hcd : ContDiffOn ℝ ∞ e e.source := by
    refine contDiffOn_piLp' 2 fun i => ?_
    fin_cases i <;> simp [e] <;> fun_prop (disch := exact fun p hp => ne_of_gt hp)
  refine ⟨e, ?_, ?_, hcd, ?_, fun p hp => ?_⟩
  · show 0 < σ * axisPoint σ 0 + 1
    simp [axisPoint]
    nlinarith
  · ext i
    fin_cases i <;> simp [e, axisPoint, ← pow_two, hσ]
  · refine contDiffOn_piLp' 2 fun i => ?_
    fin_cases i <;> simp [e] <;>
      fun_prop (disch := exact fun y (hy : y 0 < 1) => sub_ne_zero.2 hy.ne')
  · replace hp : 0 < σ * p 0 + 1 := hp
    have hd := ((hcd.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => p + t • climb p) (climb p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (climb p)).const_add p
    have hcomp : HasDerivAt (fun t : ℝ => e (p + t • climb p)) (fderiv ℝ e p (climb p)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := (e : Space → Space)) (0 : ℝ) (by simpa using hd) hline
    ext i
    have h1 : HasDerivAt (fun t : ℝ => e (p + t • climb p) i) (fderiv ℝ e p (climb p) i) 0 :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hcomp
    refine h1.unique ?_
    have hco : ∀ j, HasDerivAt (fun t : ℝ => (p + t • climb p) j) (climb p j) 0 := fun j =>
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hline
    fin_cases i
    · refine ((((hco 0).const_mul σ).sub_const 1).div (((hco 0).const_mul σ).add_const 1)
        (by simpa using hp.ne')).congr_deriv ?_
      simp [e, climb]
      field_simp
      ring_nf
      linear_combination (-2 * p 0 ^ 2 * σ) * hσ
    · refine (hco 1).congr_deriv ?_
      simp [e, climb]
    · refine (hco 2).congr_deriv ?_
      simp [e, climb]

/-- The curve in the plane of the oval with the sign `σ` in the coordinate `i` that has the
parameters `ξ` and `y` at the time `0`. -/
def planeCurve (σ : ℝ) (i : Fin 3) (ξ y t : ℝ) : Space :=
  WithLp.toLp 2 fun j =>
    if j = 0 then σ * ((1 + ξ * exp t) / (1 - ξ * exp t)) else if j = i then y * exp t else 0

variable {σ : ℝ} {i : Fin 3}

/-- The coordinates of the curve. -/
theorem planeCurve_apply (hi : i ≠ 0) (ξ y t : ℝ) :
    planeCurve σ i ξ y t 0 = σ * ((1 + ξ * exp t) / (1 - ξ * exp t)) ∧
      planeCurve σ i ξ y t i = y * exp t ∧ ∀ j, j ≠ 0 → j ≠ i → planeCurve σ i ξ y t j = 0 := by
  refine ⟨?_, ?_, fun j h0 hji => ?_⟩ <;> simp [planeCurve, *]

/-- The curve solves the equation of `σ` times the field. -/
theorem hasDerivAt_planeCurve (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) {ξ y t : ℝ}
    (hξ : ξ * exp t < 1) :
    HasDerivAt (planeCurve σ i ξ y) (σ • climb (planeCurve σ i ξ y t)) t := by
  have hne : 1 - ξ * exp t ≠ 0 := by linarith
  have he : HasDerivAt (fun r => ξ * exp r) (ξ * exp t) t := (hasDerivAt_exp t).const_mul ξ
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (f' := fun j => (σ • climb (planeCurve σ i ξ y t)) j) (hasDerivAt_pi.2 fun j => ?_))
  have hq : HasDerivAt (fun r => σ * ((1 + ξ * exp r) / (1 - ξ * exp r))) _ t :=
    (((he.const_add 1).div (he.const_sub 1) hne)).const_mul σ
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp [climb, planeCurve] <;>
    first
      | exact hasDerivAt_const _ _
      | exact (hasDerivAt_exp t).const_mul y
      | (refine (by simpa using hq : HasDerivAt _ _ t).congr_deriv ?_
         field_simp
         ring)

/-- A bound for the norm of a point of the plane of an oval. -/
theorem norm_le_of_plane (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) {p : Space}
    (hj : ∀ j, j ≠ 0 → j ≠ i → p j = 0) (hu : |p 0| ≤ 2) (hy : |p i| ≤ 8) : ‖p‖ ≤ 9 := by
  have h0 : p 0 ^ 2 ≤ 4 := by nlinarith [sq_abs (p 0), abs_nonneg (p 0)]
  have h1 : p i ^ 2 ≤ 64 := by nlinarith [sq_abs (p i), abs_nonneg (p i)]
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  rw [norm_sq_eq, planeSq]
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [hj 2 (by decide) (by decide)]; nlinarith
  · rw [hj 1 (by decide) (by decide)]; nlinarith

/-- A curve of `σ` times the field with a limit in the plane at `-∞` runs in the plane. -/
theorem eq_zero_of_tendsto_atBot (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) {γ : ℝ → Space} {T : ℝ}
    (hγ : ∀ t ≤ T, HasDerivAt γ (σ • climb (γ t)) t) {L : Space}
    (hlim : Tendsto γ atBot (𝓝 L)) {t : ℝ} (ht : t ≤ T) {j : Fin 3} (h0 : j ≠ 0) (hji : j ≠ i) :
    γ t j = 0 := by
  set G : ℝ → ℝ := fun r => γ r j * exp r
  have hd : ∀ r ≤ T, HasDerivAt G 0 r := fun r hr => by
    refine (((EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r (hγ r hr)).mul
      (hasDerivAt_exp r)).congr_deriv ?_
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp_all [climb]
  have hconst : ∀ r ≤ t, G t = G r := fun r hr =>
    constant_of_has_deriv_right_zero
      (fun s hs => (hd s (hs.2.trans ht)).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (hs.2.le.trans ht)).hasDerivWithinAt) t ⟨hr, le_rfl⟩
  have hG : Tendsto G atBot (𝓝 0) := by
    simpa using (((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.tendsto L).comp hlim).mul
      tendsto_exp_atBot
  have hG' : Tendsto G atBot (𝓝 (G t)) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_le_atBot t] with r hr using hconst r hr)
  exact (mul_eq_zero.1 (tendsto_nhds_unique hG' hG)).resolve_right (exp_pos t).ne'

/-- The parameter of a point of the plane. -/
theorem planeCurve_zero (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) {p : Space}
    (hj : ∀ j, j ≠ 0 → j ≠ i → p j = 0) (hp : 0 < σ * p 0 + 1) :
    planeCurve σ i ((σ * p 0 - 1) / (σ * p 0 + 1)) (p i) 0 = p ∧
      (σ * p 0 - 1) / (σ * p 0 + 1) < 1 := by
  have hσ : σ ^ 2 = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hi : i ≠ 0 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  refine ⟨?_, (div_lt_one hp).2 (by linarith)⟩
  obtain ⟨ha, hb, hc⟩ :=
    planeCurve_apply (σ := σ) hi ((σ * p 0 - 1) / (σ * p 0 + 1)) (p i) 0
  ext j
  by_cases h0 : j = 0
  · subst h0
    rw [ha, exp_zero, mul_one]
    field_simp
    ring_nf
    linear_combination 2 * p 0 * hσ
  by_cases hji : j = i
  · subst hji
    rw [hb, exp_zero, mul_one]
  · rw [hc j h0 hji, hj j h0 hji]

/-- **From the oval to its point.**  Through each point of an oval runs a curve of `σ` times the
field which backwards stays in the ball of radius `32` and tends to the critical point. -/
theorem exists_curve_from_ovalLoop (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) (u : Circle) :
    ∃ γ : ℝ → Space, γ 0 = ovalLoop σ i u ∧ Tendsto γ atBot (𝓝 (axisPoint σ)) ∧
      ∀ t ≤ 0, ‖γ t‖ ≤ 32 ∧ HasDerivAt γ (σ • climb (γ t)) t := by
  have hσ : σ ^ 2 = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hi : i ≠ 0 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  obtain ⟨hlev, hu, hj⟩ := ovalLoop_spec h u
  set p := ovalLoop σ i u
  obtain ⟨hp0, hξ1⟩ := planeCurve_zero h hj (by linarith [hu.1])
  set ξ := (σ * p 0 - 1) / (σ * p 0 + 1)
  have h3 : √3 ≤ 2 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]
  have hξm : -1 ≤ ξ := by
    rw [le_div_iff₀ (by linarith [hu.1])]; linarith [hu.1]
  have hξp : ξ ≤ 1 / 3 := by
    rw [div_le_iff₀ (by linarith [hu.1])]; linarith [hu.2]
  have hpi : |p i| ≤ 8 :=
    ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le p i)).trans
      (norm_ovalDisc_le hσ i (u : ℂ))
  refine ⟨planeCurve σ i ξ (p i), hp0, ?_, fun t ht => ?_⟩
  · have h0 : Tendsto (fun t => ξ * exp t) atBot (𝓝 0) := by
      simpa using tendsto_exp_atBot.const_mul ξ
    have h1 : Tendsto (fun t => (1 + ξ * exp t) / (1 - ξ * exp t)) atBot (𝓝 1) := by
      simpa [Pi.div_def] using (h0.const_add 1).div (h0.const_sub 1) (by norm_num)
    have h2 : Tendsto (fun t => p i * exp t) atBot (𝓝 0) := by
      simpa using tendsto_exp_atBot.const_mul (p i)
    refine ((PiLp.continuous_toLp 2 _).tendsto ![σ, 0, 0]).comp (tendsto_pi_nhds.2 fun j => ?_)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp <;>
      first
        | exact tendsto_const_nhds
        | exact h1
        | exact h2
  have hexp : exp t ≤ 1 := exp_le_one_iff.2 ht
  have hξt : ξ * exp t ≤ 1 / 3 := by
    rcases le_total 0 ξ with h0 | h0
    · exact (mul_le_of_le_one_right h0 hexp).trans hξp
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 (exp_pos t).le).trans (by norm_num)
  have hξt' : -1 ≤ ξ * exp t := by nlinarith [exp_pos t]
  refine ⟨?_, hasDerivAt_planeCurve h (by linarith)⟩
  obtain ⟨ha, hb, hc⟩ := planeCurve_apply (σ := σ) hi ξ (p i) t
  refine (norm_le_of_plane h hc ?_ ?_).trans (by norm_num)
  · rw [ha, abs_mul, show |σ| = 1 by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num, one_mul,
      abs_div, abs_of_nonneg (show 0 ≤ 1 + ξ * exp t by linarith),
      abs_of_pos (show 0 < 1 - ξ * exp t by linarith), div_le_iff₀ (by linarith)]
    linarith
  · rw [hb, abs_mul, abs_of_pos (exp_pos t)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hexp).trans hpi

/-- **From near the point to the oval.**  Forwards from a point of the plane near the critical
point, other than it, a curve of `σ` times the field reaches the oval inside the ball of radius
`32`. -/
theorem exists_curve_to_ovalLoop (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) {p : Space}
    (hj : ∀ j, j ≠ 0 → j ≠ i → p j = 0) (hnear : ‖p - axisPoint σ‖ ≤ 1 / 10)
    (hne : p ≠ axisPoint σ) :
    ∃ (γ : ℝ → Space) (τ : ℝ), 0 ≤ τ ∧ γ 0 = p ∧ γ τ ∈ range (ovalLoop σ i) ∧
      ∀ t ∈ Icc 0 τ, ‖γ t‖ ≤ 32 ∧ HasDerivAt γ (σ • climb (γ t)) t := by
  have hσ : σ ^ 2 = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hi : i ≠ 0 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hp0 : |σ * p 0 - 1| ≤ 1 / 10 := by
    have h1 := ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le (p - axisPoint σ) 0)).trans hnear
    simp only [PiLp.sub_apply, axisPoint] at h1
    calc |σ * p 0 - 1| = |σ * (p 0 - σ)| := by rw [mul_sub, ← pow_two, hσ]
      _ = |p 0 - σ| := by
        rw [abs_mul]; rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
      _ ≤ 1 / 10 := by simpa using h1
  have hpi : |p i| ≤ 1 / 10 := by
    have h1 := ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le (p - axisPoint σ) i)).trans hnear
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simpa [axisPoint] using h1
  obtain ⟨hl, hr⟩ := abs_le.1 hp0
  obtain ⟨hγ0, -⟩ := planeCurve_zero h hj (by linarith)
  set ξ := (σ * p 0 - 1) / (σ * p 0 + 1) with hξ
  set y := p i
  set c := (√3 - 1) / (√3 + 1)
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3' : (17 / 10 : ℝ) ≤ √3 ∧ √3 ≤ 2 := by
    constructor <;> nlinarith [sqrt_nonneg 3]
  have hc : 0 < c ∧ c < 1 := ⟨div_pos (by linarith) (by linarith),
    (div_lt_one (by linarith)).2 (by linarith)⟩
  have hξc : |ξ| ≤ c := by
    rw [hξ, abs_div, abs_of_pos (show 0 < σ * p 0 + 1 by linarith), div_le_div_iff₀ (by linarith)
      (by linarith)]
    nlinarith
  -- the time until which the curve stays between the ends of the oval and below height two
  obtain ⟨T, hT0, hT, hTend⟩ : ∃ T, 0 ≤ T ∧
      (∀ t ≤ T, -1 ≤ ξ * exp t ∧ ξ * exp t ≤ c ∧ |y * exp t| ≤ 2) ∧
      (ξ * exp T = -1 ∨ ξ * exp T = c ∨ |y * exp T| = 2) := by
    have hyξ : ξ ≠ 0 ∨ y ≠ 0 := by
      by_contra! hzero
      refine hne ?_
      rw [← hγ0, hzero.1, hzero.2]
      ext j
      fin_cases j <;> simp [planeCurve, axisPoint]
    set m := max (max (-ξ) (ξ / c)) (|y| / 2)
    have hm0 : 0 < m := by
      rcases hyξ with h0 | h0
      · rcases lt_or_gt_of_ne h0 with h1 | h1
        · exact lt_max_of_lt_left (lt_max_of_lt_left (by linarith))
        · exact lt_max_of_lt_left (lt_max_of_lt_right (div_pos h1 hc.1))
      · exact lt_max_of_lt_right (div_pos (abs_pos.2 h0) two_pos)
    have hm1 : m ≤ 1 := max_le (max_le (by linarith [neg_le_abs ξ, hc.2])
      ((div_le_one hc.1).2 (by linarith [le_abs_self ξ]))) (by linarith)
    refine ⟨-log m, neg_nonneg.2 (log_nonpos hm0.le hm1), fun t ht => ?_, ?_⟩
    · have hmt : m * exp t ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (exp_le_exp.2 ht) hm0.le
        rwa [exp_neg, exp_log hm0, mul_inv_cancel₀ hm0.ne'] at this
      have hle : ∀ a, a ≤ m → a * exp t ≤ 1 := fun a ha =>
        (mul_le_mul_of_nonneg_right ha (exp_pos t).le).trans hmt
      refine ⟨?_, ?_, ?_⟩
      · have := hle (-ξ) ((le_max_left _ _).trans (le_max_left _ _))
        linarith
      · have := hle (ξ / c) ((le_max_right _ _).trans (le_max_left _ _))
        rwa [div_mul_eq_mul_div, div_le_one hc.1] at this
      · have := hle (|y| / 2) (le_max_right _ _)
        rw [abs_mul, abs_of_pos (exp_pos t)]
        linarith
    · rw [exp_neg, exp_log hm0]
      rcases max_choice (max (-ξ) (ξ / c)) (|y| / 2) with e | e
      · rcases max_choice (-ξ) (ξ / c) with e' | e'
        · have he : m = -ξ := e.trans e'
          left
          rw [he, mul_inv_eq_iff_eq_mul₀ (by linarith)]
          ring
        · have he : m = ξ / c := e.trans e'
          right; left
          rw [he, inv_div, mul_div_assoc']
          rw [he] at hm0
          exact mul_div_cancel_left₀ c fun h0 => by simp [h0] at hm0
      · have he : m = |y| / 2 := e
        right; right
        rw [abs_mul, abs_inv, abs_of_pos hm0, he]
        rw [he] at hm0
        field_simp
        exact div_self (ne_of_gt (by linarith))
  set γ := planeCurve σ i ξ y
  have hco := fun t => planeCurve_apply (σ := σ) hi ξ y t
  have hden : ∀ t ≤ T, ξ * exp t < 1 := fun t ht => by linarith [(hT t ht).2.1, hc.2]
  have hU : ∀ t ≤ T, σ * γ t 0 ∈ Icc 0 √3 := fun t ht => by
    obtain ⟨a, b, -⟩ := hT t ht
    rw [(hco t).1, ← mul_assoc, ← pow_two, hσ, one_mul]
    have hd : 0 < 1 - ξ * exp t := by linarith [hden t ht]
    refine ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).2 ?_⟩
    have := (le_div_iff₀ (show 0 < √3 + 1 by linarith)).1 b
    linarith
  have hn : ∀ t ≤ T, ‖γ t‖ ≤ 9 := fun t ht => by
    refine norm_le_of_plane h (hco t).2.2 ?_ (by rw [(hco t).2.1]; linarith [(hT t ht).2.2])
    obtain ⟨a, b⟩ := hU t ht
    rw [abs_le]
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> constructor <;> linarith
  -- along the curve `σ` times the height
  set g : ℝ → ℝ := fun t => (σ * γ t 0) ^ 3 / 3 - σ * γ t 0 + γ t i ^ 2
  have hH : ∀ t ≤ T, height 1 (-1) 0 (γ t) = σ * g t := fun t ht => by
    rw [height, coeff, cutoff_eq_one (by nlinarith [hn t ht, norm_nonneg (γ t)])]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2 : γ t 2 = 0 := (hco t).2.2 2 (by decide) (by decide)
      simp [g, h2]; ring
    · have h1 : γ t 1 = 0 := (hco t).2.2 1 (by decide) (by decide)
      simp [g, h1]; ring
  have hg0 : g 0 ≤ 0 := by
    simp only [g, hγ0]
    have hU0 : (81 / 100 : ℝ) ≤ (σ * p 0) * (σ * p 0) ∧ (σ * p 0) * (σ * p 0) ≤ 121 / 100 := by
      constructor <;> nlinarith
    have hy2 : y ^ 2 ≤ 1 / 100 := by nlinarith [sq_abs y, abs_nonneg y]
    nlinarith
  have hgT : 0 ≤ g T := by
    obtain ⟨hUa, hUb⟩ := hU T le_rfl
    rcases hTend with he | he | he
    · have h0 : γ T 0 = 0 := by rw [(hco T).1, he]; norm_num
      simp [g, h0, sq_nonneg]
    · have h0 : σ * γ T 0 = √3 := by
        rw [(hco T).1, he, ← mul_assoc, ← pow_two, hσ, one_mul]
        simp only [c]
        field_simp
        ring
      simp only [g, h0, show √3 ^ 3 / 3 - √3 = 0 by linear_combination (√3 / 3) * h3]
      positivity
    · have h1 : γ T i ^ 2 = 4 := by rw [(hco T).2.1, ← sq_abs, he]; norm_num
      simp only [g, h1]
      nlinarith [pow_nonneg hUa 3]
  have hcont : ContinuousOn g (Icc 0 T) := by
    have hγc : ∀ j, ContinuousOn (fun t => γ t j) (Icc 0 T) := fun j =>
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp_continuousOn fun t ht =>
        (hasDerivAt_planeCurve h (hden t ht.2)).continuousAt.continuousWithinAt
    exact ((((hγc 0).const_smul σ).pow 3).div_const 3 |>.sub ((hγc 0).const_smul σ)).add
      ((hγc i).pow 2)
  obtain ⟨τ, hτ, hgτ⟩ := intermediate_value_Icc hT0 hcont ⟨hg0, hgT⟩
  refine ⟨γ, τ, hτ.1, hγ0, mem_range_ovalLoop h ?_ (hco τ).2.2 (hU τ hτ.2), fun t ht =>
    ⟨(hn t (ht.2.trans hτ.2)).trans (by norm_num),
      hasDerivAt_planeCurve h (hden t (ht.2.trans hτ.2))⟩⟩
  rw [hH τ hτ.2, hgτ, mul_zero]

end FloerAnalysis.BendLevel

end
