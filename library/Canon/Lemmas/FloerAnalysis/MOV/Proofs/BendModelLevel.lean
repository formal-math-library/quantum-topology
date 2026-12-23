/-
The level of a bend without its two ovals is the flat level without a point.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendModelDrift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The level of a bend without its ovals

The flow of `BendLevel.drift` keeps the zero level of the model of a birth and fixes its two
ovals; far from the axis it is radial in the coordinates of the graph, and every orbit of the
level off the ovals gets there, as `rim` rises along it and stays bounded otherwise. So the
radial lines of the plane, continued backwards by the flow, give a smooth bijection of the flat
level without the origin onto the level of the bend without the ovals, which is the identity
far out: the connected sum with a torus carrying two curves that meet once.

## Main results

* `FloerAnalysis.BendLevel.exists_levelMaps`: the bijection and its inverse.
-/

noncomputable section

open Real Set Filter Canon Canon.BirthModel Bridge.Stable
open scoped ContDiff Topology

namespace FloerAnalysis.BendLevel

/-- The zero level of the model with the birth. -/
def bentLevel : Set Space := {p | height 1 (-1) 0 p = 0}

/-- The zero level of the model without critical points. -/
def flatLevel : Set Space := {p | flat 1 (-1) p = 0}

/-- The point of the flat level whose plane coordinates are those of `p` times `e ^ t`. -/
def dilate (t : ℝ) (p : Space) : Space := graphPoint (exp t * p 1, exp t * p 2)

theorem contDiff_dilate : ContDiff ℝ ∞ fun q : ℝ × Space => dilate q.1 q.2 := by
  refine contDiff_piLp' 2 fun i => ?_
  have := contDiff_cubicRoot
  have := contDiff_exp (n := ∞)
  have h1 : ContDiff ℝ ∞ fun q : ℝ × Space => exp q.1 * q.2 1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun q : ℝ × Space => exp q.1 * q.2 2 := by fun_prop
  fin_cases i <;> simp only [dilate, graphPoint] <;>
    first
      | exact h1
      | exact h2
      | exact contDiff_cubicRoot.comp ((h1.pow 2).sub (h2.pow 2)).neg

@[simp] theorem planeSq_dilate (t : ℝ) (p : Space) :
    planeSq (dilate t p) = exp t ^ 2 * planeSq p := by
  simp [planeSq, dilate, graphPoint]; ring

theorem dilate_dilate (s t : ℝ) (p : Space) : dilate s (dilate t p) = dilate (s + t) p := by
  simp [dilate, graphPoint, exp_add, mul_assoc]

/-- A dilated point lies on the flat level. -/
theorem dilate_mem_flatLevel (t : ℝ) (p : Space) : dilate t p ∈ flatLevel :=
  (flat_eq_zero_iff _).2 rfl

/-- On the flat level dilation by `1` is the identity. -/
theorem dilate_zero {p : Space} (hp : p ∈ flatLevel) : dilate 0 p = p := by
  simpa [dilate] using ((flat_eq_zero_iff p).1 hp).symm

/-- A bound for the first coordinate on either level above the middle of the plane. -/
theorem norm_sq_le_of_level {p : Space} (hp : p ∈ bentLevel ∪ flatLevel)
    (hr : planeSq p ≤ 3844) : ‖p‖ ^ 2 ≤ 4420 := by
  have hc : ∃ c ∈ Icc (-1 : ℝ) 1, p 0 ^ 3 / 3 + c * p 0 + (p 1 ^ 2 - p 2 ^ 2) = 0 := by
    rcases hp with hp | hp
    · refine ⟨coeff 0 p, ?_, ?_⟩
      · have := cutoff_mem_Icc p
        constructor <;> simp only [coeff] <;> linarith [this.1, this.2]
      · simp [bentLevel, height] at hp; linarith
    · refine ⟨1, by norm_num, ?_⟩
      simp [flatLevel, flat] at hp; linarith
  obtain ⟨c, ⟨hc1, hc2⟩, he⟩ := hc
  unfold planeSq at hr
  have hu : |p 0| ≤ 24 := by
    rcases le_total 0 (p 0) with h0 | h0
    · rw [abs_of_nonneg h0]
      by_contra! h
      nlinarith [mul_le_mul h.le h.le (by norm_num) h0, sq_nonneg (p 1), sq_nonneg (p 2)]
    · rw [abs_of_nonpos h0]
      by_contra! h
      nlinarith [mul_le_mul h.le h.le (by norm_num) (neg_nonneg.2 h0), sq_nonneg (p 1),
        sq_nonneg (p 2)]
  rw [norm_sq_eq]
  unfold planeSq
  nlinarith [sq_abs (p 0), abs_nonneg (p 0)]

/-- Far from the axis the two levels agree. -/
theorem mem_bentLevel_iff_of_le {p : Space} (h : 2048 ≤ ‖p‖ ^ 2) :
    p ∈ bentLevel ↔ p ∈ flatLevel := by
  simp [bentLevel, flatLevel, height_zero_eq_flat 1 (-1) h]

/-- Far from the axis the two levels agree. -/
theorem mem_bentLevel_iff {p : Space} (h : 3600 ≤ planeSq p) : p ∈ bentLevel ↔ p ∈ flatLevel :=
  mem_bentLevel_iff_of_le (by nlinarith [norm_sq_eq p, sq_nonneg (p 0)])

/-- The ovals lie near the axis. -/
theorem planeSq_le_of_mem_ovals {p : Space} (hp : p ∈ ovals) : planeSq p ≤ 3600 := by
  obtain ⟨hz, h⟩ := hp
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hu : |p 0| ≤ 2 := by
    rcases h with ⟨-, h0, h1⟩ | ⟨-, h0, h1⟩ <;> rw [abs_le] <;>
      constructor <;> nlinarith [sqrt_nonneg 3]
  have hc := cutoff_mem_Icc p
  obtain ⟨hl, hr⟩ := abs_le.1 hu
  rw [height, coeff] at hz
  have h1 : |(1 - 2 * 0 - 2 * (1 - 0) * cutoff p) * p 0| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_le.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩) hu (abs_nonneg _)
      zero_le_one).trans (by norm_num)
  have h2 : |p 0 ^ 3 / 3| ≤ 3 := by
    rw [abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    nlinarith [pow_le_pow_left₀ (abs_nonneg (p 0)) hu 3]
  have := abs_le.1 h1
  have := abs_le.1 h2
  unfold planeSq
  rcases h with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] at hz ⊢ <;> nlinarith

/-- The radial line solves the equation of the field where that is the outer one. -/
theorem hasDerivAt_dilate {p : Space} {t : ℝ} (h₁ : 3600 ≤ planeSq (dilate t p))
    (h₂ : planeSq (dilate t p) ≤ 3844) :
    HasDerivAt (fun s => dilate s p) (drift (dilate t p)) t := by
  have hN := norm_sq_le_of_level (.inr (dilate_mem_flatLevel t p)) h₂
  rw [drift_eq_outerDrift (by nlinarith [norm_sq_eq (dilate t p), sq_nonneg (dilate t p 0)])
    (by linarith)]
  set a := p 1
  set b := p 2
  set y : ℝ → ℝ := fun s => -((exp s * a) ^ 2 - (exp s * b) ^ 2)
  have he : HasDerivAt exp (exp t) t := hasDerivAt_exp t
  have hy : HasDerivAt y (2 * y t) t := by
    refine (((he.mul_const a).pow 2).sub ((he.mul_const b).pow 2)).neg.congr_deriv ?_
    simp [y]; ring
  set u := cubicRoot (y t)
  have hcr : HasDerivAt cubicRoot (u ^ 2 + 1)⁻¹ (y t) := by
    have hg : HasDerivAt (fun v : ℝ => v ^ 3 / 3 + v) (u ^ 2 + 1) u := by
      refine (((hasDerivAt_pow 3 u).div_const 3).add (hasDerivAt_id u)).congr_deriv ?_
      simp
    exact hg.of_local_left_inverse contDiff_cubicRoot.continuous.continuousAt (by positivity)
      (Eventually.of_forall cubicRoot_spec)
  have h0 := hcr.comp t hy
  refine HasDerivAt.congr_of_eventuallyEq (f := fun s =>
    (!₂[cubicRoot (y s), exp s * a, exp s * b] : Space)) ?_ (Eventually.of_forall fun s => rfl)
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (f' := fun i => outerDrift (dilate t p) i) (hasDerivAt_pi.2 fun i => ?_))
  fin_cases i
  · refine h0.congr_deriv ?_
    have hu : u ^ 3 / 3 + u = y t := cubicRoot_spec _
    simp only [outerDrift, Fin.zero_eta, Matrix.cons_val_zero, show dilate t p 0 = u from rfl]
    field_simp
    linarith
  · simpa [outerDrift, dilate, graphPoint, a, b] using he.mul_const a
  · simpa [outerDrift, dilate, graphPoint, a, b] using he.mul_const b

variable {Θ : ℝ → Space → Space} (h0 : ∀ x, Θ 0 x = x)
  (hd : ∀ t x, HasDerivAt (fun s => Θ s x) (drift (Θ t x)) t)
  (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))

include h0 hd in
/-- Forwards, from beyond squared radius `3600` the flow is radial up to squared radius `3844`. -/
theorem flow_eq_dilate {p : Space} (hp : p ∈ flatLevel) (h₁ : 3600 ≤ planeSq p) {s : ℝ}
    (hs : 0 ≤ s) (h₂ : exp s ^ 2 * planeSq p ≤ 3844) : Θ s p = dilate s p := by
  obtain ⟨K, -, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound
    (contDiff_drift.of_le (by simp)) hasCompactSupport_drift
  have hrange : ∀ t ∈ Icc 0 s, 3600 ≤ planeSq (dilate t p) ∧ planeSq (dilate t p) ≤ 3844 := by
    intro t ht
    rw [planeSq_dilate]
    have h1 : 1 ≤ exp t := one_le_exp ht.1
    refine ⟨by nlinarith [planeSq_nonneg p], le_trans ?_ h₂⟩
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exp_nonneg t) (exp_le_exp.2 ht.2) 2) (planeSq_nonneg p)
  exact ODE_solution_unique (v := fun _ => drift) (fun _ => hK)
    (fun t _ => (hd t p).continuousAt.continuousWithinAt)
    (fun t _ => (hd t p).hasDerivWithinAt)
    (fun t ht => (hasDerivAt_dilate (hrange t ht).1 (hrange t ht).2).continuousAt.continuousWithinAt)
    (fun t ht => (hasDerivAt_dilate (hrange t (Ico_subset_Icc_self ht)).1
      (hrange t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt)
    (by simp [h0, dilate_zero hp]) ⟨hs, le_rfl⟩

include h0 hd in
/-- The flow keeps the zero level. -/
theorem flow_mem_bentLevel {p : Space} (hp : p ∈ bentLevel) (t : ℝ) : Θ t p ∈ bentLevel := by
  have key : ∀ (σ : ℝ), σ ^ 2 = 1 → ∀ q ∈ bentLevel, ∀ t, 0 ≤ t → Θ (σ * t) q ∈ bentLevel := by
    intro σ hσ q hq t ht
    set H := height 1 (-1) 0
    set g : ℝ → ℝ := fun r => H (Θ (σ * r) q) ^ 2 * exp (-4 * r)
    have hg : ∀ r, ∃ d, HasDerivAt g d r ∧ d ≤ 0 := by
      intro r
      obtain ⟨a, ha, hae⟩ := exists_fderiv_height_drift (Θ (σ * r) q)
      have hH := (((contDiff_height 1 (-1) 0).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        r ((hd (σ * r) q).scomp r ((hasDerivAt_id r).const_mul σ)))
      refine ⟨_, (hH.pow 2).mul (((hasDerivAt_id r).const_mul (-4 : ℝ)).exp), ?_⟩
      simp only [map_smul, smul_eq_mul, mul_one, Function.comp_apply, id, hae]
      norm_num
      have hσa : σ * a ≤ 2 := by
        have : |σ * a| ≤ 2 := by
          rw [abs_mul]; rcases sq_eq_one_iff.1 hσ with h | h <;> simp [h, ha]
        exact (le_abs_self _).trans this
      nlinarith [mul_nonneg (sq_nonneg (H (Θ (σ * r) q))) (exp_nonneg (-(4 * r)))]
    have hanti : Antitone g := antitone_of_hasDerivAt_nonpos (f' := fun r => (hg r).choose)
      (fun r => (hg r).choose_spec.1) fun r => (hg r).choose_spec.2
    have h := hanti ht
    have hq' : H q = 0 := hq
    simp only [g, mul_zero, h0, hq'] at h
    have : H (Θ (σ * t) q) ^ 2 * exp (-4 * t) = 0 :=
      le_antisymm (by simpa using h) (by positivity)
    simpa [bentLevel, exp_ne_zero] using this
  rcases le_total 0 t with ht | ht
  · simpa using key 1 (one_pow 2) p hp t ht
  · simpa using key (-1) (by norm_num) p hp (-t) (neg_nonneg.2 ht)

include h0 hadd in
/-- The flow fixes the ovals, so it keeps the points off them. -/
theorem flow_notMem_ovals (hfix : ∀ t x, drift x = 0 → Θ t x = x) {p : Space} (hp : p ∉ ovals)
    (t : ℝ) : Θ t p ∉ ovals := fun h => hp <| by
  have := hfix (-t) _ (drift_eq_zero_of_mem h)
  rw [← hadd, neg_add_cancel, h0] at this
  rwa [this]

include hd in
/-- A circle about the axis between the squared radii `3600` and `3844` is not crossed inwards. -/
theorem le_planeSq_flow {p : Space} (hp : ∀ t, Θ t p ∈ bentLevel) {c : ℝ}
    (hc : c ∈ Icc (3600 : ℝ) 3844) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) (h₁ : c ≤ planeSq (Θ t₁ p)) :
    c ≤ planeSq (Θ t₂ p) := by
  have hder : ∀ t, HasDerivAt (fun t => planeSq (Θ t p))
      (fderiv ℝ planeSq (Θ t p) (drift (Θ t p))) t := fun t =>
    ((contDiff_planeSq.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hd t p))
  have := image_le_of_deriv_right_lt_deriv_boundary (f := fun t => -planeSq (Θ t p))
    (f' := fun t => -(fderiv ℝ planeSq (Θ t p) (drift (Θ t p)))) (a := t₁) (b := t₂)
    (fun t _ => (hder t).neg.continuousAt.continuousWithinAt)
    (fun t _ => (hder t).neg.hasDerivWithinAt) (B := fun _ => -c) (B' := fun _ => 0)
    (by linarith) (fun t => hasDerivAt_const t _) (fun t _ he => ?_) (right_mem_Icc.2 h)
  · linarith
  have he' : planeSq (Θ t p) = c := by linarith [he]
  set q := Θ t p
  have hN := norm_sq_le_of_level (.inl (hp t)) (he'.trans_le hc.2)
  have hN' : 3600 ≤ ‖q‖ ^ 2 := by nlinarith [norm_sq_eq q, sq_nonneg (q 0), hc.1]
  have hf : fderiv ℝ planeSq q (drift q) = 2 * planeSq q := by
    have h := fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := q)
    have hsq : HasFDerivAt planeSq _ q := ((h 1).pow 2).add ((h 2).pow 2)
    rw [hsq.fderiv, drift_eq_outerDrift hN' (by linarith)]
    simp [outerDrift, planeSq]; ring
  rw [hf, he']
  linarith [hc.1]

include h0 hd in
/-- Every orbit of the level off the ovals leaves the middle. -/
theorem exists_flow_planeSq_ge {p : Space}
    (hp : ∀ t, Θ t p ∈ bentLevel) (ho : ∀ t, Θ t p ∉ ovals) :
    ∃ t, 3721 ≤ planeSq (Θ t p) := by
  by_contra! hlt
  set S : Set Space := {q | q ∈ bentLevel ∧ planeSq q ≤ 3721 ∧ rim p ≤ rim q}
  have hS : IsCompact S := by
    refine (isCompact_closedBall (0 : Space) 67).of_isClosed_subset ?_ fun q hq => ?_
    · exact (isClosed_eq (contDiff_height 1 (-1) 0).continuous continuous_const).inter
        ((isClosed_le contDiff_planeSq.continuous continuous_const).inter
          (isClosed_le continuous_const continuous_rim))
    · rw [mem_closedBall_zero_iff]
      have := norm_sq_le_of_level (.inl hq.1) (hq.2.1.trans (by norm_num))
      nlinarith [norm_nonneg q]
  have hp0 : p ∈ bentLevel := by simpa [h0] using hp 0
  have hpos : 0 < rim p := (rim_nonneg p).lt_of_ne fun e =>
    ho 0 (by rw [h0]; exact (rim_eq_zero_iff hp0).1 e.symm)
  have hSo : ∀ q ∈ S, q ∉ ovals := fun q hq h => by
    have := (rim_eq_zero_iff hq.1).2 h
    linarith [hq.2.2]
  have hder : ∀ t, HasDerivAt (fun t => rim (Θ t p)) (fderiv ℝ rim (Θ t p) (drift (Θ t p))) t :=
    fun t => by
      have h := (hasFDerivAt_rim (planeSq_pos (hp t) (ho t)).ne').differentiableAt.hasFDerivAt
      exact h.comp_hasDerivAt t (hd t p)
  have hmono : StrictMono fun t => rim (Θ t p) := strictMono_of_hasDerivAt_pos hder fun t =>
    fderiv_rim_drift_pos (hp t) (ho t)
      (by linarith [norm_sq_le_of_level (.inl (hp t)) ((hlt t).le.trans (by norm_num))])
  have hmem : ∀ t, 0 ≤ t → Θ t p ∈ S := fun t ht =>
    ⟨hp t, (hlt t).le, by simpa [h0] using hmono.monotone ht⟩
  have hne : S.Nonempty := ⟨p, by simpa [h0] using hmem 0 le_rfl⟩
  obtain ⟨qM, hqM, hM⟩ := hS.exists_isMaxOn hne continuous_rim.continuousOn
  have hcont : ContinuousOn (fun q => fderiv ℝ rim q (drift q)) S := by
    have hs : ∀ q ∈ S, fderiv ℝ rim q (drift q) = (planeSq q ^ 2)⁻¹ *
        ∑ i : Fin 3, rimGrad q i * drift q i := fun q hq => by
      rw [(hasFDerivAt_rim (planeSq_pos hq.1 (hSo q hq)).ne').fderiv]
      simp [Fin.sum_univ_three]
      ring
    refine ContinuousOn.congr ?_ hs
    refine ((contDiff_planeSq.continuous.pow 2).continuousOn.inv₀ fun q hq =>
      pow_ne_zero _ (planeSq_pos hq.1 (hSo q hq)).ne').mul (Continuous.continuousOn ?_)
    exact continuous_finsetSum _ fun i _ =>
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp contDiff_rimGrad.continuous).mul
        ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp contDiff_drift.continuous)
  obtain ⟨qm, hqm, hm⟩ := hS.exists_isMinOn hne hcont
  set ε := fderiv ℝ rim qm (drift qm)
  have hε : 0 < ε := fderiv_rim_drift_pos hqm.1 (hSo qm hqm)
    (by linarith [norm_sq_le_of_level (.inl hqm.1) (hqm.2.1.trans (by norm_num))])
  set T := (rim qM - rim p + 1) / ε
  have hT : 0 ≤ T := div_nonneg (by linarith [hqM.2.2]) hε.le
  have hgrow : ε * (T - 0) ≤ rim (Θ T p) - rim (Θ 0 p) := by
    refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 T)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
      0 (left_mem_Icc.2 hT) T (right_mem_Icc.2 hT) hT
    rw [(hder t).deriv]
    exact hm (hmem t (by rw [interior_Icc] at ht; exact ht.1.le))
  rw [h0, sub_zero, show ε * T = rim qM - rim p + 1 by simp only [T]; field_simp] at hgrow
  linarith [show rim (Θ T p) ≤ rim qM from hM (hmem T hT)]

/-- The time from the squared radius `3721` to that of `p` along the radial field. -/
def radialTime (p : Space) : ℝ := log (planeSq p / 3721) / 2

theorem exp_radialTime_sq {p : Space} (hp : 0 < planeSq p) :
    exp (radialTime p) ^ 2 = planeSq p / 3721 := by
  rw [← exp_nat_mul, radialTime]
  simpa [mul_div_cancel₀] using exp_log (div_pos hp (by norm_num : (0 : ℝ) < 3721))


/-- A point of the flat level other than the origin is off the axis. -/
theorem planeSq_pos_of_flat {p : Space} (hp : p ∈ flatLevel \ {0}) : 0 < planeSq p :=
  (planeSq_nonneg p).lt_of_ne fun e => hp.2 <| by
    have h1 : p 1 = 0 ∧ p 2 = 0 := by
      unfold planeSq at e
      constructor <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have := (flat_eq_zero_iff p).1 hp.1
    simp only [h1.1, h1.2, graphPoint] at this
    rw [mem_singleton_iff, this]
    ext i
    fin_cases i <;> simp [cubicRoot]

/-- Dilated by minus its radial time a point has squared radius `3721`. -/
theorem planeSq_dilate_radialTime {p : Space} (hp : 0 < planeSq p) :
    planeSq (dilate (-radialTime p) p) = 3721 := by
  rw [planeSq_dilate, exp_neg, inv_pow, exp_radialTime_sq hp]
  field_simp

include h0 hd hadd in
/-- Two times at which an orbit is in the annulus give one point of the plane. -/
theorem dilate_flow_eq {q : Space} (hq : q ∈ bentLevel) {t t' : ℝ}
    (ht : planeSq (Θ t q) ∈ Ioo (3600 : ℝ) 3844) (ht' : planeSq (Θ t' q) ∈ Ioo (3600 : ℝ) 3844) :
    dilate (-t) (Θ t q) = dilate (-t') (Θ t' q) := by
  wlog hle : t ≤ t' generalizing t t'
  · exact (this ht' ht (le_of_not_ge hle)).symm
  set x := Θ t q
  have hx : x ∈ flatLevel :=
    (mem_bentLevel_iff ht.1.le).1 (flow_mem_bentLevel h0 hd hq t)
  have hxt : Θ (t' - t) x = Θ t' q := by rw [← hadd, sub_add_cancel]
  have hb : exp (t' - t) ^ 2 * planeSq x ≤ 3844 := by
    by_contra! hbig
    set S := log (3844 / planeSq x) / 2
    have hq0 : 0 < planeSq x := by linarith [ht.1]
    have hS2 : exp S ^ 2 = 3844 / planeSq x := by
      rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * S = log (3844 / planeSq x) by simp [S]; ring,
        exp_log (by positivity)]
    have hS0 : 0 ≤ S := div_nonneg (log_nonneg ((one_le_div hq0).2 ht.2.le)) (by norm_num)
    have hlt : S ≤ t' - t := by
      by_contra! hgt
      have : exp (t' - t) ^ 2 ≤ 3844 / planeSq x :=
        hS2 ▸ pow_le_pow_left₀ (exp_nonneg _) (exp_le_exp.2 hgt.le) 2
      rw [le_div_iff₀ hq0] at this
      linarith
    have hat : planeSq (Θ S x) = 3844 := by
      rw [flow_eq_dilate h0 hd hx ht.1.le hS0 (by rw [hS2]; field_simp; rfl), planeSq_dilate,
        hS2]
      field_simp
    have h := le_planeSq_flow hd (fun r => flow_mem_bentLevel h0 hd
      (flow_mem_bentLevel h0 hd hq t) r) (c := 3844) ⟨by norm_num, le_rfl⟩ hlt hat.ge
    rw [hxt] at h
    linarith [ht'.2]
  have := flow_eq_dilate h0 hd hx ht.1.le (sub_nonneg.2 hle) hb
  rw [hxt] at this
  show dilate (-t) x = dilate (-t') (Θ t' q)
  rw [this, dilate_dilate]
  congr 1
  ring

include h0 hd hadd in
/-- An orbit off the ovals which starts inside is at some time in the annulus. -/
theorem exists_flow_mem_annulus (hΘ : Continuous fun q : ℝ × Space => Θ q.1 q.2)
    (hfix : ∀ t x, drift x = 0 → Θ t x = x) {q : Space} (hq : q ∈ bentLevel \ ovals)
    (hq' : planeSq q ≤ 3600) : ∃ t, planeSq (Θ t q) ∈ Ioo (3600 : ℝ) 3844 := by
  obtain ⟨t, ht⟩ := exists_flow_planeSq_ge h0 hd
    (fun r => flow_mem_bentLevel h0 hd hq.1 r)
    (fun r => flow_notMem_ovals h0 hadd hfix hq.2 r)
  have hc : Continuous fun r => planeSq (Θ r q) :=
    contDiff_planeSq.continuous.comp (hΘ.comp (continuous_id.prodMk continuous_const))
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 3721)
    ⟨0, by rw [h0]; linarith⟩ ⟨t, ht⟩
  exact ⟨r, by simp [hr]; norm_num⟩

include h0 hd hadd in
/-- Beyond squared radius `3600` the backward flow of the radial line returns to the point. -/
theorem flow_radialTime_eq {p : Space} (hp : p ∈ flatLevel) (h1 : 3600 < planeSq p)
    (h2 : planeSq p < 3844) : Θ (radialTime p) (dilate (-radialTime p) p) = p := by
  have hpos : 0 < planeSq p := by linarith
  set T := radialTime p
  set x := dilate (-T) p
  have hxy : dilate T x = p := by rw [dilate_dilate, add_neg_cancel, dilate_zero hp]
  rcases le_total 0 T with hT | hT
  · rw [flow_eq_dilate h0 hd (dilate_mem_flatLevel _ _) (by rw [planeSq_dilate_radialTime hpos]; norm_num) hT
      (by rw [← planeSq_dilate, hxy]; linarith), hxy]
  · have := flow_eq_dilate h0 hd hp h1.le (s := -T) (by linarith)
      (by rw [← planeSq_dilate, planeSq_dilate_radialTime hpos]; norm_num)
    show Θ T (dilate (-T) p) = p
    rw [← this, ← hadd, add_neg_cancel, h0]

/-- The flat level carried into the bent one by the flow `Θ`. -/
def levelIn (Θ : ℝ → Space → Space) (p : Space) : Space :=
  if planeSq p < 3844 then Θ (radialTime p) (dilate (-radialTime p) p) else p

open Classical in
/-- The bent level carried back to the flat one by the flow `Θ`. -/
def levelOut (Θ : ℝ → Space → Space) (q : Space) : Space :=
  if 3600 < planeSq q then q
  else if h : ∃ t, planeSq (Θ t q) ∈ Ioo (3600 : ℝ) 3844 then dilate (-h.choose) (Θ h.choose q)
  else 0

/-- Far from the axis nothing is moved back. -/
theorem levelOut_of_gt {q : Space} (h : 3600 < planeSq q) : levelOut Θ q = q := if_pos h

include h0 hd hadd in
/-- Far from the axis nothing is moved. -/
theorem levelIn_of_gt {p : Space} (hp : p ∈ flatLevel) (h1 : 3600 < planeSq p) :
    levelIn Θ p = p := by
  unfold levelIn
  split_ifs with h2
  · exact flow_radialTime_eq h0 hd hadd hp h1 h2
  · rfl

include h0 hd hadd in
/-- The way back is read off at any time in the annulus. -/
theorem levelOut_eq {q : Space} (hq : q ∈ bentLevel) (hlt : planeSq q < 3844) {t : ℝ}
    (ht : planeSq (Θ t q) ∈ Ioo (3600 : ℝ) 3844) :
    levelOut Θ q = dilate (-t) (Θ t q) := by
  unfold levelOut
  split_ifs with h1 h2
  · rw [dilate_flow_eq h0 hd hadd hq ht (t' := 0) (by simp [h0, h1, hlt]), h0, neg_zero,
      dilate_zero ((mem_bentLevel_iff h1.le).1 hq)]
  · exact dilate_flow_eq h0 hd hadd hq h2.choose_spec ht
  · exact absurd ⟨t, ht⟩ h2

variable (hΘ : ContDiff ℝ ∞ fun q : ℝ × Space => Θ q.1 q.2)
  (hfix : ∀ t x, drift x = 0 → Θ t x = x)

include h0 hd hadd hfix in
/-- The flat level without the origin goes into the bent one without the ovals. -/
theorem mapsTo_levelIn : MapsTo (levelIn Θ) (flatLevel \ {0}) (bentLevel \ ovals) := fun p hp => by
  unfold levelIn
  split_ifs with h
  · have hs := planeSq_dilate_radialTime (planeSq_pos_of_flat hp)
    exact ⟨flow_mem_bentLevel h0 hd ((mem_bentLevel_iff (by rw [hs]; norm_num)).2
      (dilate_mem_flatLevel _ _)) _, flow_notMem_ovals h0 hadd hfix
      (fun ho => by linarith [planeSq_le_of_mem_ovals ho]) _⟩
  · exact ⟨(mem_bentLevel_iff (by linarith [not_lt.1 h])).2 hp.1,
      fun ho => by linarith [planeSq_le_of_mem_ovals ho, not_lt.1 h]⟩

include h0 hd hadd hΘ hfix in
/-- The bent level without the ovals goes back into the flat one without the origin. -/
theorem mapsTo_levelOut : MapsTo (levelOut Θ) (bentLevel \ ovals) (flatLevel \ {0}) := fun q hq => by
  by_cases h : 3600 < planeSq q
  · rw [levelOut_of_gt h]
    exact ⟨(mem_bentLevel_iff h.le).1 hq.1, fun e => by
      rw [mem_singleton_iff.1 e] at h
      norm_num [planeSq] at h⟩
  · obtain ⟨t, ht⟩ := exists_flow_mem_annulus h0 hd hadd hΘ.continuous hfix hq (not_lt.1 h)
    rw [levelOut_eq h0 hd hadd hq.1 (by linarith) ht]
    refine ⟨dilate_mem_flatLevel _ _, fun e => ?_⟩
    have := congrArg planeSq (mem_singleton_iff.1 e)
    rw [planeSq_dilate] at this
    simp [planeSq, exp_ne_zero] at this
    have := ht.1
    unfold planeSq at this
    linarith

include h0 hd hadd in
/-- The way back undoes the way in. -/
theorem levelOut_levelIn : LeftInvOn (levelOut Θ) (levelIn Θ) (flatLevel \ {0}) := fun p hp => by
  have hneg : ∀ t x, Θ (-t) (Θ t x) = x := fun t x => by rw [← hadd, neg_add_cancel, h0]
  rcases lt_or_ge 3600 (planeSq p) with h | h
  · rw [levelIn_of_gt h0 hd hadd hp.1 h, levelOut_of_gt h]
  · have hpos := (planeSq_pos_of_flat hp)
    set T := radialTime p
    set x := dilate (-T) p
    have hfp : levelIn Θ p = Θ T x := if_pos (by linarith)
    have hP : planeSq (Θ (-T) (levelIn Θ p)) ∈ Ioo (3600 : ℝ) 3844 := by
      show planeSq (Θ (-T) (levelIn Θ p)) ∈ _
      rw [hfp, hneg, planeSq_dilate_radialTime hpos]
      norm_num
    have hfm : levelIn Θ p ∈ bentLevel := by
      rw [hfp]
      exact flow_mem_bentLevel h0 hd ((mem_bentLevel_iff
        (by rw [planeSq_dilate_radialTime hpos]; norm_num)).2 (dilate_mem_flatLevel _ _)) _
    have hlt : planeSq (levelIn Θ p) < 3844 := by
      by_contra! hge
      have hT : T ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg (log_nonpos (by positivity) ?_) (by norm_num)
        rw [div_le_one (by norm_num)]
        linarith
      have := le_planeSq_flow hd (fun r => flow_mem_bentLevel h0 hd hfm r)
        (c := 3844) ⟨by norm_num, le_rfl⟩ (show 0 ≤ -T by linarith) (by rw [h0]; exact hge)
      linarith [hP.2]
    rw [levelOut_eq h0 hd hadd hfm hlt hP, hfp]
    show dilate (- -T) (Θ (-T) (Θ T x)) = p
    rw [hneg, neg_neg, dilate_dilate, add_neg_cancel, dilate_zero hp.1]

include h0 hd hadd hΘ hfix in
/-- The way in undoes the way back. -/
theorem levelIn_levelOut : RightInvOn (levelOut Θ) (levelIn Θ) (bentLevel \ ovals) := fun q hq => by
  rcases lt_or_ge 3600 (planeSq q) with h | h
  · rw [levelOut_of_gt h, levelIn_of_gt h0 hd hadd ((mem_bentLevel_iff h.le).1 hq.1) h]
  · obtain ⟨t, ht⟩ := exists_flow_mem_annulus h0 hd hadd hΘ.continuous hfix hq h
    rw [levelOut_eq h0 hd hadd hq.1 (by linarith) ht]
    set x := Θ t q
    have hxb := flow_mem_bentLevel h0 hd hq.1 t
    have hx : x ∈ flatLevel := (mem_bentLevel_iff ht.1.le).1 hxb
    set y := dilate (-t) (Θ t q) with hy
    have hy' : planeSq y = exp (-t) ^ 2 * planeSq x := planeSq_dilate _ _
    have hypos : 0 < planeSq y := by rw [hy']; nlinarith [ht.1, exp_pos (-t)]
    rcases lt_or_ge (planeSq y) 3844 with h' | h'
    · rw [show levelIn Θ y = Θ (radialTime y) (dilate (-radialTime y) y) from if_pos h', hy]
      show Θ (radialTime y) (dilate (-radialTime y) (dilate (-t) x)) = q
      rw [dilate_dilate]
      set r := -radialTime y + -t
      have hxr : planeSq (dilate r x) = 3721 := by
        rw [← dilate_dilate]; exact planeSq_dilate_radialTime hypos
      have hgo : Θ r x = dilate r x := by
        rcases le_total 0 r with hr | hr
        · exact flow_eq_dilate h0 hd hx ht.1.le hr
            (by rw [← planeSq_dilate, hxr]; norm_num)
        · have := flow_eq_dilate h0 hd (dilate_mem_flatLevel r x) (by rw [hxr]; norm_num)
            (neg_nonneg.2 hr) (by
              rw [← planeSq_dilate, dilate_dilate, neg_add_cancel, dilate_zero hx]
              exact ht.2.le)
          rw [dilate_dilate, neg_add_cancel, dilate_zero hx] at this
          conv_lhs => rw [← this]
          rw [← hadd, add_neg_cancel, h0]
      rw [← hgo, ← hadd]
      show Θ (radialTime y + r) (Θ t q) = q
      rw [← hadd, show radialTime y + r + t = 0 by simp [r], h0]
    · -- then the orbit is beyond the annulus at the time zero
      exfalso
      rcases le_total t 0 with hle | hge
      · have := le_planeSq_flow hd (fun r => flow_mem_bentLevel h0 hd hq.1 r)
          (c := planeSq x) ⟨ht.1.le, ht.2.le⟩ hle le_rfl
        rw [h0] at this
        linarith [ht.1]
      · have : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
        have := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) (exp_nonneg _) this)
          (planeSq_nonneg x)
        linarith [ht.2, hy']

include h0 hd hadd hΘ in
/-- The way in is smooth up to the level. -/
theorem exists_contDiffOn_levelIn {p : Space} (hp : p ∈ flatLevel \ {0}) :
    ∃ U F, IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ EqOn (levelIn Θ) F (U ∩ flatLevel) := by
  rcases lt_or_ge (planeSq p) 3844 with h | h
  · refine ⟨{q | 0 < planeSq q ∧ planeSq q < 3844},
      fun q => Θ (radialTime q) (dilate (-radialTime q) q),
      (isOpen_lt continuous_const contDiff_planeSq.continuous).inter
        (isOpen_lt contDiff_planeSq.continuous continuous_const),
      ⟨(planeSq_pos_of_flat hp), h⟩, ?_, fun q hq => if_pos hq.1.2⟩
    have hT : ContDiffOn ℝ ∞ radialTime {q | 0 < planeSq q ∧ planeSq q < 3844} :=
      ((contDiff_planeSq.div_const _).contDiffOn.log fun q hq =>
        (div_pos hq.1 (by norm_num)).ne').div_const _
    exact hΘ.comp_contDiffOn (hT.prodMk
      (contDiff_dilate.comp_contDiffOn (hT.neg.prodMk contDiffOn_id)))
  · exact ⟨{q | 3600 < planeSq q}, id,
      isOpen_lt continuous_const contDiff_planeSq.continuous,
      show 3600 < planeSq p by linarith, contDiffOn_id, fun q hq => levelIn_of_gt h0 hd hadd hq.2 hq.1⟩

include h0 hd hadd hΘ hfix in
/-- The way back is smooth up to the level. -/
theorem exists_contDiffOn_levelOut {q : Space} (hq : q ∈ bentLevel \ ovals) :
    ∃ U G, IsOpen U ∧ q ∈ U ∧ ContDiffOn ℝ ∞ G U ∧ EqOn (levelOut Θ) G (U ∩ bentLevel) := by
  rcases lt_or_ge 3600 (planeSq q) with h | h
  · exact ⟨{x | 3600 < planeSq x}, id,
      isOpen_lt continuous_const contDiff_planeSq.continuous, h, contDiffOn_id,
      fun x hx => levelOut_of_gt hx.1⟩
  · obtain ⟨t, ht⟩ := exists_flow_mem_annulus h0 hd hadd hΘ.continuous hfix hq h
    have hΘt : ContDiff ℝ ∞ (Θ t) :=
      hΘ.comp (f := fun x : Space => (t, x)) (contDiff_const.prodMk contDiff_id)
    have hG : ContDiff ℝ ∞ fun x => dilate (-t) (Θ t x) :=
      contDiff_dilate.comp (f := fun x : Space => (-t, Θ t x)) (contDiff_const.prodMk hΘt)
    have hU : IsOpen {x | planeSq (Θ t x) ∈ Ioo (3600 : ℝ) 3844 ∧ planeSq x < 3844} :=
      (isOpen_Ioo.preimage (contDiff_planeSq.continuous.comp hΘt.continuous)).inter
        (isOpen_lt contDiff_planeSq.continuous continuous_const)
    exact ⟨_, fun x => dilate (-t) (Θ t x), hU, ⟨ht, by linarith⟩, hG.contDiffOn,
      fun x hx => levelOut_eq h0 hd hadd hx.2 hx.1.2 hx.1.1⟩

/-- The zero level of the flat model without the origin is carried onto that of the bend without
the two ovals by mutually inverse maps, smooth in space near each point up to the levels, which
are the identity far from the axis. -/
theorem exists_levelMaps :
    ∃ f g : Space → Space, MapsTo f (flatLevel \ {0}) (bentLevel \ ovals) ∧
      MapsTo g (bentLevel \ ovals) (flatLevel \ {0}) ∧ LeftInvOn g f (flatLevel \ {0}) ∧
      RightInvOn g f (bentLevel \ ovals) ∧
      (∀ p ∈ flatLevel \ {0}, ∃ U F, IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
        EqOn f F (U ∩ flatLevel)) ∧
      (∀ p ∈ bentLevel \ ovals, ∃ U G, IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ G U ∧
        EqOn g G (U ∩ bentLevel)) ∧
      ∀ p ∈ bentLevel ∪ flatLevel, 5000 ≤ ‖p‖ ^ 2 → f p = p ∧ g p = p := by
  obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ :=
    SmoothFlow.exists_contDiff_flow contDiff_drift hasCompactSupport_drift
  refine ⟨levelIn Θ, levelOut Θ, mapsTo_levelIn h0 hd hadd hfix,
    mapsTo_levelOut h0 hd hadd hΘ hfix, levelOut_levelIn h0 hd hadd,
    levelIn_levelOut h0 hd hadd hΘ hfix,
    fun p hp => exists_contDiffOn_levelIn h0 hd hadd hΘ hp,
    fun q hq => exists_contDiffOn_levelOut h0 hd hadd hΘ hfix hq, fun p hp hN => ?_⟩
  have hr : 3844 < planeSq p := by
    by_contra! hle
    linarith [norm_sq_le_of_level hp hle]
  exact ⟨if_neg (by linarith), if_pos (by linarith)⟩

end FloerAnalysis.BendLevel

end
