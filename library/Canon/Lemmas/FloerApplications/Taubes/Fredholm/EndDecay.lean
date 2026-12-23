/-
Exponential decay of solutions of the Cauchy-Riemann equation at the end of a cylinder.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.BoundedSolution

/-!
# Decay at an end

Let the potential of a Cauchy-Riemann operator converge to a loop `A` at the end of a half-cylinder,
and let `A - c` be nondegenerate for all rates `c` of an interval.  A solution that decays with the
least rate of the interval, with a right hand side decaying with the largest one, decays with the
largest one: after multiplication by a weight the operator is close to one with a bounded inverse.

## Main result

* `FarFloer.Taubes.exists_decay`: the decay.
-/

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {A : ℝ → ℂ →L[ℝ] ℂ} {S : ℝ → ℝ → ℂ →L[ℝ] ℂ}

/-- The weight `exp (c' s) / (1 + ε exp ((c' - c) s))`, which grows at first with the rate `c'` and
then with the rate `c`. -/
def slowedWeight (c c' ε s : ℝ) : ℝ :=
  Real.exp (c' * s) / (1 + ε * Real.exp ((c' - c) * s))

theorem slowedWeight_pos {c c' ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 < slowedWeight c c' ε s := by
  unfold slowedWeight
  positivity

theorem slowedWeight_le {c c' ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    slowedWeight c c' ε s ≤ Real.exp (c' * s) :=
  div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (by positivity))

theorem slowedWeight_le_div {c c' ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    slowedWeight c c' ε s ≤ Real.exp (c * s) / ε := by
  have h : Real.exp (c' * s) = Real.exp (c * s) * Real.exp ((c' - c) * s) := by
    rw [← Real.exp_add]
    ring_nf
  rw [slowedWeight, div_le_div_iff₀ (by positivity) hε, h]
  nlinarith [Real.exp_pos (c * s)]

theorem contDiff_slowedWeight {c c' ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (slowedWeight c c' ε) := by
  unfold slowedWeight
  refine ContDiff.div (by fun_prop) (by fun_prop) fun s => ?_
  positivity

/-- The rate of the weight lies between the two rates. -/
theorem exists_hasDerivAt_slowedWeight {c c' ε : ℝ} (hc : c ≤ c') (hε : 0 < ε) (s : ℝ) :
    ∃ r ∈ Icc c c', HasDerivAt (slowedWeight c c' ε) (r * slowedWeight c c' ε s) s := by
  set x := ε * Real.exp ((c' - c) * s) with hx
  have hx0 : 0 < x := by positivity
  have hd := fun k : ℝ => ((hasDerivAt_id s).const_mul k).exp
  have h1 := (hd c').div (((hd (c' - c)).const_mul ε).const_add 1)
    (show (1 + ε * Real.exp ((c' - c) * id s)) ≠ 0 by positivity)
  refine ⟨c' - (c' - c) * (x / (1 + x)), ⟨?_, ?_⟩, h1.congr_deriv ?_⟩
  · have h2 : x / (1 + x) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  · have h2 : 0 ≤ x / (1 + x) := by positivity
    nlinarith
  · have h2 : ε * (Real.exp ((c' - c) * id s) * ((c' - c) * 1)) = (c' - c) * x := by
      rw [hx, id]
      ring
    rw [h2, slowedWeight, id, ← hx]
    field_simp

/-- A function on a half-cylinder with a weight and a cut-off. -/
theorem isPeriodicField_cutoff {R s₁ : ℝ} (hs₁ : R < s₁) {f : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) (Ioi R ×ˢ univ))
    (hfp : ∀ s > R, Function.Periodic (f s) 1) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ s ≤ s₁, χ s = 0) : IsPeriodicField fun s t => χ s • f s t := by
  refine ⟨contDiff_iff_contDiffAt.2 fun q => ?_, fun s t => ?_⟩
  · rcases lt_or_ge q.1 s₁ with h | h
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.preimage_mem_nhds (Iio_mem_nhds h)] with z hz
      rw [hχ0 z.1 (le_of_lt hz), zero_smul]
    · exact (hχ.comp contDiff_fst).contDiffAt.smul
        (hf.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs₁.trans_le h, mem_univ _⟩))
  · rcases lt_or_ge R s with h | h
    · rw [hfp s h t]
    · rw [hχ0 s (h.trans hs₁.le), zero_smul, zero_smul]

/-- **A step of the rate.**  Near a nondegenerate rate the rate of decay of a solution improves, up
to the one of the right hand side. -/
theorem exists_decay_step (hA : ContDiff ℝ ∞ A) (hp : Function.Periodic A 1)
    (hs : ∀ t v w, ⟪A t v, w⟫ = ⟪v, A t w⟫) {c₀ : ℝ}
    (hn : IsNondegeneratePotential fun t => A t - c₀ • .id ℝ ℂ) {b R : ℝ}
    (hSA : ∀ ε > 0, ∃ s₀, ∀ s ≥ s₀, ∀ t, ‖S s t - A t‖ ≤ ε) {f : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) (Ioi R ×ˢ univ))
    (hfp : ∀ s > R, Function.Periodic (f s) 1)
    (hfb : ∃ C, ∀ s > R, ∀ t, ‖cylinderOperator S f s t‖ ≤ C * Real.exp (-b * s)) :
    ∃ η > 0, ∀ c c', c ≤ c' → c' ≤ b → |c - c₀| ≤ η → |c' - c₀| ≤ η →
      (∃ C, ∀ s > R, ∀ t, ‖f s t‖ ≤ C * Real.exp (-c * s)) →
        ∃ C, ∀ s > R, ∀ t, ‖f s t‖ ≤ C * Real.exp (-c' * s) := by
  have hp' : Function.Periodic (fun t => A t - c₀ • ContinuousLinearMap.id ℝ ℂ) 1 := fun t => by
    dsimp only
    rw [hp t]
  have hs' : ∀ t v w, ⟪(A t - c₀ • ContinuousLinearMap.id ℝ ℂ) v, w⟫ =
      ⟪v, (A t - c₀ • ContinuousLinearMap.id ℝ ℂ) w⟫ := fun t v w => by
    change ⟪A t v - c₀ • v, w⟫ = ⟪v, A t w - c₀ • w⟫
    rw [inner_sub_left, inner_sub_right, hs, real_inner_smul_left, real_inner_smul_right]
  obtain ⟨C₁, hC₁, -⟩ := exists_bounded_solution_potential (hA.sub contDiff_const) hp' hs' hn
  set C := max C₁ 1
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (4 * C), by positivity, fun c c' hcc hcb hc hc' ⟨Cf, hCf⟩ => ?_⟩
  obtain ⟨Cg, hCg⟩ := hfb
  have hpos : ∀ {D k : ℝ}, 0 ≤ D * Real.exp k → 0 ≤ D := fun h =>
    nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have hCf0 : 0 ≤ Cf := hpos ((norm_nonneg _).trans (hCf (R + 1) (lt_add_one R) 0))
  have hCg0 : 0 ≤ Cg := hpos ((norm_nonneg _).trans (hCg (R + 1) (lt_add_one R) 0))
  obtain ⟨s₀, hs₀⟩ := hSA (1 / (4 * C)) (by positivity)
  set s₁ := max s₀ (R + 1)
  have hRs : R < s₁ := (lt_add_one R).trans_le (le_max_right _ _)
  set K := 2 * (Cf * Real.exp ((c' - c) * (s₁ + 1))) + Cg * Real.exp (-(b - c') * s₁)
  have hK : 0 ≤ K := by positivity
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (s - s₁)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχ0 : ∀ s ≤ s₁, χ s = 0 := fun s h =>
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)
  have hχn : ∀ s, 0 ≤ χ s := fun s => Real.smoothTransition.nonneg _
  have hχ1 : ∀ s, χ s ≤ 1 := fun s => Real.smoothTransition.le_one _
  have hχd : ∀ s, HasDerivAt χ (deriv Real.smoothTransition (s - s₁)) s := fun s =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (s - s₁)).hasDerivAt.comp_sub_const s s₁
  have key : ∀ ε > 0, ∀ s t, ‖(χ s * slowedWeight c c' ε s) • f s t‖ ≤ 2 * C * K := by
    intro ε hε
    set w := slowedWeight c c' ε
    set F : ℝ → ℝ → ℂ := fun s t => (χ s * w s) • f s t
    have hF : IsPeriodicField F := isPeriodicField_cutoff hRs hf hfp
      (hχ.mul (contDiff_slowedWeight hε)) fun s h => by rw [hχ0 s h, zero_mul]
    have hF0 : ∀ s ≤ s₁, F s = 0 := fun s h => funext fun t => by
      simp only [F, hχ0 s h, zero_mul, zero_smul, Pi.zero_apply]
    have hw0 : ∀ s, 0 < w s := slowedWeight_pos hε
    -- the weighted function is bounded
    have hFb : ∀ s t, ‖F s t‖ ≤ Cf / ε := fun s t => by
      rcases le_or_gt s s₁ with h | h
      · rw [hF0 s h]
        simpa using div_nonneg hCf0 hε.le
      · rw [norm_smul, norm_mul, Real.norm_of_nonneg (hχn s), Real.norm_of_nonneg (hw0 s).le]
        have h1 := mul_le_mul (mul_le_mul (hχ1 s) (slowedWeight_le_div (c := c) (c' := c') hε s)
          (hw0 s).le zero_le_one) (hCf s (hRs.trans h) t) (norm_nonneg _) (by positivity)
        refine h1.trans_eq ?_
        rw [neg_mul, Real.exp_neg]
        field_simp
    -- the equation
    have hL : ∀ M, (∀ s t, ‖F s t‖ ≤ M) → ∀ s t,
        ‖cylinderOperator (fun _ t => A t - c₀ • ContinuousLinearMap.id ℝ ℂ) F s t‖ ≤
          K + 1 / (2 * C) * M := fun M hM s t => by
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
      rcases lt_or_ge s s₁ with h | h
      · have h1 : deriv (fun s' => F s' t) s = 0 := by
          have : (fun s' => F s' t) =ᶠ[𝓝 s] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds h] with s' hs'
            rw [hF0 s' (le_of_lt hs'), Pi.zero_apply]
          rw [this.deriv_eq, deriv_const]
        have h2 :
            cylinderOperator (fun _ t => A t - c₀ • ContinuousLinearMap.id ℝ ℂ) F s t = 0 := by
          rw [cylinderOperator, h1, hF0 s h.le]
          simp
        rw [h2, norm_zero]
        positivity
      have hR : R < s := hRs.trans_le h
      have hfd : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) (s, t) :=
        (hf.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
          (mk_mem_prod (mem_Ioi.2 hR) (mem_univ t)))).differentiableAt (by simp)
      obtain ⟨r, hr, hwd⟩ := exists_hasDerivAt_slowedWeight hcc hε s
      have hfs : DifferentiableAt ℝ (fun s' => f s' t) s :=
        hfd.comp (f := fun s' => (s', t)) s (differentiableAt_id.prodMk (differentiableAt_const t))
      have hft : DifferentiableAt ℝ (f s) t :=
        hfd.comp (f := fun t => (s, t)) t ((differentiableAt_const s).prodMk differentiableAt_id)
      have h1 := (((hχd s).mul hwd).smul hfs.hasDerivAt).deriv
      have h2 := (hft.hasDerivAt.const_smul (χ s * w s)).deriv
      set χ' := deriv Real.smoothTransition (s - s₁)
      have e : cylinderOperator (fun _ t => A t - c₀ • ContinuousLinearMap.id ℝ ℂ) F s t =
          (χ' * w s) • f s t + (r - c₀) • F s t + (χ s * w s) • cylinderOperator S f s t -
            (S s t - A t) (F s t) := by
        change deriv (fun s' => (χ s' * w s') • f s' t) s +
          Complex.I * deriv (fun t => (χ s * w s) • f s t) t + (A t (F s t) - c₀ • F s t) =
            _ - (S s t (F s t) - A t (F s t))
        have h3 : deriv (fun s' => (χ s' * w s') • f s' t) s = _ := h1
        have h4 : deriv (fun t => (χ s * w s) • f s t) t = _ := h2
        have h5 : S s t (F s t) = (χ s * w s) • S s t (f s t) := map_smul _ _ _
        generalize A t (F s t) = y
        rw [h3, h4, h5, cylinderOperator]
        simp only [F, Complex.real_smul, Pi.mul_apply]
        push_cast
        ring
      have b1 : ‖(χ' * w s) • f s t‖ ≤ 2 * (Cf * Real.exp ((c' - c) * (s₁ + 1))) := by
        rcases le_or_gt 1 (s - s₁) with h3 | h3
        · rw [show χ' = 0 from Real.deriv_smoothTransition_of_one_le h3, zero_mul, zero_smul,
            norm_zero]
          positivity
        have h4 : 0 ≤ χ' := Real.smoothTransition.monotone.deriv_nonneg
        rw [norm_smul, norm_mul, Real.norm_of_nonneg h4, Real.norm_of_nonneg (hw0 s).le, mul_assoc]
        refine mul_le_mul (Real.deriv_smoothTransition_le_two _) ?_
          (mul_nonneg (hw0 s).le (norm_nonneg _)) zero_le_two
        refine (mul_le_mul (slowedWeight_le hε s) (hCf s hR t) (norm_nonneg _)
          (Real.exp_pos _).le).trans ?_
        rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCf0
        nlinarith
      have b2 : ‖(r - c₀) • F s t‖ ≤ 1 / (4 * C) * M := by
        rw [norm_smul]
        refine mul_le_mul ?_ (hM s t) (norm_nonneg _) (by positivity)
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(abs_le.1 hc).1, (abs_le.1 hc').2, hr.1, hr.2]
      have b3 : ‖(χ s * w s) • cylinderOperator S f s t‖ ≤ Cg * Real.exp (-(b - c') * s₁) := by
        rw [norm_smul, norm_mul, Real.norm_of_nonneg (hχn s), Real.norm_of_nonneg (hw0 s).le]
        refine (mul_le_mul (mul_le_mul (hχ1 s) (slowedWeight_le hε s) (hw0 s).le zero_le_one)
          (hCg s hR t) (norm_nonneg _) (by positivity)).trans ?_
        rw [one_mul, mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCg0
        nlinarith
      have b4 : ‖(S s t - A t) (F s t)‖ ≤ 1 / (4 * C) * M :=
        ((S s t - A t).le_opNorm _).trans (mul_le_mul (hs₀ s ((le_max_left _ _).trans h) t)
          (hM s t) (norm_nonneg _) (by positivity))
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add₃_le) b4).trans ?_)
      have h6 : 1 / (2 * C) * M = 1 / (4 * C) * M + 1 / (4 * C) * M := by
        field_simp
        ring
      simp only [K]
      linarith
    -- the bound
    set M := sSup (range fun q : ℝ × ℝ => ‖F q.1 q.2‖)
    have hbdd : BddAbove (range fun q : ℝ × ℝ => ‖F q.1 q.2‖) :=
      ⟨Cf / ε, by rintro _ ⟨q, rfl⟩; exact hFb q.1 q.2⟩
    have hle : ∀ s t, ‖F s t‖ ≤ M := fun s t => le_csSup hbdd ⟨(s, t), rfl⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hle 0 0)
    have hC' : ∀ s t, ‖F s t‖ ≤ C * K + M / 2 := fun s t => by
      refine (hC₁ F hF ⟨_, hFb⟩ _ (hL M hle) s t).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (by positivity)).trans_eq ?_
      change C * _ = _
      field_simp
    have hM' : M ≤ C * K + M / 2 := csSup_le (range_nonempty _) (by
      rintro x ⟨q, rfl⟩
      exact hC' q.1 q.2)
    exact fun s t => (hle s t).trans (by linarith)
  refine ⟨2 * C * K + Cf * Real.exp ((c' - c) * (s₁ + 1)), fun s hR t => ?_⟩
  have hE := Real.exp_pos (-c' * s)
  rcases le_total s (s₁ + 1) with h | h
  · refine (hCf s hR t).trans ?_
    have h1 : Cf * Real.exp (-c * s) = Cf * Real.exp ((c' - c) * s) * Real.exp (-c' * s) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [h1]
    refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le (by positivity) ?_) hE.le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCf0
    nlinarith
  · have hχs : χ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have h1 : ‖f s t‖ * Real.exp (c' * s) ≤ 2 * C * K := by
      have h2 : Tendsto (fun ε => 2 * C * K * (1 + ε * Real.exp ((c' - c) * s))) (𝓝[>] 0)
          (𝓝 (2 * C * K * (1 + 0 * Real.exp ((c' - c) * s)))) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul, add_zero, mul_one] at h2
      refine ge_of_tendsto h2 ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have h3 := key ε hε s t
      have h4 : 0 < 1 + ε * Real.exp ((c' - c) * s) := by
        have := mul_pos hε (Real.exp_pos ((c' - c) * s))
        linarith
      rw [hχs, one_mul, norm_smul, Real.norm_of_nonneg (slowedWeight_pos hε s).le, slowedWeight,
        div_mul_eq_mul_div, div_le_iff₀ h4] at h3
      linarith
    have h5 : Real.exp (c' * s) * Real.exp (-c' * s) = 1 := by
      rw [← Real.exp_add]
      simp
    have h6 : 0 ≤ Cf * Real.exp ((c' - c) * (s₁ + 1)) := by positivity
    have h7 := mul_le_mul_of_nonneg_right (h1.trans (le_add_of_nonneg_right h6)) hE.le
    rwa [mul_assoc, h5, mul_one] at h7

/-- **Decay at an end.**  A solution decays as fast as its right hand side if all rates between
are nondegenerate. -/
theorem exists_decay (hA : ContDiff ℝ ∞ A) (hp : Function.Periodic A 1)
    (hs : ∀ t v w, ⟪A t v, w⟫ = ⟪v, A t w⟫) {a b : ℝ} (hab : a ≤ b)
    (hn : ∀ c ∈ Icc a b, IsNondegeneratePotential fun t => A t - c • .id ℝ ℂ) {R : ℝ}
    (hSA : ∀ ε > 0, ∃ s₀, ∀ s ≥ s₀, ∀ t, ‖S s t - A t‖ ≤ ε) {f : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) (Ioi R ×ˢ univ))
    (hfp : ∀ s > R, Function.Periodic (f s) 1)
    (hfa : ∃ C, ∀ s > R, ∀ t, ‖f s t‖ ≤ C * Real.exp (-a * s))
    (hfb : ∃ C, ∀ s > R, ∀ t, ‖cylinderOperator S f s t‖ ≤ C * Real.exp (-b * s)) :
    ∃ C, ∀ s > R, ∀ t, ‖f s t‖ ≤ C * Real.exp (-b * s) := by
  set E := {c ∈ Icc a b | ∃ C, ∀ s > R, ∀ t, ‖f s t‖ ≤ C * Real.exp (-c * s)}
  have haE : a ∈ E := ⟨left_mem_Icc.2 hab, hfa⟩
  have hE : BddAbove E := ⟨b, fun c hc => hc.1.2⟩
  have hc₀ : sSup E ∈ Icc a b := ⟨le_csSup hE haE, csSup_le ⟨a, haE⟩ fun c hc => hc.1.2⟩
  obtain ⟨η, hη, hstep⟩ := exists_decay_step hA hp hs (hn _ hc₀) hSA hf hfp hfb
  obtain ⟨c, hc, hlt⟩ := exists_lt_of_lt_csSup ⟨a, haE⟩ (sub_lt_self (sSup E) hη)
  have hle := le_csSup hE hc
  have h1 : sSup E ≤ min b (sSup E + η) := le_min hc₀.2 (by linarith)
  have h2 := hstep c (min b (sSup E + η)) (hle.trans h1) (min_le_left _ _)
    (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith [min_le_right b (sSup E + η)]⟩) hc.2
  have h3 := le_csSup hE (show min b (sSup E + η) ∈ E from
    ⟨⟨hc₀.1.trans h1, min_le_left _ _⟩, h2⟩)
  rcases min_choice b (sSup E + η) with h | h
  · rwa [h] at h2
  · rw [h] at h3
    linarith

end FarFloer.Taubes
