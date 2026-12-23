/-
Solutions of the Cauchy-Riemann equation at an end whose loop has a kernel of dimension one.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LinearLeadingTerm
import Canon.Lemmas.EmbeddedContact.Ends.LoopFlow
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.EndDecay
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.OperatorFormula
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Ends with a simple kernel

Let `A` be a loop of symmetric maps such that `A + c` is nondegenerate for small constants `c ≠ 0`.
The equation `f_s + i f_t + A f = g` at the end of a cylinder has solutions for all right hand
sides that grow or decay exponentially with a small rate.  If the right hand side decays and the
solution does not grow faster, then the solution is a loop in the kernel of `A` and a part that
decays.

## Main definitions

* `FarFloer.Taubes.IsEndField f`: smooth functions on the end of a cylinder.
* `FarFloer.Taubes.HasGrowth a f`: the function `f` is at most a multiple of `exp (a s)`.

## Main results

* `FarFloer.Taubes.exists_solution_end`: solutions.
* `FarFloer.Taubes.exists_sub_kernel`: the part in the kernel.
-/

open Complex EmbeddedContact.Ends Filter Set Topology
open scoped ContDiff

noncomputable section

namespace FarFloer.Taubes

variable {A : ℝ → ℂ →L[ℝ] ℂ} {f g : ℝ → ℝ → ℂ} {a b : ℝ}

/-- The function `f` is smooth and has period one in the second variable at the end of a
cylinder. -/
def IsEndField (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ R, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) (Ioi R ×ˢ univ) ∧
    ∀ s > R, Function.Periodic (f s) 1

/-- The function `f` is at most a multiple of `exp (a s)` at the end of a cylinder. -/
def HasGrowth (a : ℝ) (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ C, ∀ᶠ s in atTop, ∀ t, ‖f s t‖ ≤ C * Real.exp (a * s)

theorem HasGrowth.mono (h : HasGrowth a f) (hab : a ≤ b) : HasGrowth b f := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, (hC.and (eventually_ge_atTop 0)).mono fun s hs t => (hs.1 t).trans ?_⟩
  exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab hs.2))
    (Real.exp_pos _).le (abs_nonneg C)

theorem HasGrowth.congr (h : HasGrowth a f) (hfg : ∀ᶠ s in atTop, ∀ t, g s t = f s t) :
    HasGrowth a g := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, (hC.and hfg).mono fun s hs t => hs.2 t ▸ hs.1 t⟩

theorem HasGrowth.sub (h : HasGrowth a f) (h' : HasGrowth a g) :
    HasGrowth a fun s t => f s t - g s t := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', (hC.and hC').mono fun s hs t => (norm_sub_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hs.1 t) (hs.2 t)

theorem HasGrowth.neg (h : HasGrowth a f) : HasGrowth a fun s t => -f s t := by
  simpa only [HasGrowth, norm_neg] using h

theorem IsPeriodicField.isEndField (hf : IsPeriodicField f) : IsEndField f :=
  ⟨0, hf.smooth.contDiffOn, fun s _ => hf.periodic s⟩

theorem IsEndField.sub (hf : IsEndField f) (hg : IsEndField g) :
    IsEndField fun s t => f s t - g s t := by
  obtain ⟨R, hR, hp⟩ := hf
  obtain ⟨R', hR', hp'⟩ := hg
  refine ⟨max R R', (hR.mono ?_).sub (hR'.mono ?_), fun s hs =>
    (hp s ((le_max_left _ _).trans_lt hs)).sub (hp' s ((le_max_right _ _).trans_lt hs))⟩
  · exact prod_mono (Ioi_subset_Ioi (le_max_left _ _)) subset_rfl
  · exact prod_mono (Ioi_subset_Ioi (le_max_right _ _)) subset_rfl

theorem IsEndField.eventually_contDiffAt (hf : IsEndField f) :
    ∀ᶠ s in atTop, ∀ t, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) (s, t) := by
  obtain ⟨R, hR, -⟩ := hf
  filter_upwards [eventually_gt_atTop R] with s hs t
  exact hR.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs, mem_univ t⟩)

theorem isEndField_cylinderOperator (hf : IsEndField f) (hA : IsSymmetricLoop A) :
    IsEndField (cylinderOperator (fun _ => A) f) := by
  obtain ⟨R, hR, hp⟩ := hf
  have ho : IsOpen (Ioi R ×ˢ univ : Set (ℝ × ℝ)) := isOpen_Ioi.prod isOpen_univ
  have h1 := hR.fderiv_of_isOpen ho (m := ∞) (by simp)
  refine ⟨R, (((h1.clm_apply contDiffOn_const).add (contDiffOn_const.mul (h1.clm_apply
    contDiffOn_const))).add ((hA.contDiff.comp contDiff_snd).contDiffOn.clm_apply hR)).congr
      fun q hq => cylinderOperator_eq _ (hR.contDiffAt (ho.mem_nhds hq)), fun s hs t => ?_⟩
  have h2 : (fun s' => f s' (t + 1)) =ᶠ[𝓝 s] fun s' => f s' t := by
    filter_upwards [Ioi_mem_nhds hs] with s' hs'
    exact hp s' hs' t
  have h3 : deriv (f s) (t + 1) = deriv (f s) t := by
    rw [← deriv_comp_add_const, show (fun t => f s (t + 1)) = f s from funext (hp s hs)]
  rw [cylinderOperator, cylinderOperator, h2.deriv_eq, h3, hA.periodic, hp s hs]

/-- The operator on a difference. -/
theorem IsEndField.cylinderOperator_sub (hf : IsEndField f) (hg : IsEndField g)
    (S : ℝ → ℝ → ℂ →L[ℝ] ℂ) : ∀ᶠ s in atTop, ∀ t,
      cylinderOperator S (fun s t => f s t - g s t) s t =
        cylinderOperator S f s t - cylinderOperator S g s t := by
  filter_upwards [hf.eventually_contDiffAt, hg.eventually_contDiffAt] with s hs hs' t
  rw [cylinderOperator_eq S ((hs t).sub (hs' t)), cylinderOperator_eq S (hs t),
    cylinderOperator_eq S (hs' t), fderiv_fun_sub ((hs t).differentiableAt (by simp))
      ((hs' t).differentiableAt (by simp)), sub_apply, sub_apply, map_sub]
  ring

/-- The operator on a function with an exponential weight. -/
theorem cylinderOperator_exp_mul {s t : ℝ} (A : ℝ → ℂ →L[ℝ] ℂ)
    (hf : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) (s, t)) (a : ℝ) :
    cylinderOperator (fun _ => A) (fun s t => Real.exp (a * s) * f s t) s t = Real.exp (a * s) *
      cylinderOperator (fun _ t => A t + a • .id ℝ ℂ) f s t := by
  have h1 := (hf.differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  have h3 := h1.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have h4 : HasDerivAt (fun s => (Real.exp (a * s) : ℂ)) (a * Real.exp (a * s) : ℝ) s :=
    ((((hasDerivAt_id s).const_mul a).exp).congr_deriv (by simp [mul_comm])).ofReal_comp
  have h5 : deriv (fun s' => Real.exp (a * s') * f s' t) s = _ := (h4.mul h2).deriv
  have h6 : deriv (fun t => Real.exp (a * s) * f s t) t = _ := (h3.const_mul _).deriv
  have h7 : A t (Real.exp (a * s) * f s t) = Real.exp (a * s) * A t (f s t) := by
    rw [← real_smul, map_smul, real_smul]
  rw [cylinderOperator_eq _ hf]
  change deriv (fun s' => Real.exp (a * s') * f s' t) s +
    I * deriv (fun t => Real.exp (a * s) * f s t) t + A t (Real.exp (a * s) * f s t) =
      _ * (_ + _ + (A t (f s t) + a • f s t))
  rw [h5, h6, h7, real_smul]
  push_cast
  simp only [Function.comp_apply, id]
  ring

variable (hA : IsSymmetricLoop A)
include hA

/-- **Decay.**  The solution grows at most like the right hand side if all rates between are
nondegenerate. -/
theorem IsEndField.hasGrowth (hf : IsEndField f) (hab : a ≤ b)
    (hn : ∀ c ∈ Icc a b, IsNondegeneratePotential fun t => A t + c • .id ℝ ℂ) (h : HasGrowth b f)
    (h' : HasGrowth a (cylinderOperator (fun _ => A) f)) : HasGrowth a f := by
  obtain ⟨R, hR, hp⟩ := hf
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  obtain ⟨R', hR'⟩ := eventually_atTop.1 (hC.and hC')
  have h1 (c : ℝ) : (fun t => A t - c • ContinuousLinearMap.id ℝ ℂ) =
      fun t => A t + (-c) • ContinuousLinearMap.id ℝ ℂ := funext fun t => by
    ext1 z
    simp [sub_eq_add_neg]
  obtain ⟨D, hD⟩ := exists_decay hA.contDiff hA.periodic hA.inner_apply (neg_le_neg hab)
    (fun c hc => h1 c ▸ hn (-c) ⟨le_neg.1 hc.2, neg_le.1 hc.1⟩)
    (R := max R R') (S := fun _ => A) (fun ε hε => ⟨0, fun s _ t => by simpa using hε.le⟩)
    (hR.mono (prod_mono (Ioi_subset_Ioi (le_max_left _ _)) subset_rfl))
    (fun s hs => hp s ((le_max_left _ _).trans_lt hs))
    ⟨C, fun s hs t => by simpa using (hR' s ((le_max_right _ _).trans hs.le)).1 t⟩
    ⟨C', fun s hs t => by simpa using (hR' s ((le_max_right _ _).trans hs.le)).2 t⟩
  exact ⟨D, (eventually_gt_atTop (max R R')).mono fun s hs t => by simpa using hD s hs t⟩

/-- **Solutions** for right hand sides that grow or decay exponentially. -/
theorem exists_solution_end (hn : IsNondegeneratePotential fun t => A t + a • .id ℝ ℂ)
    (hg : IsEndField g) (h : HasGrowth a g) : ∃ f, IsPeriodicField f ∧ HasGrowth a f ∧
      ∀ᶠ s in atTop, ∀ t, cylinderOperator (fun _ => A) f s t = g s t := by
  obtain ⟨R, hR, hp⟩ := hg
  obtain ⟨C, hC⟩ := h
  obtain ⟨R', hR'⟩ := eventually_atTop.1 hC
  set s₁ := max (R + 1) R'
  have hs₁ : R < s₁ := (lt_add_one R).trans_le (le_max_left _ _)
  have h0 {s : ℝ} (hs : s ≤ s₁) : Real.smoothTransition (s - s₁) = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)
  have hk := isPeriodicField_cutoff hs₁ hR hp
    (χ := fun s => Real.smoothTransition (s - s₁) * Real.exp (-(a * s)))
    ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul (by fun_prop))
    fun s hs => by rw [h0 hs, zero_mul]
  have hAa := hA.add_smul_id a
  have hb (s t : ℝ) : ‖(Real.smoothTransition (s - s₁) * Real.exp (-(a * s))) • g s t‖ ≤ |C| := by
    rcases le_total s s₁ with hs | hs
    · rw [h0 hs, zero_mul, zero_smul, norm_zero]
      exact abs_nonneg C
    · rw [mul_smul, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _), norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)).trans ?_
      have h2 := mul_le_mul_of_nonneg_left (hR' s ((le_max_right _ _).trans hs) t)
        (Real.exp_pos (-(a * s))).le
      rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
      exact h2.trans (le_abs_self C)
  obtain ⟨_, -, h1⟩ :=
    exists_bounded_solution_potential hAa.contDiff hAa.periodic hAa.inner_apply hn
  obtain ⟨f, hf, ⟨D, hD⟩, he⟩ := h1 _ hk ⟨_, hb⟩
  refine ⟨fun s t => Real.exp (a * s) * f s t, ⟨?_, fun s => ?_⟩, ⟨D, .of_forall fun s t => ?_⟩, ?_⟩
  · exact (ofRealCLM.contDiff.comp (f := fun q : ℝ × ℝ => Real.exp (a * q.1)) (by fun_prop)).mul
      hf.smooth
  · exact fun t => by simp only [hf.periodic s t]
  · rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hD s t) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (s₁ + 1)] with s hs t
    have h2 : Real.smoothTransition (s - s₁) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [cylinderOperator_exp_mul A hf.smooth.contDiffAt, he]
    dsimp only
    rw [h2, one_mul, real_smul, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ofReal_one, one_mul]

/-- **The part in the kernel.**  If the right hand side decays and the solution does not grow faster
than the constants allow, the solution without its part in the kernel decays like the right hand
side. -/
theorem exists_sub_kernel {r : ℝ} (hr : 0 < r)
    (hn : ∀ c : ℝ, c ≠ 0 → |c| ≤ r → IsNondegeneratePotential fun t => A t + c • .id ℝ ℂ)
    (hf : IsEndField f) (h : HasGrowth r f) (hb : 0 < b) (hbr : b ≤ r)
    (h' : HasGrowth (-b) (cylinderOperator (fun _ => A) f)) :
    ∃ e : loops, loopOperator hA e = 0 ∧ ∀ c ≤ r, HasGrowth (-c) (cylinderOperator (fun _ => A) f) →
      HasGrowth (-c) fun s t => f s t - (e : ℝ → ℂ) t := by
  -- a solution that decays
  obtain ⟨g, hg, hg', h1⟩ := exists_solution_end hA (hn (-b) (neg_ne_zero.2 hb.ne') (by
    rwa [abs_neg, abs_of_pos hb])) (isEndField_cylinderOperator hf hA) h'
  have hfg := hf.sub hg.isEndField
  have h2 : ∀ᶠ s in atTop, ∀ t,
      cylinderOperator (fun _ => A) (fun s t => f s t - g s t) s t = 0 := by
    filter_upwards [h1, hf.cylinderOperator_sub hg.isEndField fun _ => A] with s hs hs' t
    rw [hs', hs, sub_self]
  obtain ⟨B, h3⟩ := h.sub (hg'.mono (by linarith : -b ≤ r))
  obtain ⟨R, hR, hp⟩ := id hfg
  obtain ⟨R', hR'⟩ := eventually_atTop.1 ((h2.and h3).and (eventually_gt_atTop R))
  -- the difference has a leading term
  let k (s t : ℝ) : ℂ := Real.exp (-r * s) * (f s t - g s t)
  have hk : IsPeriodicOn (Ioi R') fun z : ℝ × ℝ => k z.1 z.2 := by
    refine ⟨(ofRealCLM.contDiff.comp (f := fun q : ℝ × ℝ => Real.exp (-r * q.1))
      (by fun_prop)).contDiffOn.mul (hR.mono fun z hz => ⟨(hR' _ (le_of_lt hz)).2, mem_univ _⟩),
      fun s t hs => ?_⟩
    have h4 := hp s (hR' s (le_of_lt hs)).2 t
    simp only [k]
    exact congrArg (_ * ·) h4
  have hkA (s : ℝ) (hs : R' < s) (t : ℝ) :
      cylinderOperator (fun _ t => A t + r • .id ℝ ℂ) k s t = 0 := by
    have h4 : (fun (_ : ℝ) t => A t + r • ContinuousLinearMap.id ℝ ℂ +
        (-r) • ContinuousLinearMap.id ℝ ℂ) = fun _ => A := funext fun _ => funext fun t => by
      ext1 z
      simp
    have h5 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2 - g q.1 q.2) (s, t) :=
      hR.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (mk_mem_prod (mem_Ioi.2 (hR' s hs.le).2) (mem_univ t)))
    refine (cylinderOperator_exp_mul (f := fun s t => f s t - g s t) (fun t => A t + r • .id ℝ ℂ) h5
      (-r)).trans ?_
    rw [h4, (hR' s hs.le).1.1, mul_zero]
  have h4 : (fun z : ℝ × ℝ => k z.1 z.2) =ᶠ[comap Prod.fst atTop] 0 ∨
      ∃ (μ : ℝ) (e : loops) (ρ : ℝ), μ ≤ 0 ∧ e ≠ 0 ∧
        loopOperator (hA.add_smul_id r) e = μ • e ∧ 0 < ρ ∧ ρ ≤ 1 ∧
          HasDecay (ρ - μ) fun z => k z.1 z.2 - Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2 := by
    refine exists_leading_term_fixed (hA.add_smul_id r) one_pos (s₀ := R')
      (A := fun z => A z.2 + r • .id ℝ ℂ) (B := B) ?_ ?_ hk (fun z hz => ?_) fun z hz => ?_
    · simp only [sub_self]
      exact ⟨⟨0, contDiffOn_const⟩, fun n => .of_bound 0 (.of_forall fun z => by
        rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, zero_mul])⟩
    · exact ⟨((hA.add_smul_id r).contDiff.comp contDiff_snd).contDiffOn, fun s t _ =>
        (hA.add_smul_id r).periodic t⟩
    · exact (cylinderOperator_eq _ (hk.contDiffAt isOpen_Ioi hz)).symm.trans (hkA _ hz _)
    · have h4 := mul_le_mul_of_nonneg_left ((hR' _ (le_of_lt hz)).1.2 z.2)
        (Real.exp_pos (-r * z.1)).le
      rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at h4
      rwa [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
  have hku (s t : ℝ) : f s t - g s t = Real.exp (r * s) * k s t := by
    rw [← mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
      ofReal_one, one_mul]
  have h5 : ∃ (e : loops) (ρ : ℝ), 0 < ρ ∧ loopOperator hA e = 0 ∧
      HasGrowth (-ρ) fun s t => f s t - g s t - (e : ℝ → ℂ) t := by
    rcases h4 with h4 | ⟨μ, e, ρ, hμ, he, he', hρ, -, h4⟩
    · refine ⟨0, 1, one_pos, map_zero _, 0, (eventually_comap.1 h4).mono fun s hs t => ?_⟩
      have h5 : k s t = 0 := hs (s, t) rfl
      have h6 : ((0 : loops) : ℝ → ℂ) t = 0 := rfl
      dsimp only
      rw [hku, h5, h6, mul_zero, sub_zero, norm_zero, zero_mul]
    obtain ⟨C, hC0, hC⟩ := h4.exists_forall_norm_le
    have h5 (t : ℝ) : I * deriv (e : ℝ → ℂ) t + A t ((e : ℝ → ℂ) t) = -(μ + r) * (e : ℝ → ℂ) t := by
      have h6 := congrFun (congrArg Subtype.val he') t
      rw [loopOperator_apply] at h6
      have h7 : -I * deriv (e : ℝ → ℂ) t - (A t ((e : ℝ → ℂ) t) + r * (e : ℝ → ℂ) t) =
        μ * (e : ℝ → ℂ) t := h6
      linear_combination -h7
    have h6 {s t : ℝ}
        (hs : ‖k s t - Real.exp (μ * s) • (e : ℝ → ℂ) t‖ ≤ C * Real.exp (-(ρ - μ) * s)) :
        ‖f s t - g s t - Real.exp ((μ + r) * s) • (e : ℝ → ℂ) t‖ ≤
          C * Real.exp ((μ + r - ρ) * s) := by
      have h7 : f s t - g s t - Real.exp ((μ + r) * s) • (e : ℝ → ℂ) t =
          Real.exp (r * s) * (k s t - Real.exp (μ * s) • (e : ℝ → ℂ) t) := by
        rw [hku, add_comm μ, add_mul, Real.exp_add, real_smul, real_smul, ofReal_mul]
        ring
      rw [h7, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf
    by_cases hμr : μ + r = 0
    · refine ⟨e, ρ, hρ, Subtype.ext (funext fun t => ?_), C, hC.mono fun s hs t => ?_⟩
      · rw [loopOperator_apply]
        have h7 := h5 t
        rw [← ofReal_add, hμr, ofReal_zero, neg_zero, zero_mul] at h7
        refine Eq.trans ?_ (neg_eq_zero.2 h7)
        ring
      · simpa [hμr] using h6 (hs t)
    -- there are no other eigenvalues near zero
    have h7 : μ + r < -r := by
      by_contra! h7
      refine he (Subtype.ext (hn (μ + r) hμr (abs_le.2 ⟨h7, by linarith⟩) _ (differentiable_loop e)
        (periodic_loop e) fun t => ?_))
      have h8 : I * deriv (e : ℝ → ℂ) t + (A t ((e : ℝ → ℂ) t) + ((μ + r : ℝ) : ℂ) *
          (e : ℝ → ℂ) t) = 0 := by
        push_cast
        linear_combination h5 t
      exact h8
    obtain ⟨K, hK⟩ := exists_norm_le_of_periodic (contDiff_loop e).continuous (periodic_loop e)
    refine ⟨0, -(μ + r), by linarith, map_zero _, K + C, ?_⟩
    filter_upwards [hC, eventually_ge_atTop 0] with s hs hs0 t
    have h8 := (h6 (hs t)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (by nlinarith : (μ + r - ρ) * s ≤ (μ + r) * s)) hC0)
    have h9 := mul_le_mul_of_nonneg_left (hK t) (Real.exp_pos ((μ + r) * s)).le
    have h10 : ((0 : loops) : ℝ → ℂ) t = 0 := rfl
    have h11 := norm_add_le (f s t - g s t - Real.exp ((μ + r) * s) • (e : ℝ → ℂ) t)
      (Real.exp ((μ + r) * s) • (e : ℝ → ℂ) t)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h11
    rw [h10, sub_zero, neg_neg, add_mul]
    linarith
  obtain ⟨e, ρ, hρ, he, h6⟩ := h5
  refine ⟨e, he, fun c hcr h' => ?_⟩
  have he' : IsPeriodicField fun _ => (e : ℝ → ℂ) :=
    ⟨(contDiff_loop e).comp contDiff_snd, fun _ => periodic_loop e⟩
  have h7 := hf.sub he'.isEndField
  have h8 : HasGrowth (-min ρ b) fun s t => f s t - (e : ℝ → ℂ) t :=
    ((h6.mono (neg_le_neg (min_le_left ρ b))).sub
      (hg'.mono (neg_le_neg (min_le_right ρ b))).neg).congr (.of_forall fun s t => by ring)
  rcases le_total c (min ρ b) with hc | hc
  · exact h8.mono (neg_le_neg hc)
  refine h7.hasGrowth hA (neg_le_neg hc) (fun x hx => ?_) h8 (h'.congr ?_)
  · have h9 : x < 0 := hx.2.trans_lt (neg_lt_zero.2 (lt_min hρ hb))
    exact hn x h9.ne (abs_le.2 ⟨by linarith [hx.1], by linarith⟩)
  · filter_upwards [hf.cylinderOperator_sub he'.isEndField fun _ => A] with s hs t
    have h9 := congrFun (congrArg Subtype.val he) t
    rw [loopOperator_apply] at h9
    have h10 : cylinderOperator (fun _ => A) (fun _ => (e : ℝ → ℂ)) s t = 0 := by
      rw [cylinderOperator, deriv_const, zero_add]
      have h11 : -I * deriv (e : ℝ → ℂ) t - A t ((e : ℝ → ℂ) t) = 0 := h9
      linear_combination -h11
    rw [hs, h10, sub_zero]

end FarFloer.Taubes
