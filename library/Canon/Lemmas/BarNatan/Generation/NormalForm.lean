/-
Changing a cobordism to a normal form near a critical point.
-/
import Canon.Lemmas.BarNatan.Generation.CriticalSlab
import Canon.Lemmas.BarNatan.Generation.QuadraticForm
import Canon.Lemmas.BarNatan.Generation.Rescaling

/-!
# The normal form of a critical point

Let `(z₀, t₀)` be a non-degenerate critical point of the height on the surface `F = 0`.  A homotopy
of `F` near it, with regular zeros, makes `F` the function `Re (μ (z - z₀)²)` or `ν ‖z - z₀‖²` plus
a multiple of the height, near a point just above the old one, and no other critical point comes up.

## Main results

* `BarNatan.DiskCob3.exists_normalForm`
-/

open Set Metric Topology Filter
open scoped ContDiff

noncomputable section

namespace BarNatan.DiskCob3

open Real (smoothTransition)

/-- A continuous function that takes values in an open set for one parameter and all points of a
compact set does so for the parameters near it. -/
theorem eventually_forall_mem {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y → Z} (hf : Continuous fun p : X × Y => f p.1 p.2) {K : Set Y}
    (hK : IsCompact K) {U : Set Z} (hU : IsOpen U) {x : X} (h : ∀ y ∈ K, f x y ∈ U) :
    ∀ᶠ x' in 𝓝 x, ∀ y ∈ K, f x' y ∈ U :=
  hK.eventually_forall_of_forall_eventually fun y hy =>
    hf.continuousAt.eventually (hU.mem_nhds (h y hy))

/-- A non-degenerate quadratic function may be changed to one of the two normal forms through
non-degenerate ones. -/
theorem exists_conformal {μ : ℂ} {ν : ℝ} (h : ‖μ‖ ≠ ‖ν‖) : ∃ (q : ℂ → ℝ) (m C : ℝ),
    ((∃ μ : ℂ, μ ≠ 0 ∧ q = fun v => (μ * v ^ 2).re) ∨ ∃ ν : ℝ, ν ≠ 0 ∧ q = fun v => ν * ‖v‖ ^ 2) ∧
      0 < m ∧ 0 ≤ C ∧ (∀ τ ∈ Icc (0 : ℝ) 1, ∀ v, m * ‖v‖ ≤
        ‖fderiv ℝ (quadForm μ ν) v + τ • (fderiv ℝ q v - fderiv ℝ (quadForm μ ν) v)‖) ∧
      ∀ v, |q v - quadForm μ ν v| ≤ C * ‖v‖ ^ 2 := by
  have key : ∀ (μ' : ℂ) (ν' τ : ℝ) (v : ℂ), fderiv ℝ (quadForm μ ν) v +
      τ • (fderiv ℝ (quadForm μ' ν') v - fderiv ℝ (quadForm μ ν) v) =
        fderiv ℝ (quadForm (μ + τ * (μ' - μ)) (ν + τ * (ν' - ν))) v := fun μ' ν' τ v => by
    ext u
    rw [add_apply, smul_apply, sub_apply, fderiv_quadForm, fderiv_quadForm, fderiv_quadForm,
      smul_eq_mul]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  have hle : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ x → (1 - τ) * x ≤ x := fun τ hτ x hx =>
    mul_le_of_le_one_left hx (by linarith [hτ.1])
  rcases lt_or_gt_of_ne h with h | h
  · have hν : ν ≠ 0 := norm_pos_iff.1 ((norm_nonneg μ).trans_lt h)
    have hq : quadForm 0 ν = fun v => ν * ‖v‖ ^ 2 := funext fun v => by simp [quadForm]
    refine ⟨quadForm 0 ν, 2 * (‖ν‖ - ‖μ‖), ‖μ‖, Or.inr ⟨ν, hν, hq⟩, by linarith, norm_nonneg _,
      fun τ hτ v => ?_, fun v => ?_⟩
    · rw [key]
      refine le_trans ?_ (le_norm_fderiv_quadForm _ _ v)
      rw [sub_self, mul_zero, add_zero, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)) two_pos.le
      have e : μ + τ * (0 - μ) = ((1 - τ : ℝ) : ℂ) * μ := by
        push_cast
        ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hτ.2] : 0 ≤ 1 - τ),
        abs_sub_comm]
      exact le_abs.2 (Or.inl (by linarith [hle τ hτ _ (norm_nonneg μ)]))
    · have e : quadForm 0 ν v - quadForm μ ν v = -(μ * v ^ 2).re := by simp [quadForm]
      rw [e, abs_neg]
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_pow])
  · have hμ : μ ≠ 0 := norm_pos_iff.1 ((norm_nonneg ν).trans_lt h)
    have hq : quadForm μ 0 = fun v => (μ * v ^ 2).re := funext fun v => by simp [quadForm]
    refine ⟨quadForm μ 0, 2 * (‖μ‖ - ‖ν‖), ‖ν‖, Or.inl ⟨μ, hμ, hq⟩, by linarith, norm_nonneg _,
      fun τ hτ v => ?_, fun v => ?_⟩
    · rw [key]
      refine le_trans ?_ (le_norm_fderiv_quadForm _ _ v)
      rw [sub_self, mul_zero, add_zero, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)) two_pos.le
      have e : ν + τ * (0 - ν) = (1 - τ) * ν := by ring
      rw [e, norm_mul, Real.norm_of_nonneg (by linarith [hτ.2] : 0 ≤ 1 - τ)]
      exact le_abs.2 (Or.inl (by linarith [hle τ hτ _ (norm_nonneg ν)]))
    · have e : quadForm μ 0 v - quadForm μ ν v = -(ν * ‖v‖ ^ 2) := by simp [quadForm]
      rw [e, abs_neg, abs_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v‖)]

/-- **The normal form of a critical point.**  Let `(z₀, t₀)` be a non-degenerate critical point of
its level of `F`.  A homotopy `G` of `F` with regular zeros, supported near this point, replaces it
by one critical point in normal form just above it. -/
theorem exists_normalForm {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hreg : ∀ p, F p = 0 → fderiv ℝ F p ≠ 0) {z₀ : ℂ} {t₀ : ℝ} (h0 : F (z₀, t₀) = 0)
    (hcrit : fderiv ℝ (fun w => F (w, t₀)) z₀ = 0)
    (hnd : ∀ v, v ≠ 0 → fderiv ℝ (fun w => fderiv ℝ (fun u => F (u, t₀)) w) z₀ v ≠ 0)
    {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hUz : (z₀, t₀) ∈ U) :
    ∃ (G : ℝ → ℂ × ℝ → ℝ) (K : Set (ℂ × ℝ)) (q : ℂ → ℝ) (c t₁ : ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℝ) => G p.1 p.2) ∧ G 0 = F ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ σ, ∀ p ∉ K, G σ p = F p) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ p, G σ p = 0 → fderiv ℝ (G σ) p ≠ 0) ∧ t₀ < t₁ ∧
      (z₀, t₀) ∈ K ∧ (z₀, t₁) ∈ K ∧
      ((∃ μ : ℂ, μ ≠ 0 ∧ q = fun v => (μ * v ^ 2).re) ∨ ∃ ν : ℝ, ν ≠ 0 ∧ q = fun v => ν * ‖v‖ ^ 2) ∧
      c ≠ 0 ∧ (∀ᶠ p in 𝓝 (z₀, t₁), G 1 p = q (p.1 - z₀) + c * (p.2 - t₁)) ∧
      ∀ z t, (z, t) ∈ K → G 1 (z, t) = 0 → fderiv ℝ (fun w => G 1 (w, t)) z = 0 →
        z = z₀ ∧ t = t₁ := by
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  set c := fderiv ℝ F (z₀, t₀) (0, 1) with hc
  have hc0 : c ≠ 0 := fderiv_zero_one_ne_zero (hd _) (hreg _ h0) hcrit
  -- the quadratic part
  have hsnd : ∀ v u, fderiv ℝ (fun w => fderiv ℝ (fun u => F (u, t₀)) w) z₀ v u =
      fderiv ℝ (fderiv ℝ F) (z₀, t₀) (v, 0) (u, 0) := fun v u => by
    rw [fderiv_fderiv_level hF]
    rfl
  have hsymm : ∀ v u, fderiv ℝ (fderiv ℝ F) (z₀, t₀) v u = fderiv ℝ (fderiv ℝ F) (z₀, t₀) u v :=
    (hF.contDiffAt (x := (z₀, t₀))).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  obtain ⟨μ, ν, hμν, hb⟩ := exists_quadForm
    (b := (2⁻¹ : ℝ) • fderiv ℝ (fun w => fderiv ℝ (fun u => F (u, t₀)) w) z₀)
    (fun v u => by simp only [smul_apply, hsnd, hsymm (v, 0) (u, 0)])
    fun v hv h => hnd v hv (by simpa using h)
  obtain ⟨q, m, C, hq, hm, hC, hmq, hCq⟩ := exists_conformal hμν
  have hqq : IsQuadratic q := by
    rcases hq with ⟨μ, hμ, rfl⟩ | ⟨ν, hν, rfl⟩
    exacts [isQuadratic_re hμ, isQuadratic_norm hν]
  have hqs := hqq.contDiff
  -- the slow interpolation in the scale one
  obtain ⟨θ, hθs, ⟨R, hR⟩, hθ1, hθI, hθη⟩ := exists_slow_cutoff (η := m / (C + 1)) (by positivity)
  have hCη : C * (m / (C + 1)) < m := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨w, hws, hw1, hw0, hwI⟩ : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ s, |s| ≤ 1 → w s = 1) ∧
      (∀ s, 2 ≤ |s| → w s = 0) ∧ ∀ s, w s ∈ Icc (0 : ℝ) 1 :=
    ⟨fun s => smoothTransition (2 - s ^ 2),
      Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)),
      fun s hs => Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs s, abs_nonneg s]),
      fun s hs => Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs s, abs_nonneg s]),
      fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  obtain ⟨H, hHs, hH, hH0⟩ := exists_rescaling (f := fun x => F ((z₀, t₀) + x))
    (hF.comp (contDiff_const.add contDiff_id)) (by simpa using h0) fun v => by
      rw [fderiv_comp_add_left, add_zero]
      rw [fderiv_level (hd _)] at hcrit
      exact DFunLike.congr_fun hcrit v
  have hH0' : ∀ v s, H (0, (v, s)) = quadForm μ ν v + c * s := fun v s => by
    have e : fderiv ℝ (fun x => F ((z₀, t₀) + x)) = fun x => fderiv ℝ F ((z₀, t₀) + x) :=
      funext fun x => fderiv_comp_add_left _
    have e1 : fderiv ℝ (fun x => F ((z₀, t₀) + x)) 0 = fderiv ℝ F (z₀, t₀) := by
      rw [fderiv_comp_add_left, add_zero]
    have e2 : fderiv ℝ (fderiv ℝ fun x => F ((z₀, t₀) + x)) 0 =
        fderiv ℝ (fderiv ℝ F) (z₀, t₀) := by
      rw [e, fderiv_comp_add_left, add_zero]
    rw [hH0, e1, e2, ← hsnd, ← hb, mul_comm s]
    rfl
  let G₁ : ℝ → ℝ → ℂ × ℝ → ℝ := fun r σ x =>
    H (r, x) - σ * (θ x.1 * w x.2) * (H (r, x) - q x.1 - c * (x.2 - r))
  have hG₁ : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℂ × ℝ) => G₁ p.1.1 p.1.2 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℂ × ℝ) => H (p.1.1, p.2) :=
      hHs.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℂ × ℝ) => p.2.1 := contDiff_fst.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℂ × ℝ) => p.2.2 := contDiff_snd.comp contDiff_snd
    exact h1.sub (((contDiff_snd.comp contDiff_fst).mul ((hθs.comp h2).mul (hws.comp h3))).mul
      ((h1.sub (hqs.comp h2)).sub (contDiff_const.mul (h3.sub (contDiff_fst.comp contDiff_fst)))))
  have hG₁d : ∀ r σ, Differentiable ℝ (G₁ r σ) := fun r σ =>
    (hG₁.comp (contDiff_prodMk_right (r, σ))).differentiable (by simp)
  have hG₁' : Continuous fun p : (ℝ × ℝ) × (ℂ × ℝ) => fderiv ℝ (G₁ p.1.1 p.1.2) p.2 := by
    refine (ContDiff.fderiv (n := 0) (m := ∞) (f := fun p : (ℝ × ℝ) × (ℂ × ℝ) => G₁ p.1.1 p.1.2)
      (g := Prod.snd) ?_ contDiff_snd (by simp)).continuous
    exact hG₁.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hmodel : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ v s, v ≠ 0 → fderiv ℝ (fun u => G₁ 0 σ (u, s)) v ≠ 0 := by
    intro σ hσ v s hv
    have e : (fun u => G₁ 0 σ (u, s)) = fun u =>
        quadForm μ ν u + σ * w s * θ u * (q u - quadForm μ ν u) + c * s := funext fun u => by
      simp only [G₁, hH0']
      ring
    rw [e, fderiv_add_const]
    exact fderiv_interpolate_ne_zero ((contDiff_quadForm μ ν).differentiable (by simp))
      (hqs.differentiable (by simp)) (hθs.differentiable (by simp)) hmq hCq hC hCη hθI hθη
      ⟨mul_nonneg hσ.1 (hwI s).1, mul_le_one₀ hσ.2 (hwI s).1 (hwI s).2⟩ hv
  have hcentre : ∀ σ s, G₁ 0 σ (0, s) = c * s := fun σ s => by
    simp only [G₁, hH0', hqq.zero, quadForm]
    simp
  have hmodel' : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x, fderiv ℝ (G₁ 0 σ) x ≠ 0 := by
    rintro σ hσ ⟨v, s⟩ h
    by_cases hv : v = 0
    · subst hv
      have h1 := (hG₁d 0 σ (0, s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s (0 : ℂ)).prodMk (hasDerivAt_id s))
      have h2 : G₁ 0 σ ∘ Prod.mk 0 = fun s => c * s := funext fun s => hcentre σ s
      rw [h2, h] at h1
      exact hc0 (by simpa using ((hasDerivAt_id s).const_mul c).unique h1)
    · refine hmodel σ hσ v s hv ?_
      rw [fderiv_level (hG₁d 0 σ _), h]
      rfl
  -- a scale at which the changed function is near the model
  set box : Set (ℂ × ℝ) := closedBall 0 R ×ˢ Icc (-2) 2 with hbox
  have hboxc : IsCompact box := (isCompact_closedBall _ _).prod isCompact_Icc
  have J1 := eventually_forall_mem (x := (0 : ℝ)) (K := Icc (0 : ℝ) 1 ×ˢ box)
    (f := fun (r : ℝ) (y : ℝ × (ℂ × ℝ)) => fderiv ℝ (G₁ r y.1) y.2) (U := {0}ᶜ)
    (hG₁'.comp (f := fun p : ℝ × (ℝ × (ℂ × ℝ)) => ((p.1, p.2.1), p.2.2)) (by fun_prop))
    (isCompact_Icc.prod hboxc) isOpen_compl_singleton fun y hy => hmodel' y.1 hy.1 y.2
  have J2 := eventually_forall_mem (x := (0 : ℝ)) (K := box \ (ball 0 1 ×ˢ Ioo (-1) 1))
    (f := fun (r : ℝ) (x : ℂ × ℝ) => (G₁ r 1 x, (fderiv ℝ (G₁ r 1) x).comp (.inl ℝ ℂ ℝ)))
    (U := {0}ᶜ)
    ((hG₁.continuous.comp (f := fun p : ℝ × (ℂ × ℝ) => ((p.1, 1), p.2)) (by fun_prop)).prodMk
      ((hG₁'.comp (f := fun p : ℝ × (ℂ × ℝ) => ((p.1, 1), p.2)) (by fun_prop)).clm_comp
        continuous_const)) (hboxc.diff (isOpen_ball.prod isOpen_Ioo)) isOpen_compl_singleton
    fun ⟨v, s⟩ hx h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (mem_singleton_iff.1 h)
      by_cases hv : v = 0
      · subst hv
        have h3 : c * s = 0 := (hcentre 1 s).symm.trans h1
        rw [(mul_eq_zero.1 h3).resolve_left hc0] at hx
        exact hx.2 ⟨mem_ball_self one_pos, by norm_num, one_pos⟩
      · refine hmodel 1 ⟨zero_le_one, le_rfl⟩ v s hv ?_
        rw [fderiv_level (hG₁d 0 1 _)]
        exact h2
  have J3 := eventually_forall_mem (x := (0 : ℝ)) (K := box) (U := U)
    (f := fun (r : ℝ) (x : ℂ × ℝ) => (z₀ + r • x.1, t₀ + r ^ 2 * x.2)) (by fun_prop) hboxc hU
    fun x _ => by simpa using hUz
  obtain ⟨r, ⟨⟨⟨j1, j2⟩, j3⟩, hr1⟩, hr⟩ : ∃ r : ℝ, (((_ ∧ _) ∧ _) ∧ r < 1) ∧ 0 < r :=
    (((((J1.and J2).and J3).and (gt_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  -- the changed function
  let A : ℂ × ℝ → ℂ × ℝ := fun x => (z₀ + r • x.1, t₀ + r ^ 2 * x.2)
  let G : ℝ → ℂ × ℝ → ℝ := fun σ p => F p - σ * (θ (r⁻¹ • (p.1 - z₀)) *
    w ((r ^ 2)⁻¹ * (p.2 - t₀))) * (F p - q (p.1 - z₀) - c * (p.2 - t₀ - r ^ 3))
  have hr0 : r ≠ 0 := hr.ne'
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hA : ∀ p, A (r⁻¹ • (p.1 - z₀), (r ^ 2)⁻¹ * (p.2 - t₀)) = p := fun p =>
    Prod.ext (by simp [A, hr0]) (by simp [A, mul_inv_cancel_left₀ hr2])
  have hA' : ∀ x, (r⁻¹ • ((A x).1 - z₀), (r ^ 2)⁻¹ * ((A x).2 - t₀)) = x := fun x =>
    Prod.ext (by simp [A, hr0]) (by simp [A, inv_mul_cancel_left₀ hr2])
  have hGA : ∀ σ x, G σ (A x) = r ^ 2 * G₁ r σ x := fun σ x => by
    have e0 : r⁻¹ • ((A x).1 - z₀) = x.1 := congrArg Prod.fst (hA' x)
    have e1 : (r ^ 2)⁻¹ * ((A x).2 - t₀) = x.2 := congrArg Prod.snd (hA' x)
    have e2 : F (A x) = r ^ 2 * H (r, x) := by
      rw [← hH]
      rfl
    have e3 : q ((A x).1 - z₀) = r ^ 2 * q x.1 := by
      rw [← hqq.smul]
      simp [A]
    have e4 : (A x).2 - t₀ - r ^ 3 = r ^ 2 * (x.2 - r) := by
      simp only [A]
      ring
    simp only [G, G₁]
    rw [e0, e1, e2, e3, e4]
    ring
  have hGs : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => G p.1 p.2 := by
    have h2 : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => p.2.1 - z₀ :=
      (contDiff_fst.comp contDiff_snd).sub contDiff_const
    have h3 : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => p.2.2 - t₀ :=
      (contDiff_snd.comp contDiff_snd).sub contDiff_const
    have h4 : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => r⁻¹ • (p.2.1 - z₀) := h2.const_smul r⁻¹
    exact (hF.comp contDiff_snd).sub ((contDiff_fst.mul ((hθs.comp h4).mul
      (hws.comp (contDiff_const.mul h3)))).mul (((hF.comp contDiff_snd).sub (hqs.comp h2)).sub
        (contDiff_const.mul (h3.sub contDiff_const))))
  have hGd : ∀ σ, Differentiable ℝ (G σ) := fun σ =>
    (hGs.comp (contDiff_prodMk_right σ)).differentiable (by simp)
  have hAd : Differentiable ℝ A := by fun_prop
  have hfd : ∀ σ x, fderiv ℝ (G σ) (A x) = 0 → fderiv ℝ (G₁ r σ) x = 0 := fun σ x h => by
    have h1 := (hGd σ (A x)).hasFDerivAt.comp x (hAd x).hasFDerivAt
    have h2 : G σ ∘ A = fun x => r ^ 2 * G₁ r σ x := funext fun x => hGA σ x
    rw [h2, h, ContinuousLinearMap.zero_comp] at h1
    exact (smul_eq_zero.1 (((hG₁d r σ x).hasFDerivAt.const_mul (r ^ 2)).unique h1)).resolve_left hr2
  have hfd' : ∀ x, fderiv ℝ (fun u => G 1 (u, (A x).2)) (A x).1 = 0 →
      (fderiv ℝ (G₁ r 1) x).comp (.inl ℝ ℂ ℝ) = 0 := fun x h => by
    have h0 : HasFDerivAt (fun u => G 1 (u, (A x).2)) (0 : ℂ →L[ℝ] ℝ) (A x).1 :=
      h ▸ ((hGd 1 _).comp (A x).1
        (hasFDerivAt_prodMk_left (A x).1 (A x).2).differentiableAt).hasFDerivAt
    have h4 : HasFDerivAt (fun u : ℂ => z₀ + r • u) (r • ContinuousLinearMap.id ℝ ℂ) x.1 :=
      ((hasFDerivAt_id x.1).const_smul r).const_add z₀
    have h1 := h0.comp x.1 h4
    have h2 : (fun u => G 1 (u, (A x).2)) ∘ (fun u => z₀ + r • u) =
        fun u => r ^ 2 * G₁ r 1 (u, x.2) := funext fun u => hGA 1 (u, x.2)
    rw [← fderiv_level (hG₁d r 1 _)]
    have h3 := ((hG₁d r 1 _).comp x.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x.1 x.2).differentiableAt).hasFDerivAt.const_mul (r ^ 2)
    rw [h2] at h1
    exact (smul_eq_zero.1 ((h3.unique h1).trans (ContinuousLinearMap.zero_comp _))).resolve_left hr2
  have hbox0 : ∀ x ∉ box, θ x.1 * w x.2 = 0 := fun x hx => by
    by_contra h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    refine hx ⟨mem_closedBall_zero_iff.2 (not_lt.1 fun h' => h1 (hR _ h'.le)),
      abs_le.1 (not_lt.1 fun h' => h2 (hw0 _ h'.le))⟩
  have hK0 : ∀ σ, ∀ p ∉ A '' box, G σ p = F p := fun σ p hp => by
    have := hbox0 _ fun h => hp ⟨_, h, hA p⟩
    simp only [G, this, mul_zero, zero_mul, sub_zero]
  have hKc : IsCompact (A '' box) := hboxc.image hAd.continuous
  have hnormal : ∀ p : ℂ × ℝ, ‖r⁻¹ • (p.1 - z₀)‖ < 1 → |(r ^ 2)⁻¹ * (p.2 - t₀)| < 1 →
      G 1 p = q (p.1 - z₀) + c * (p.2 - (t₀ + r ^ 3)) := fun p h1 h2 => by
    simp only [G, hθ1 _ h1.le, hw1 _ h2.le]
    ring
  have hR0 : 0 ≤ R := not_lt.1 fun h => by
    have := hR 0 (by rw [norm_zero]; exact h.le)
    rw [hθ1 0 (by simp)] at this
    exact one_ne_zero this
  refine ⟨G, A '' box, q, c, t₀ + r ^ 3, hGs, funext fun p => by simp [G], hKc,
    image_subset_iff.2 j3, hK0, fun σ hσ p hp => ?_, by linarith [pow_pos hr 3],
    ⟨0, ⟨mem_closedBall_self hR0, by norm_num⟩, by simp [A]⟩, ⟨(0, r), ⟨mem_closedBall_self hR0,
      by linarith, by linarith⟩, Prod.ext (by simp [A]) (by simp only [A]; ring)⟩, hq, hc0, ?_, ?_⟩
  · by_cases hpK : p ∈ A '' box
    · obtain ⟨x, hx, rfl⟩ := hpK
      exact fun h => j1 (σ, x) ⟨hσ, hx⟩ (hfd σ x h)
    · have : G σ =ᶠ[𝓝 p] F := by
        filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hpK] with p' hp'
        exact hK0 σ p' hp'
      rw [this.fderiv_eq]
      exact hreg p (this.eq_of_nhds.symm.trans hp)
  · have h1 : Continuous fun p : ℂ × ℝ => ‖r⁻¹ • (p.1 - z₀)‖ := by fun_prop
    have h2 : Continuous fun p : ℂ × ℝ => |(r ^ 2)⁻¹ * (p.2 - t₀)| := by fun_prop
    filter_upwards [(isOpen_lt h1 continuous_const).mem_nhds (by
        change ‖r⁻¹ • (z₀ - z₀)‖ < 1
        simp), (isOpen_lt h2 continuous_const).mem_nhds (by
        change |(r ^ 2)⁻¹ * (t₀ + r ^ 3 - t₀)| < 1
        have : (r ^ 2)⁻¹ * (t₀ + r ^ 3 - t₀) = r := by field_simp; ring
        rwa [this, abs_of_pos hr])] with p hp hp'
    exact hnormal p hp hp'
  · intro z t hzt hz hz'
    obtain ⟨x, hx, hxz⟩ := hzt
    have e0 : r⁻¹ • (z - z₀) = x.1 := by
      rw [← congrArg Prod.fst (hA' x), hxz]
    have e1 : (r ^ 2)⁻¹ * (t - t₀) = x.2 := by
      rw [← congrArg Prod.snd (hA' x), hxz]
    by_cases hx' : x ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1
    · have h1 : ‖r⁻¹ • (z - z₀)‖ < 1 := by
        rw [e0]
        exact mem_ball_zero_iff.1 hx'.1
      have h2 : |(r ^ 2)⁻¹ * (t - t₀)| < 1 := by
        rw [e1]
        exact abs_lt.2 hx'.2
      have h3 : (fun w => G 1 (w, t)) =ᶠ[𝓝 z] fun w => q (w - z₀) + c * (t - (t₀ + r ^ 3)) := by
        have h1' : Continuous fun w : ℂ => ‖r⁻¹ • (w - z₀)‖ := by fun_prop
        filter_upwards [(isOpen_lt h1' continuous_const).mem_nhds h1] with w hw
        exact hnormal (w, t) hw h2
      rw [h3.fderiv_eq, fderiv_add_const, fderiv_comp_sub] at hz'
      have hzz : z = z₀ := by
        by_contra hne
        exact hqq.fderiv_ne_zero _ (sub_ne_zero.2 hne) hz'
      subst hzz
      refine ⟨rfl, ?_⟩
      rw [hnormal _ h1 h2, sub_self, hqq.zero, zero_add, mul_eq_zero, or_iff_right hc0] at hz
      exact sub_eq_zero.1 hz
    · refine (j2 x ⟨hx, hx'⟩ (mem_singleton_iff.2 (Prod.ext ?_ (hfd' x ?_)))).elim
      · have := hGA 1 x
        rw [hxz, hz] at this
        exact (mul_eq_zero.1 this.symm).resolve_left hr2
      · rwa [hxz]

end BarNatan.DiskCob3
