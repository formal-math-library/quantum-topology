/-
The estimate of the operator of a cylinder, with one constant for all loops of a path.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.CylinderBound
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# One estimate for all loops of a path

On functions with compact support on the cylinder the operator `∂ₛ + i ∂ₜ + S`, with a nondegenerate
loop `S` of symmetric maps, is bounded below in square means, together with the first derivatives.
The constant hardly changes with the loop, so one constant serves for all loops of a path.

## Main definitions

* `EmbeddedContact.HasCylinderBound S c`: the estimate.

## Main results

* `EmbeddedContact.exists_forall_hasCylinderBound`: the constant for a path of loops.
-/

open Complex EmbeddedContact.Ends FarFloer.Taubes MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

/-- On the cylinder the functions `f` and their first derivatives are bounded in mean square by
`∂f/∂s + i ∂f/∂t + S f`, with the constant `1 / c`. -/
def HasCylinderBound (S : ℝ → ℂ →L[ℝ] ℂ) (c : ℝ) : Prop :=
  ∀ f : ℝ × ℝ → ℂ, ContDiff ℝ ∞ f → (∀ s t, f (s, t + 1) = f (s, t)) →
    (∃ R, ∀ s t, R ≤ |s| → f (s, t) = 0) →
      c ^ 2 * ∫ s : ℝ, ∫ t in (0 : ℝ)..1, ‖f (s, t)‖ ^ 2 + ‖fderiv ℝ f (s, t)‖ ^ 2 ≤
        ∫ s : ℝ, ∫ t in (0 : ℝ)..1,
          ‖fderiv ℝ f (s, t) (1, 0) + I * fderiv ℝ f (s, t) (0, 1) + S t (f (s, t))‖ ^ 2

/-- A continuous function on the plane that vanishes for large `|s|` is integrable over the
circles. -/
theorem integrable_circle_integral {G : ℝ × ℝ → ℝ} (hG : Continuous G) {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → G (s, t) = 0) : Integrable fun s : ℝ => ∫ t in (0 : ℝ)..1, G (s, t) := by
  refine Continuous.integrable_of_hasCompactSupport
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1)
    (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun s hs => ?_)
  have h : R ≤ |s| := by
    by_contra h
    exact hs (abs_le.1 (not_le.1 h).le)
  simp [hR s _ h]

/-- The integral over the cylinder is monotone. -/
theorem cylinder_integral_le_add {G H₁ H₂ : ℝ × ℝ → ℝ} (hG : Continuous G)
    (hH₁ : Continuous H₁) (hH₂ : Continuous H₂) {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → G (s, t) = 0 ∧ H₁ (s, t) = 0 ∧ H₂ (s, t) = 0) {k₁ k₂ : ℝ}
    (h : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, G (s, t) ≤ k₁ * H₁ (s, t) + k₂ * H₂ (s, t)) :
    ∫ s : ℝ, ∫ t in (0 : ℝ)..1, G (s, t) ≤ k₁ * (∫ s : ℝ, ∫ t in (0 : ℝ)..1, H₁ (s, t)) +
      k₂ * ∫ s : ℝ, ∫ t in (0 : ℝ)..1, H₂ (s, t) := by
  have i1 := (integrable_circle_integral hH₁ fun s t hs => (hR s t hs).2.1).const_mul k₁
  have i2 := (integrable_circle_integral hH₂ fun s t hs => (hR s t hs).2.2).const_mul k₂
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  refine integral_mono (integrable_circle_integral hG fun s t hs => (hR s t hs).1) (i1.add i2)
    fun s => ?_
  have hc {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
      IntervalIntegrable (fun t => H (s, t)) MeasureTheory.volume 0 1 :=
    (hH.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).intervalIntegrable _ _
  simp only
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hc hH₁).const_mul k₁) ((hc hH₂).const_mul k₂)]
  exact intervalIntegral.integral_mono_on zero_le_one (hc hG)
    (((hc hH₁).const_mul k₁).add ((hc hH₂).const_mul k₂)) (h s)

theorem HasCylinderBound.mono {S : ℝ → ℂ →L[ℝ] ℂ} {c c' : ℝ} (h : HasCylinderBound S c)
    (hc' : 0 ≤ c') (hc : c' ≤ c) : HasCylinderBound S c' := fun f hf hp hR => by
  refine le_trans ?_ (h f hf hp hR)
  gcongr
  exact integral_nonneg fun s =>
    intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity

/-- The estimate persists under small changes of the loop. -/
theorem HasCylinderBound.of_norm_sub_le {S S' : ℝ → ℂ →L[ℝ] ℂ} {c : ℝ} (h : HasCylinderBound S c)
    (hS : Continuous S) (hS' : Continuous S') (hSS' : ∀ t ∈ Icc (0 : ℝ) 1, ‖S t - S' t‖ ≤ c / 2) :
    HasCylinderBound S' (c / 2) := by
  intro f hf hp ⟨R, hR⟩
  have h1 := h f hf hp ⟨R, hR⟩
  have hd (s t : ℝ) (hs : R + 1 ≤ |s|) : fderiv ℝ f (s, t) = 0 := by
    have h2 : f =ᶠ[nhds (s, t)] 0 := by
      have h3 : ∀ᶠ x : ℝ × ℝ in nhds (s, t), R < |x.1| :=
        (by fun_prop : Continuous fun x : ℝ × ℝ => |x.1|).continuousAt.eventually_const_lt
          ((lt_add_of_pos_right _ zero_lt_one).trans_le hs)
      filter_upwards [h3] with x hx using hR x.1 x.2 hx.le
    rw [h2.fderiv_eq]
    simp
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hE (S : ℝ → ℂ →L[ℝ] ℂ) (hS : Continuous S) : Continuous fun x : ℝ × ℝ =>
      ‖fderiv ℝ f x (1, 0) + I * fderiv ℝ f x (0, 1) + S x.2 (f x)‖ ^ 2 :=
    (((hdf.clm_apply continuous_const).add (continuous_const.mul
      (hdf.clm_apply continuous_const))).add ((hS.comp continuous_snd).clm_apply
        hf.continuous)).norm.pow 2
  have hV : Continuous fun x : ℝ × ℝ => ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2 :=
    (hf.continuous.norm.pow 2).add (hdf.norm.pow 2)
  have h2 := cylinder_integral_le_add (hE S hS) (hE S' hS') hV (R := R + 1) (k₁ := 2)
    (k₂ := c ^ 2 / 2) (fun s t hs => ?_) fun s t ht => ?_
  · linarith
  · have h3 := hR s t ((le_add_of_nonneg_right zero_le_one).trans hs)
    simp [hd s t hs, h3]
  · set x := fderiv ℝ f (s, t) (1, 0) + I * fderiv ℝ f (s, t) (0, 1) + S' t (f (s, t)) with hx
    have h3 : ‖fderiv ℝ f (s, t) (1, 0) + I * fderiv ℝ f (s, t) (0, 1) + S t (f (s, t))‖ ≤
        ‖x‖ + c / 2 * ‖f (s, t)‖ := by
      rw [show fderiv ℝ f (s, t) (1, 0) + I * fderiv ℝ f (s, t) (0, 1) + S t (f (s, t)) =
        x + (S t - S' t) (f (s, t)) by rw [hx, sub_apply]; ring]
      exact (norm_add_le _ _).trans (by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hSS' t ht))
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
    nlinarith [sq_nonneg (‖x‖ - c / 2 * ‖f (s, t)‖), mul_nonneg (sq_nonneg c)
      (sq_nonneg ‖fderiv ℝ f (s, t)‖)]

/-- **One estimate for all loops of a path.** -/
theorem exists_forall_hasCylinderBound {B : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hB : Continuous fun x : ℝ × ℝ => B x.1 x.2)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsSymmetricLoop (B s) ∧ IsNondegeneratePotential (B s)) :
    ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) 1, HasCylinderBound (B s) c := by
  have hBs (s : ℝ) : Continuous (B s) := hB.comp (by fun_prop : Continuous fun t : ℝ => (s, t))
  refine isCompact_Icc.induction_on (p := fun S => ∃ c > 0, ∀ s ∈ S, HasCylinderBound (B s) c)
    ⟨1, one_pos, by simp⟩ (fun S S' hS ⟨c, hc, hcS⟩ => ⟨c, hc, fun s hs => hcS s (hS hs)⟩)
    (fun S S' ⟨c, hc, hcS⟩ ⟨c', hc', hcS'⟩ => ⟨min c c', lt_min hc hc', ?_⟩) fun s hs => ?_
  · rintro s (hs | hs)
    · exact (hcS s hs).mono (lt_min hc hc').le (min_le_left _ _)
    · exact (hcS' s hs).mono (lt_min hc hc').le (min_le_right _ _)
  · obtain ⟨C, hC⟩ := exists_integral_sq_le (h s hs).1 (h s hs).2
    have hC0 : 0 < max C 1 := lt_max_of_lt_right one_pos
    have hc : 0 < (√(max C 1))⁻¹ := by positivity
    have hc1 : HasCylinderBound (B s) (√(max C 1))⁻¹ := fun f hf hp hR => by
      rw [inv_pow, Real.sq_sqrt hC0.le, inv_mul_le_iff₀ hC0]
      refine (hC f hf hp hR).trans ?_
      gcongr
      · exact integral_nonneg fun s =>
          intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity
      · exact le_max_left _ _
    set c := (√(max C 1))⁻¹
    have h1 : ∀ᶠ s' in nhds s, ∀ t ∈ Icc (0 : ℝ) 1, ‖B s t - B s' t‖ ≤ c / 2 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have h2 : Continuous fun x : ℝ × ℝ => ‖B s x.2 - B x.1 x.2‖ := by
        have h3 : Continuous fun x : ℝ × ℝ => B s x.2 := (hBs s).comp continuous_snd
        fun_prop
      refine (h2.tendsto (s, t)).eventually_le_const ?_
      simp [hc]
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h1, c / 2, half_pos hc, fun s' hs' =>
      hc1.of_norm_sub_le (hBs s) (hBs s') hs'⟩

end EmbeddedContact
