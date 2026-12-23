/-
The action of a holomorphic curve near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopNorm
import Canon.Lemmas.EmbeddedContact.SheetedEnd.SheetedStokes
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The action near a closed orbit

For a function with several values near a closed orbit the sum of the actions of its values is a
one-form.  Its exterior derivative is computed from the slopes, and Stokes' theorem holds.

## Main definitions

* `EmbeddedContact.Ends.actionForm S φ c x z L`: the one-form for one value.

## Main results

* `EmbeddedContact.Ends.extDeriv_actionForm`: its exterior derivative.
* `EmbeddedContact.Ends.IsSheeted.integrableOn_sum`: quadratic expressions are integrable.
* `EmbeddedContact.Ends.IsSheeted.integral_le_action`: Stokes' theorem.
-/

open Complex Filter Topology Function Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

/-- The one-form of the action for one value `z` with the derivative `L` at the point `x`, with
factors for its two terms. -/
def actionForm (S : ℝ → ℂ →L[ℝ] ℂ) (φ : ℝ → ℝ) (c : ℝ) (x : ℝ × ℝ) (z : ℂ) (L : ℝ × ℝ →L[ℝ] ℂ) :
    ℝ × ℝ →L[ℝ] ℝ :=
  φ x.1 • (innerSL ℝ (I * z)).comp L - (c * ⟪S x.2 z, z⟫) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem actionForm_apply (S : ℝ → ℂ →L[ℝ] ℂ) (φ : ℝ → ℝ) (c : ℝ) (x : ℝ × ℝ) (z : ℂ)
    (L : ℝ × ℝ →L[ℝ] ℂ) (v : ℝ × ℝ) :
    actionForm S φ c x z L v = φ x.1 * ⟪I * z, L v⟫ - c * ⟪S x.2 z, z⟫ * v.2 := rfl

variable {S : ℝ → ℂ →L[ℝ] ℂ} {φ : ℝ → ℝ} {c : ℝ} {f : ℝ × ℝ → ℂ} {x : ℝ × ℝ}

theorem contDiffAt_actionForm (hS : IsSymmetricLoop S) (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun x => actionForm S φ c x (f x) (fderiv ℝ f x)) x := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right le_rfl
  have h2 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => S x.2 (f x)) x :=
    (hS.contDiff.comp contDiff_snd).contDiffAt.clm_apply hf
  exact ((hφ.comp contDiff_fst).contDiffAt.smul
    (((innerSL ℝ).contDiff.contDiffAt.comp x (contDiffAt_const.mul hf)).clm_comp h1)).sub
      ((contDiffAt_const.mul (h2.inner ℝ hf)).smul contDiffAt_const)

/-- **The exterior derivative** of the action. -/
theorem extDeriv_actionForm (hS : IsSymmetricLoop S) (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiffAt ℝ ∞ f x) :
    fderiv ℝ (fun x => actionForm S φ c x (f x) (fderiv ℝ f x)) x (1, 0) (0, 1) -
      fderiv ℝ (fun x => actionForm S φ c x (f x) (fderiv ℝ f x)) x (0, 1) (1, 0) =
    2 * φ x.1 * ⟪fderiv ℝ f x (1, 0), -I * fderiv ℝ f x (0, 1)⟫ +
      deriv φ x.1 * ⟪I * f x, fderiv ℝ f x (0, 1)⟫ -
        2 * c * ⟪S x.2 (f x), fderiv ℝ f x (1, 0)⟫ := by
  have hγ (w : ℝ × ℝ) : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × ℝ → F}
      (hG : ContDiffAt ℝ ∞ G x) (w : ℝ × ℝ) :
      HasDerivAt (fun t : ℝ => G (x + t • w)) (fderiv ℝ G x w) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := G) (0 : ℝ) ?_ (hγ w)
    simpa using (hG.differentiableAt (by simp)).hasFDerivAt
  have hf' : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right le_rfl
  have hi (z w : ℂ) : ⟪I * z, w⟫ = ⟪z, -I * w⟫ := by
    simp only [Complex.inner, map_mul, conj_I]
    ring_nf
  have hβ (v w : ℝ × ℝ) := (hc (contDiffAt_actionForm (φ := φ) (c := c) hS hφ hf) w).clm_apply
    (hasDerivAt_const 0 v)
  have hd (v w : ℝ × ℝ) : HasDerivAt (fun t : ℝ => ⟪I * f (x + t • w), fderiv ℝ f (x + t • w) v⟫)
      (⟪I * f x, fderiv ℝ (fderiv ℝ f) x w v⟫ + ⟪I * fderiv ℝ f x w, fderiv ℝ f x v⟫) 0 := by
    simpa using ((hc hf w).const_mul I).inner ℝ ((hc hf' w).clm_apply (hasDerivAt_const 0 v))
  have h1 := (hβ (0, 1) (1, 0)).unique (f₁' := deriv φ x.1 * ⟪I * f x, fderiv ℝ f x (0, 1)⟫ +
    φ x.1 * (⟪I * f x, fderiv ℝ (fderiv ℝ f) x (1, 0) (0, 1)⟫ +
      ⟪I * fderiv ℝ f x (1, 0), fderiv ℝ f x (0, 1)⟫) -
        c * (2 * ⟪S x.2 (f x), fderiv ℝ f x (1, 0)⟫)) <| by
    have h3 : HasDerivAt (fun t : ℝ => φ (x + t • (1, 0)).1) (deriv φ x.1) 0 := by
      have := HasDerivAt.comp_const_add (f := φ) x.1 0
        (hφ.differentiable (by simp) (x.1 + 0)).hasDerivAt
      simpa using this
    have h4 : HasDerivAt (fun t : ℝ => ⟪S x.2 (f (x + t • (1, 0))), f (x + t • (1, 0))⟫)
        (2 * ⟪S x.2 (f x), fderiv ℝ f x (1, 0)⟫) 0 := by
      refine (((S x.2).hasFDerivAt.comp_hasDerivAt 0 (hc hf (1, 0))).inner ℝ
        (hc hf (1, 0))).congr_deriv ?_
      simp only [zero_smul, add_zero, comp_apply, hS.inner_apply (v := fderiv ℝ f x (1, 0)),
        real_inner_comm (S x.2 (f x)), two_mul]
    refine (((h3.mul (hd (0, 1) (1, 0))).sub (h4.const_mul c)).congr_deriv
      (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [actionForm_apply]
  have h2 := (hβ (1, 0) (0, 1)).unique (f₁' := φ x.1 * (
      ⟪I * f x, fderiv ℝ (fderiv ℝ f) x (0, 1) (1, 0)⟫ +
        ⟪I * fderiv ℝ f x (0, 1), fderiv ℝ f x (1, 0)⟫)) <| by
    refine ((hd (1, 0) (0, 1)).const_mul (φ x.1)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    simp [actionForm_apply]
  simp only [map_zero, add_zero] at h1 h2
  rw [h1, h2]
  have h5 : fderiv ℝ (fderiv ℝ f) x (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ f) x (0, 1) (1, 0) :=
    hf.isSymmSndFDerivAt (by simp [ENat.LEInfty.out]) _ _
  have h6 : ⟪I * fderiv ℝ f x (0, 1), fderiv ℝ f x (1, 0)⟫ =
      -⟪fderiv ℝ f x (1, 0), -I * fderiv ℝ f x (0, 1)⟫ := by
    rw [real_inner_comm, neg_mul, inner_neg_right, neg_neg]
  rw [h5, h6, hi (fderiv ℝ f x (1, 0))]
  ring

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- The action of a function with several values where they are different. -/
theorem IsSheeted.extDeriv_sum_actionForm (h : IsSheeted K s₀ y y') (hS : IsSymmetricLoop S)
    (hφ : ContDiff ℝ ∞ φ) (hx : s₀ < x.1) (hi : Injective (y x)) :
    ContDiffAt ℝ ∞ (fun x => ∑ i, actionForm S φ c x (y x i) (y' x i)) x ∧
    fderiv ℝ (fun x => ∑ i, actionForm S φ c x (y x i) (y' x i)) x (1, 0) (0, 1) -
      fderiv ℝ (fun x => ∑ i, actionForm S φ c x (y x i) (y' x i)) x (0, 1) (1, 0) =
    ∑ i, (2 * φ x.1 * ⟪y' x i (1, 0), -I * y' x i (0, 1)⟫ +
      deriv φ x.1 * ⟪I * y x i, y' x i (0, 1)⟫ - 2 * c * ⟪S x.2 (y x i), y' x i (1, 0)⟫) := by
  obtain ⟨f, hf, -, -, hΦ⟩ := h.exists_localSheets hx hi
  have h1 := hΦ (fun v w x => ∑ i, actionForm S φ c x (v i) (w i)) fun σ v w => funext fun x =>
    Equiv.sum_comp σ fun i => actionForm S φ c x (v i) (w i)
  have h2 (i : Fin n) := contDiffAt_actionForm (φ := φ) (c := c) hS hφ (hf i)
  have h3 := (hΦ (fun v w x => ∑ i, (2 * φ x.1 * ⟪w i (1, 0), -I * w i (0, 1)⟫ +
    deriv φ x.1 * ⟪I * v i, w i (0, 1)⟫ - 2 * c * ⟪S x.2 (v i), w i (1, 0)⟫)) fun σ v w =>
      funext fun x => Equiv.sum_comp σ fun i => (2 * φ x.1 * ⟪w i (1, 0), -I * w i (0, 1)⟫ +
        deriv φ x.1 * ⟪I * v i, w i (0, 1)⟫ - 2 * c * ⟪S x.2 (v i), w i (1, 0)⟫)).eq_of_nhds
  refine ⟨(ContDiffAt.sum fun i _ => h2 i).congr_of_eventuallyEq h1, ?_⟩
  rw [h3, h1.fderiv_eq, fderiv_fun_sum fun i _ => (h2 i).differentiableAt (by simp)]
  simp only [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => extDeriv_actionForm hS hφ (hf i)

/-- The values are bounded near each point. -/
theorem IsSheeted.eventually_norm_le (h : IsSheeted K s₀ y y') (hx : s₀ < x.1) :
    ∀ᶠ x' in 𝓝 x, ∀ i, ‖y x' i‖ ≤ 1 + ∑ j, ‖y x j‖ := by
  filter_upwards [h.eventually_exists x 1 hx one_pos] with x' hx' i
  obtain ⟨j, hj⟩ := hx' i
  have h1 := Finset.single_le_sum (f := fun j => ‖y x j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)
  linarith [norm_sub_norm_le (y x' i) (y x j)]

/-- Sums of quadratic expressions of the values and their derivatives are integrable. -/
theorem IsSheeted.integrableOn_sum (h : IsSheeted K s₀ y y')
    {F : ℝ × ℝ → ℂ → (ℝ × ℝ →L[ℝ] ℂ) → ℝ}
    (hF : Continuous fun p : (ℝ × ℝ) × ℂ × (ℝ × ℝ →L[ℝ] ℂ) => F p.1 p.2.1 p.2.2) {C : ℝ}
    (hC : ∀ x z L, |F x z L| ≤ C * (‖z‖ ^ 2 + ‖L‖ ^ 2)) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hs : ∀ x ∈ Q, s₀ < x.1) : IntegrableOn (fun x => ∑ i, F x (y x i) (y' x i)) Q := by
  refine h.integrableOn hQ hs (fun x hx hi => ?_) fun x hx => ?_
  · obtain ⟨f, hf, -, -, hΦ⟩ := h.exists_localSheets hx hi
    refine ContinuousAt.congr ?_ (hΦ (fun v w x => ∑ i, F x (v i) (w i)) fun σ v w =>
      funext fun x => Equiv.sum_comp σ fun i => F x (v i) (w i)).symm
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 : ContinuousAt (fderiv ℝ (f i)) x :=
      ((hf i).fderiv_right (m := 0) (by simp)).continuousAt
    exact hF.continuousAt.comp (f := fun x => (x, f i x, fderiv ℝ (f i) x))
      (continuousAt_id.prodMk ((hf i).continuousAt.prodMk h1))
  · set B := 1 + ∑ j, ‖y x j‖ with hB
    have hB0 : 0 ≤ B := by positivity
    refine ⟨|C| * (n * B ^ 2 + 1), ?_⟩
    filter_upwards [nhdsWithin_le_nhds (h.eventually_norm_le (hs x hx))] with x' hx'
    calc ‖∑ i, F x' (y x' i) (y' x' i)‖ ≤ ∑ i, |C| * (B ^ 2 + ‖y' x' i‖ ^ 2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hC _ _ _).trans ?_)
          gcongr
          exacts [le_abs_self C, hx' i]
      _ = |C| * (n * B ^ 2 + ∑ i, ‖y' x' i‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp
      _ ≤ |C| * ((n * B ^ 2 + 1) * (1 + ∑ i, ‖y' x' i‖ ^ 2)) := by
          have h1 : 0 ≤ n * B ^ 2 := by positivity
          have h2 : 0 ≤ ∑ i, ‖y' x' i‖ ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg h1 h2]) (abs_nonneg C)
      _ = _ := by ring

theorem norm_actionForm_le {M : ℝ} (hM : ∀ t, ‖S t‖ ≤ M) (x : ℝ × ℝ) (z : ℂ) (L : ℝ × ℝ →L[ℝ] ℂ) :
    ‖actionForm S φ c x z L‖ ≤ |φ x.1| * (‖z‖ * ‖L‖) + |c| * (M * ‖z‖ ^ 2) := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    gcongr
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm, norm_mul, norm_I, one_mul]
  · rw [norm_smul, norm_mul, Real.norm_eq_abs c, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    calc _ ≤ ‖S x.2 z‖ * ‖z‖ * 1 :=
          mul_le_mul (norm_inner_le_norm _ _) (ContinuousLinearMap.norm_snd_le ..)
            (norm_nonneg _) (by positivity)
      _ ≤ M * ‖z‖ * ‖z‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.le_of_opNorm_le _ (hM _) z
      _ = _ := by ring

/-- **Stokes' theorem** for the action. -/
theorem IsSheeted.integral_le_action (h : IsSheeted K s₀ y y') (hS : IsSymmetricLoop S)
    (hφ : ContDiff ℝ ∞ φ) {s₁ s₂ : ℝ} (h0 : s₀ < s₁) (hs : s₁ ≤ s₂) {g : ℝ × ℝ → ℝ}
    (hgp : ∀ s t, g (s, t + 1) = g (s, t)) (hg : IntegrableOn g (Icc s₁ s₂ ×ˢ Icc 0 1))
    (hd : ∀ x : ℝ × ℝ, x.1 ∈ Icc s₁ s₂ → Injective (y x) → g x ≤
      ∑ i, (2 * φ x.1 * ⟪y' x i (1, 0), -I * y' x i (0, 1)⟫ +
        deriv φ x.1 * ⟪I * y x i, y' x i (0, 1)⟫ - 2 * c * ⟪S x.2 (y x i), y' x i (1, 0)⟫)) :
    ∫ x in Icc s₁ s₂ ×ˢ Icc 0 1, g x ≤
      (∫ t in (0 : ℝ)..1, ∑ i, (φ s₂ * ⟪I * y (s₂, t) i, y' (s₂, t) i (0, 1)⟫ -
        c * ⟪S t (y (s₂, t) i), y (s₂, t) i⟫)) -
      ∫ t in (0 : ℝ)..1, ∑ i, (φ s₁ * ⟪I * y (s₁, t) i, y' (s₁, t) i (0, 1)⟫ -
        c * ⟪S t (y (s₁, t) i), y (s₁, t) i⟫) := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_periodic hS.contDiff.continuous hS.periodic
  have h1 (x : ℝ × ℝ) (hx : s₀ < x.1) (hi : Injective (y x)) :=
    h.extDeriv_sum_actionForm (c := c) hS hφ hx hi
  refine (h.integral_le_sub (β := fun x => ∑ i, actionForm S φ c x (y x i) (y' x i)) h0 hs
    (fun s t => ⟨?_, hgp s t⟩) (fun x hx hi => (h1 x hx hi).1.of_le (by simp)) (fun x hx => ?_)
    hg fun x hx hi => (hd x hx hi).trans_eq (h1 x (h0.trans_le hx.1) hi).2.symm).trans_eq ?_
  · simp only [actionForm, h.map_add_one s t, hS.periodic t]
  · set B := 1 + ∑ j, ‖y x j‖ with hB
    have hB0 : 0 ≤ B := by positivity
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hφx : ∀ᶠ x' : ℝ × ℝ in 𝓝 x, |φ x'.1| < |φ x.1| + 1 :=
      (hφ.continuous.comp continuous_fst).abs.continuousAt.eventually_lt_const (lt_add_one _)
    refine ⟨(|φ x.1| + 1) * B + n * (|c| * (M * B ^ 2)), ?_⟩
    filter_upwards [nhdsWithin_le_nhds (h.eventually_norm_le hx), nhdsWithin_le_nhds hφx] with
      x' hx' hφx
    calc ‖∑ i, actionForm S φ c x' (y x' i) (y' x' i)‖
        ≤ ∑ i, ((|φ x.1| + 1) * (B * ‖y' x' i‖) + |c| * (M * B ^ 2)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            (norm_actionForm_le hM _ _ _).trans ?_)
          gcongr
          exacts [hx' i, hx' i]
      _ = (|φ x.1| + 1) * B * ∑ i, ‖y' x' i‖ + n * (|c| * (M * B ^ 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          simp [mul_assoc]
      _ ≤ _ := by
          have h1 : 0 ≤ n * (|c| * (M * B ^ 2)) := by positivity
          have h2 : 0 ≤ ∑ i, ‖y' x' i‖ := by positivity
          have h3 : 0 ≤ (|φ x.1| + 1) * B := by positivity
          linarith [mul_nonneg h1 h2]
  · simp only [FunLike.coe_sum, Finset.sum_apply, actionForm_apply, mul_one]

end EmbeddedContact.Ends
