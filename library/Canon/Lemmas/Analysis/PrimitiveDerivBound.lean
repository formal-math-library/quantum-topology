/-
A primitive of a closed two-form of exponential growth with the same bounds on all derivatives.
-/
import Canon.Lemmas.Analysis.DerivBound
import Canon.Lemmas.Analysis.ParametricInterval
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A radial primitive with bounds

Let `B` be a closed two-form on a vector space whose pull-back by a linear map `π` vanishes at
every point.  The maps `K_t = π + t (id - π)` join `π` to the identity and give the primitive
`α x w = ∫₀¹ B (K_t x) (x - π x) (K_t w)`.  If `ℓ ∘ π = 0` and all derivatives of `B` are bounded
by `exp (a ℓ)` on a set `S` that contains the segments to `π`, with `x - π x` of at most linear
growth in `ℓ`, then so are those of `α`, as `∫₀¹ exp (a t ℓ) (1 + ℓ) ≤ (1 + 1 / a) exp (a ℓ)`.

## Main results

* `exists_primitive_derivBoundOn`: the primitive.
-/

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff

universe u

set_option maxSynthPendingDepth 3

namespace PrimitiveDerivBound

section Integral

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A derivative of an integral is bounded by the integral of a bound on that derivative. -/
theorem norm_iteratedFDeriv_integral_le (k : ℕ) {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : X × ℝ → V} (hf : ContDiff ℝ ∞ f) {x : X} {M : ℝ → ℝ}
    (hMc : Continuous M)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (fun y => f (y, t)) x‖ ≤ M t) :
    ‖iteratedFDeriv ℝ k (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) x‖ ≤
      ∫ t in (0 : ℝ)..1, M t := by
  induction k generalizing V with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ fun t ht => ?_) (hMc.intervalIntegrable 0 1)
    have h := hM t (Ioc_subset_Icc_self ht)
    rwa [norm_iteratedFDeriv_zero] at h
  | succ k ih =>
    have hd : ∀ t y, HasFDerivAt (fun z => f (z, t))
        ((fderiv ℝ f (y, t)).comp (inl ℝ X ℝ)) y := fun t y =>
      (hf.differentiable (by simp) (y, t)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t)
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) =
        fun y => ∫ t in (0 : ℝ)..1, (fderiv ℝ f (y, t)).comp (inl ℝ X ℝ) from funext fun y =>
          (ParametricInterval.hasFDerivAt_integral isOpen_univ (hf.of_le (by simp)).contDiffOn
            (mem_univ y)).fderiv]
    refine ih (f := fun p => (fderiv ℝ f p).comp (inl ℝ X ℝ))
      ((hf.fderiv_right (by simp)).clm_comp contDiff_const) fun t ht => ?_
    rw [show (fun y => (fderiv ℝ f (y, t)).comp (inl ℝ X ℝ)) = fderiv ℝ fun z => f (z, t) from
      funext fun y => (hd t y).fderiv.symm, norm_iteratedFDeriv_fderiv]
    exact hM t ht

/-- The integral of `exp (a t l) (1 + l)` over the unit interval is at most
`(1 + 1 / a) exp (a l)`. -/
theorem integral_exp_mul_le {a l : ℝ} (ha : 0 < a) (hl : 0 ≤ l) :
    ∫ t in (0 : ℝ)..1, Real.exp (a * (t * l)) * (1 + l) ≤
      (1 + 1 / a) * Real.exp (a * l) := by
  have hc : Continuous fun t : ℝ => Real.exp (a * (t * l)) := by fun_prop
  have h₁ : ∫ t in (0 : ℝ)..1, Real.exp (a * (t * l)) ≤ Real.exp (a * l) := by
    refine (intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable (μ := volume) _ _) fun t ht =>
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hl ht.2) ha.le)).trans
          ?_
    simp
  have h₂ : a * l * ∫ t in (0 : ℝ)..1, Real.exp (a * (t * l)) ≤ Real.exp (a * l) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => Real.exp (a * (t * l))) (a * l * Real.exp (a * (t * l))) t :=
      fun t _ => by
        refine (((hasDerivAt_id t).mul_const l).const_mul a).exp.congr_deriv ?_
        show Real.exp (a * (t * l)) * (a * (1 * l)) = a * l * Real.exp (a * (t * l))
        ring
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hc.const_mul _).intervalIntegrable _ _)]
    simp
  rw [intervalIntegral.integral_mul_const]
  have h₃ : l * ∫ t in (0 : ℝ)..1, Real.exp (a * (t * l)) ≤ 1 / a * Real.exp (a * l) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ ha]
    linarith
  linarith

end Integral

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The map `π + t (id - π)`. -/
noncomputable def segmentMap (π : X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X :=
  π + t • (ContinuousLinearMap.id ℝ X - π)

theorem segmentMap_apply (π : X →L[ℝ] X) (t : ℝ) (x : X) :
    segmentMap π t x = π x + t • (x - π x) := rfl

/-- The one-form under the integral. -/
noncomputable def integrand (B : X → X →L[ℝ] X →L[ℝ] ℝ) (π : X →L[ℝ] X) (p : X × ℝ) :
    X →L[ℝ] ℝ :=
  (B (segmentMap π p.2 p.1) ((ContinuousLinearMap.id ℝ X - π) p.1)).comp (segmentMap π p.2)

theorem norm_segmentMap_le (π : X →L[ℝ] X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖segmentMap π t‖ ≤ ‖π‖ + ‖ContinuousLinearMap.id ℝ X - π‖ := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- The derivatives of the integrand in the point, at a fixed time. -/
theorem norm_iteratedFDeriv_integrand_le {B : X → X →L[ℝ] X →L[ℝ] ℝ} (hB : ContDiff ℝ ∞ B)
    (π : X →L[ℝ] X) (ℓ : X →L[ℝ] ℝ) (hℓπ : ∀ x, ℓ (π x) = 0) {S : Set X}
    (hS : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, π x + t • (x - π x) ∈ S) (hS0 : ∀ x ∈ S, 0 ≤ ℓ x)
    (hSn : ∃ C, ∀ x ∈ S, ‖x - π x‖ ≤ C * (1 + ℓ x)) {a : ℝ} (k : ℕ)
    (hBb : DerivBoundOn k (fun x => Real.exp (a * ℓ x)) B S) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ k (fun y => integrand B π (y, t)) x‖ ≤
        C * (Real.exp (a * (t * ℓ x)) * (1 + ℓ x)) := by
  obtain ⟨CB, hCB0, hCB⟩ := hBb.exists_le fun x _ => (Real.exp_pos _).le
  obtain ⟨C₀, hC₀⟩ := hSn
  set N : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - π with hN
  set M : ℝ := ‖π‖ + ‖N‖ + 1 with hM
  set D : ℝ := |C₀| + ‖N‖ with hD
  refine ⟨M * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (CB * M ^ k) * D, by positivity,
    fun x hx t ht => ?_⟩
  have hK : ‖segmentMap π t‖ ≤ M := (norm_segmentMap_le π ht).trans (by rw [← hN]; linarith)
  have hM1 : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have hl := hS0 x hx
  have hℓK : ℓ (segmentMap π t x) = t * ℓ x := by
    simp [segmentMap_apply, hℓπ]
  have hBK : ContDiff ℝ ∞ fun y => B (segmentMap π t y) :=
    hB.comp (segmentMap π t).contDiff
  have hb : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun y => B (segmentMap π t y)) x‖ ≤
      CB * Real.exp (a * (t * ℓ x)) * M ^ k := fun i hi => by
    rw [show (fun y => B (segmentMap π t y)) = B ∘ segmentMap π t from rfl,
      (segmentMap π t).iteratedFDeriv_comp_right hB x (mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul ?_ ((pow_le_pow_left₀ (norm_nonneg _) hK i).trans
      (pow_le_pow_right₀ hM1 hi)) (by positivity) (by positivity)
    rw [← hℓK]
    exact hCB i hi _ (by rw [segmentMap_apply]; exact hS x hx t ht)
  have hn : ∀ j, ‖iteratedFDeriv ℝ j N x‖ ≤ D * (1 + ℓ x) := fun j => by
    have hle : ‖N‖ ≤ D * (1 + ℓ x) :=
      (le_add_of_nonneg_left (abs_nonneg C₀)).trans (le_mul_of_one_le_right (by positivity)
        (by linarith))
    rcases j with _ | _ | j
    · rw [norm_iteratedFDeriv_zero, hN, sub_apply, ContinuousLinearMap.id_apply]
      exact (hC₀ x hx).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_right (norm_nonneg _))) (by linarith))
    · rw [norm_iteratedFDeriv_one, N.fderiv]
      exact hle
    · rw [← norm_iteratedFDeriv_fderiv,
        show fderiv ℝ N = fun _ => N from funext fun y => N.fderiv,
        iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
      exact (norm_nonneg _).trans hle
  -- the bilinear evaluation, then the linear composition with the segment map
  set E : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ := ContinuousLinearMap.id ℝ _
  set Λ : (X →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ := (compL ℝ X X ℝ).flip (segmentMap π t)
  have hinner : ContDiff ℝ ∞ fun y => E (B (segmentMap π t y)) (N y) := hBK.clm_apply N.contDiff
  have hΛ : ‖Λ‖ ≤ M := by
    refine opNorm_le_bound _ (by positivity) fun g => ?_
    show ‖g.comp (segmentMap π t)‖ ≤ M * ‖g‖
    exact (opNorm_comp_le _ _).trans (by rw [mul_comm]; gcongr)
  rw [show (fun y => integrand B π (y, t)) = fun y => Λ (E (B (segmentMap π t y)) (N y)) from rfl]
  refine (Λ.norm_iteratedFDeriv_comp_left (n := k) hinner.contDiffAt (mod_cast le_top)).trans ?_
  rw [mul_assoc M]
  refine mul_le_mul hΛ ?_ (norm_nonneg _) (by positivity)
  refine (E.norm_iteratedFDeriv_le_of_bilinear hBK N.contDiff x
    (show (k : ℕ∞ω) ≤ ∞ from mod_cast le_top)).trans ?_
  refine (mul_le_of_le_one_left (by positivity) norm_id_le).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => B (segmentMap π t y)) x‖ *
        ‖iteratedFDeriv ℝ (k - i) N x‖
      ≤ (k.choose i : ℝ) * (CB * Real.exp (a * (t * ℓ x)) * M ^ k) * (D * (1 + ℓ x)) := by
        refine mul_le_mul ?_ (hn _) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (hb i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
          (Nat.cast_nonneg _)
    _ = _ := by ring

end PrimitiveDerivBound

open PrimitiveDerivBound

/-- **A primitive with bounds.**  A closed two-form whose pull-back by the linear map `π`
vanishes at every point has a primitive, invariant under the translations fixed by `π` that keep
the form, with the same exponential bounds on all derivatives. -/
theorem exists_primitive_derivBoundOn {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (B : X → X →L[ℝ] X →L[ℝ] ℝ) (hB : ContDiff ℝ ∞ B)
    (hanti : ∀ x a b, B x b a = -B x a b)
    (hclosed : ∀ x a b c,
      fderiv ℝ B x a b c + fderiv ℝ B x b c a + fderiv ℝ B x c a b = 0)
    (π : X →L[ℝ] X) (hπ : ∀ x a b, B x (π a) (π b) = 0) (ℓ : X →L[ℝ] ℝ)
    (hℓπ : ∀ x, ℓ (π x) = 0) (S : Set X)
    (hS : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, π x + t • (x - π x) ∈ S)
    (hS0 : ∀ x ∈ S, 0 ≤ ℓ x) (hSn : ∃ C, ∀ x ∈ S, ‖x - π x‖ ≤ C * (1 + ℓ x))
    {a : ℝ} (ha : 0 < a) (hBb : ∀ N, DerivBoundOn N (fun x => Real.exp (a * ℓ x)) B S) :
    ∃ α : X → X →L[ℝ] ℝ, ContDiff ℝ ∞ α ∧
      (∀ x u v, fderiv ℝ α x u v - fderiv ℝ α x v u = B x u v) ∧
      (∀ τ, π τ = τ → (∀ x, B (x + τ) = B x) → ∀ x, α (x + τ) = α x) ∧
      ∀ N, DerivBoundOn N (fun x => Real.exp (a * ℓ x)) α S := by
  set N : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - π with hN
  have hKp : ContDiff ℝ ∞ fun p : X × ℝ => segmentMap π p.2 :=
    contDiff_const.add (contDiff_snd.smul contDiff_const)
  have hG : ContDiff ℝ ∞ (integrand B π) :=
    ((hB.comp (hKp.clm_apply contDiff_fst)).clm_apply (N.contDiff.comp contDiff_fst)).clm_comp hKp
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, integrand B π (x, t),
    contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral isOpen_univ hG.contDiffOn),
    fun x u v => ?_, fun τ hτ hBτ x => ?_, fun n => ?_⟩
  · have hBd : Differentiable ℝ B := hB.differentiable (by simp)
    have hderiv : ∀ t : ℝ, HasFDerivAt (fun y => integrand B π (y, t))
        ((fderiv ℝ (integrand B π) (x, t)).comp (inl ℝ X ℝ)) x := fun t =>
      HasFDerivAt.comp (g := integrand B π) (f := fun y : X => (y, t)) x
        (hG.differentiable (by simp) (x, t)).hasFDerivAt (hasFDerivAt_prodMk_left x t)
    have hval : ∀ (t : ℝ) u v, (fderiv ℝ (integrand B π) (x, t)).comp (inl ℝ X ℝ) u v =
        fderiv ℝ B (segmentMap π t x) (segmentMap π t u) (N x) (segmentMap π t v) +
          B (segmentMap π t x) (N u) (segmentMap π t v) := fun t u v => by
      have h1 := (((hBd (segmentMap π t x)).hasFDerivAt.comp x
        (segmentMap π t).hasFDerivAt).clm_apply N.hasFDerivAt).clm_comp
          (hasFDerivAt_const (segmentMap π t) x)
      rw [(hderiv t).unique h1]
      simp [hN, add_comm]
    have hflip : ∀ y e p q, fderiv ℝ B y e q p = -fderiv ℝ B y e p q := fun y e p q => by
      have h2 : ∀ p q, fderiv ℝ (fun z => B z p q) y e = fderiv ℝ B y e p q := fun p q => by
        rw [(((hBd y).hasFDerivAt.clm_apply (hasFDerivAt_const p y)).clm_apply
          (hasFDerivAt_const q y)).fderiv]
        simp
      rw [← h2, ← h2, show (fun z => B z q p) = fun z => -B z p q from funext fun z => hanti z p q,
        fderiv_fun_neg, neg_apply]
    -- the derivative of the pull-back in time
    have hKt : ∀ (w : X) (t : ℝ), HasDerivAt (fun t => segmentMap π t w) (N w) t := fun w t => by
      have h := ((hasDerivAt_id t).smul_const (N w)).const_add (π w)
      simpa [segmentMap_apply, hN] using h
    have hφ : ∀ t : ℝ,
        HasDerivAt (fun t => B (segmentMap π t x) (segmentMap π t u) (segmentMap π t v))
          ((fderiv ℝ (integrand B π) (x, t)).comp (inl ℝ X ℝ) u v -
            (fderiv ℝ (integrand B π) (x, t)).comp (inl ℝ X ℝ) v u) t := fun t => by
      have h1 : HasDerivAt (fun t => B (segmentMap π t x))
          (fderiv ℝ B (segmentMap π t x) (N x)) t :=
        (hBd _).hasFDerivAt.comp_hasDerivAt t (hKt x t)
      have h2 := (h1.clm_apply (hKt u t)).clm_apply (hKt v t)
      refine h2.congr_deriv ?_
      rw [hval, hval, add_apply]
      linarith [hclosed (segmentMap π t x) (segmentMap π t u) (N x) (segmentMap π t v),
        hflip (segmentMap π t x) (segmentMap π t v) (N x) (segmentMap π t u),
        hflip (segmentMap π t x) (N x) (segmentMap π t u) (segmentMap π t v),
        hanti (segmentMap π t x) (segmentMap π t u) (N v)]
    have hc : ∀ u v, Continuous fun t : ℝ =>
        (fderiv ℝ (integrand B π) (x, t)).comp (inl ℝ X ℝ) u v := fun u v => by
      have h := hG.continuous_fderiv (by simp)
      fun_prop
    have hint : IntervalIntegrable
        (fun t => (fderiv ℝ (integrand B π) (x, t)).comp (inl ℝ X ℝ)) volume 0 1 :=
      (((hG.continuous_fderiv (by simp)).comp (Continuous.prodMk_right x)).clm_comp
        continuous_const).intervalIntegrable _ _
    rw [(ParametricInterval.hasFDerivAt_integral isOpen_univ (hG.of_le (by simp)).contDiffOn
      (mem_univ x)).fderiv]
    have happ : ∀ u v, (∫ t in (0 : ℝ)..1,
        (fderiv ℝ (integrand B π) (x, t)).comp (inl ℝ X ℝ)) u v =
        ∫ t in (0 : ℝ)..1, (fderiv ℝ (integrand B π) (x, t)).comp (inl ℝ X ℝ) u v :=
      fun u v => (((apply ℝ ℝ v).comp (apply ℝ (X →L[ℝ] ℝ) u)).intervalIntegral_comp_comm hint).symm
    rw [happ, happ, ← intervalIntegral.integral_sub ((hc u v).intervalIntegrable _ _)
      ((hc v u).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hφ t)
        (((hc u v).sub (hc v u)).intervalIntegrable _ _)]
    simp [segmentMap_apply, hπ]
  · have hK : ∀ t, segmentMap π t (x + τ) = segmentMap π t x + τ := fun t => by
      simp [segmentMap_apply, map_add, hτ]
    simp only [integrand, hK, hBτ, map_add]
    simp [hτ]
  · rw [DerivBoundOn.iff_forall]
    intro k _
    obtain ⟨C, hC0, hC⟩ := norm_iteratedFDeriv_integrand_le hB π ℓ hℓπ hS hS0 hSn k (hBb k)
    refine ⟨C * (1 + 1 / a), fun x hx => ?_⟩
    refine (norm_iteratedFDeriv_integral_le k hG (x := x)
      (M := fun t => C * (Real.exp (a * (t * ℓ x)) * (1 + ℓ x))) (by fun_prop)
      fun t ht => hC x hx t ht).trans ?_
    rw [intervalIntegral.integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_exp_mul_le ha (hS0 x hx)) hC0
