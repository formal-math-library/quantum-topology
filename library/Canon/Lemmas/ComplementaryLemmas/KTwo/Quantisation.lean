/-
The quantisation condition on A-spectral curves.
-/
import Canon.Lemmas.ComplementaryLemmas.KTwo.Displacement

/-!
# The quantisation condition

## Main results

* `ComplementaryLemmas.IsFunctionField.exists_forall_loopSymbol_pow_eq_one`: if the symbol of two functions
  is torsion, their regulator along a closed curve without zeros and poles is a root of unity.
* `ComplementaryLemmas.IsASpectralPoint.exists_integral_eq`: on an A-spectral curve the integrals of `v du`
  along closed curves through the marked point are rational multiples of `π ^ 2`, with a common
  denominator.
-/

noncomputable section

open Filter Set Complex TopologicalRecursion
open scoped Topology Manifold Real

namespace ComplementaryLemmas

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The points at which a function is regular form an open set. -/
theorem isOpen_setOf_isRegularAt (f : X → ℂ) : IsOpen {p | IsRegularAt f p} := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  have h1 : ContinuousAt (extChartAt 𝓘(ℂ) p) p := continuousAt_extChartAt p
  have h2 := h1.eventually (hp.1.eventually_analyticAt.and
    (hp.1.continuousAt.eventually_ne (by rw [Function.comp_apply, extChartAt_to_inv]; exact hp.2)))
  filter_upwards [h2, extChartAt_source_mem_nhds (I := 𝓘(ℂ)) p] with q h3 h4
  refine isRegularAt_of_analyticAt h4 h3.1 ?_
  have h5 := h3.2
  rwa [Function.comp_apply, (extChartAt 𝓘(ℂ) p).left_inv h4] at h5

/-- A closed curve along which two functions are regular can be moved off a finite set without a
change of their symbol. -/
theorem exists_displacement_finite {f g : X → ℂ} {U : Set X} (hU : IsOpen U)
    (hf : ∀ p ∈ U, IsRegularAt f p) (hg : ∀ p ∈ U, IsRegularAt g p) {S : Set X} (hS : S.Finite)
    {γ : ℝ → X} (hγ : IsClosedCurve γ) (hγU : ∀ t, γ t ∈ U) :
    ∃ γ' : ℝ → X, IsClosedCurve γ' ∧ (∀ t, γ' t ∈ U \ S) ∧
      loopSymbol (f ∘ γ') (g ∘ γ') = loopSymbol (f ∘ γ) (g ∘ γ) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨γ, hγ, fun t => ⟨hγU t, id⟩, rfl⟩
  | @insert σ S _ hS ih =>
    obtain ⟨γ', h1, h2, h3⟩ := ih
    obtain ⟨γ'', h4, h5, h6⟩ := exists_displacement (hU.sdiff hS.isClosed)
      (fun p hp => hf p hp.1) (fun p hp => hg p hp.1) σ h1 h2
    exact ⟨γ'', h4, fun t => ⟨(h5 t).1.1, fun h => h.elim (h5 t).2 (h5 t).1.2⟩, h6.trans h3⟩

variable [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {F : Type*} [Field F] [Algebra ℂ F]
  {a b : Fˣ}

/-- **The regulator of a torsion symbol.** If the symbol of two functions is torsion, their
regulator along the closed curves without zeros and poles of them is a root of unity of a fixed
order. -/
theorem IsFunctionField.exists_forall_loopSymbol_pow_eq_one (h : IsFunctionField x ℓ a b)
    (hab : IsOfFinAddOrder (KTwo.symbol a b)) (hx : RiemannSurface.MeromorphicOn x univ)
    (hℓ : RiemannSurface.MeromorphicOn ℓ univ) :
    ∃ N > 0, ∀ γ : ℝ → X, IsClosedCurve γ → (∀ t, IsRegularAt x (γ t) ∧ IsRegularAt ℓ (γ t)) →
      loopSymbol (x ∘ γ) (ℓ ∘ γ) ^ N = 1 := by
  obtain ⟨N, hN, S, hS, h1⟩ := h.exists_loopSymbol_pow_eq_one hab hx hℓ
  refine ⟨N, hN, fun γ hγ hγ' => ?_⟩
  obtain ⟨γ', h2, h3, h4⟩ := exists_displacement_finite
    ((isOpen_setOf_isRegularAt x).inter (isOpen_setOf_isRegularAt ℓ)) (fun p hp => hp.1)
    (fun p hp => hp.2) hS hγ hγ'
  rw [← h4]
  exact h1 γ' h2 fun t => (h3 t).2

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- The form `df / f` along a curve. -/
theorem logDeriv_comp_curve {f : X → ℂ} {γ : ℝ → X} (hγ : IsClosedCurve γ) {t : ℝ}
    (hf : IsRegularAt f (γ t)) : logDeriv (f ∘ γ) t = dlog f (γ t) * velocity γ t := by
  have h1 : f ∘ γ =ᶠ[𝓝 t] (f ∘ (extChartAt 𝓘(ℂ) (γ t)).symm) ∘ (extChartAt 𝓘(ℂ) (γ t) ∘ γ) := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually
      (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) (γ t))] with s hs
    exact congrArg f ((extChartAt 𝓘(ℂ) (γ t)).left_inv hs).symm
  have h2 := logDeriv_comp (g := extChartAt 𝓘(ℂ) (γ t) ∘ γ) hf.1.differentiableAt
    ((contDiffAt_extChartAt hγ.1 t).differentiableAt one_ne_zero)
  rw [logDeriv_apply, h1.deriv_eq, h1.self_of_nhds, ← logDeriv_apply, h2]
  rfl

/-- **The quantisation condition.** On an A-spectral curve the integrals of `v du`, with
`u = (log x) / d` and `v = log ℓ`, along the closed curves that start at the marked point are
multiples of `2π² / N` for a fixed number `N`. -/
theorem IsASpectralPoint.exists_integral_eq {d : ℕ} {c : X} (h : IsASpectralPoint x ℓ d c)
    (hx : RiemannSurface.MeromorphicOn x univ) (hℓ : RiemannSurface.MeromorphicOn ℓ univ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (γ : ℝ → X) (v : ℝ → ℂ), IsClosedCurve γ → γ 0 = c →
      (∀ t, IsRegularAt x (γ t) ∧ IsRegularAt ℓ (γ t)) → Continuous v →
        (∀ t, exp (v t) = ℓ (γ t)) → ∃ k : ℤ,
          ∫ t in (0 : ℝ)..1, v t * (dlog x (γ t) / d * velocity γ t) = 2 * π ^ 2 * k / N := by
  obtain ⟨⟨m, hm, hm'⟩, -, -, F, _, _, a, b, hab, htor⟩ := h
  obtain ⟨N, hN, hpow⟩ := hab.exists_forall_loopSymbol_pow_eq_one htor hx hℓ
  obtain rfl | hd := d.eq_zero_or_pos
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ => ⟨0, by simp⟩⟩
  refine ⟨N * d, Nat.mul_pos hN hd, fun γ v hγ hc hreg hv hv' => ?_⟩
  have hxγ := hγ.isLoop fun t => (hreg t).1
  have hℓγ := hγ.isLoop fun t => (hreg t).2
  have h1 : loopSymbol (ℓ ∘ γ) (x ∘ γ) ^ N = 1 := by
    have h2 := congrArg (· ^ N) (loopSymbol_mul_loopSymbol hxγ hℓγ)
    simpa only [mul_pow, hpow γ hγ hreg, one_mul, one_pow] using h2
  obtain ⟨j, hj⟩ : ∃ j : ℤ, exp (j * (π * I)) = (x ∘ γ) 0 := by
    have h2 : (x c - 1) * (x c + 1) = 0 := by
      have h3 : x c ^ 2 = 1 := by rw [← hm, pow_right_comm, hm', one_pow]
      linear_combination h3
    rw [Function.comp_apply, hc]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact ⟨0, by simp [sub_eq_zero.1 h3]⟩
    · exact ⟨1, by simp [eq_neg_of_add_eq_zero_left h3]⟩
  obtain ⟨n, hn⟩ := hℓγ.exists_winding fun t _ => hv' t
  rw [loopSymbol_eq hℓγ hxγ (b := fun _ => j * (π * I)) hv.continuousOn (fun t _ => hv' t) hj,
    ← exp_nat_mul, exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 : ∫ t in (0 : ℝ)..1, v t * (dlog x (γ t) / d * velocity γ t) =
      (∫ t in (0 : ℝ)..1, v t * logDeriv (x ∘ γ) t) / d := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [logDeriv_comp_curve hγ (hreg t).1]
    ring
  refine ⟨-2 * k - j * n * N, ?_⟩
  rw [h2]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h3 := two_pi_I_ne_zero
  rw [hn, add_sub_cancel_left] at hk
  field_simp at hk
  push_cast
  field_simp
  linear_combination hk + (4 * π ^ 2 * k + 2 * π ^ 2 * j * n * N) * I_sq

end ComplementaryLemmas

end
