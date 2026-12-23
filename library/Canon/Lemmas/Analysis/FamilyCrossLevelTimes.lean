/-
Critical points of two families of periodic functions lie on one level at finitely many times.
-/
import Canon.Lemmas.Analysis.FamilyLevelTimes

/-!
# Times at which critical points of two periodic families lie on one level

Let `h` and `g` be two smooth families of `2π`-periodic functions, the time `u` running through
the unit interval, such as the heights of two components of a family of links.  This file shows
that the times at which a critical point of `h u` and a critical point of `g u` have the same
value are finite in number when, at every such time, the two critical points are nondegenerate
and their values move with different speeds.

The pairs in question are the zeros of the map
`(u, s, s') ↦ (deriv (h u) s, deriv (g u) s', h u s - g u s')`.  By periodicity every such time
has a zero in the compact box of the triples with `u` in the unit interval and `s`, `s'` in
`[0, 2π]`; by the assumption the derivative of the map at such a zero is injective, so the zero
is isolated.  No gap between the two critical points is needed, since they belong to different
functions.

## Main definitions

* `Analysis.crossPairMap`: the map whose zeros are the pairs of critical points on one level.

## Main results

* `Analysis.fderiv_crossPairMap_apply`: the derivative of `Analysis.crossPairMap`.
* `Analysis.injective_fderiv_crossPairMap`,
  `Analysis.deriv_ne_deriv_of_injective_fderiv_crossPairMap`: at a pair of nondegenerate critical
  points on one level the derivative is injective exactly when the two values move with
  different speeds.
* `Analysis.finite_cross_level_times`: the times with a critical point of each family on one
  level are finite in number.
-/

open Set Filter Topology Reidemeister.Smooth
open scoped ContDiff

namespace Analysis

variable {h g : ℝ → ℝ → ℝ}

/-- The map whose zeros are the pairs of a critical point of `h u` and a critical point of `g u`
that lie on one level: at time `u` and parameters `s`, `s'` it records the derivative of `h u`
at `s`, the derivative of `g u` at `s'` and the difference of the two values. -/
noncomputable def crossPairMap (h g : ℝ → ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (deriv (h x.1) x.2.1, deriv (g x.1) x.2.2, h x.1 x.2.1 - g x.1 x.2.2)

/-- For one family the map `crossPairMap` is `levelPairMap`. -/
theorem crossPairMap_self (h : ℝ → ℝ → ℝ) : crossPairMap h h = levelPairMap h :=
  rfl

/-- The map `crossPairMap` of two smooth families is smooth. -/
theorem contDiff_crossPairMap (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (gs : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2) : ContDiff ℝ ∞ (crossPairMap h g) := by
  have hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (h p.1) p.2 := contDiff_deriv_moving hs
  have gV : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (g p.1) p.2 := contDiff_deriv_moving gs
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => deriv (h x.1) x.2.1 :=
    hV.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => deriv (g x.1) x.2.2 :=
    gV.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  exact h1.prodMk (h2.prodMk (contDiff_diffMap hs gs))

/-- The derivative of `crossPairMap` in terms of the partial derivatives of the two families. -/
theorem fderiv_crossPairMap_apply (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (gs : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2) (u s s' σ τ τ' : ℝ) :
    fderiv ℝ (crossPairMap h g) (u, s, s') (σ, τ, τ') =
      (σ * deriv (fun v => deriv (h v) s) u + τ * deriv (deriv (h u)) s,
        σ * deriv (fun v => deriv (g v) s') u + τ' * deriv (deriv (g u)) s',
        σ * (deriv (fun v => h v s) u - deriv (fun v => g v s') u) + τ * deriv (h u) s -
          τ' * deriv (g u) s') := by
  have hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => (fun v t => deriv (h v) t) p.1 p.2 :=
    contDiff_deriv_moving hs
  have gV : ContDiff ℝ ∞ fun p : ℝ × ℝ => (fun v t => deriv (g v) t) p.1 p.2 :=
    contDiff_deriv_moving gs
  let P₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let P₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => deriv (h x.1) x.2.1)
      ((fderiv ℝ (fun p : ℝ × ℝ => (fun v t => deriv (h v) t) p.1 p.2) (u, s)).comp P₁)
      (u, s, s') :=
    (hasFDerivAt_moving (γ := fun v t => deriv (h v) t) hV (P₁ (u, s, s'))).comp (u, s, s')
      P₁.hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => deriv (g x.1) x.2.2)
      ((fderiv ℝ (fun p : ℝ × ℝ => (fun v t => deriv (g v) t) p.1 p.2) (u, s')).comp P₂)
      (u, s, s') :=
    (hasFDerivAt_moving (γ := fun v t => deriv (g v) t) gV (P₂ (u, s, s'))).comp (u, s, s')
      P₂.hasFDerivAt
  have h3 : HasFDerivAt (diffMap h g) (fderiv ℝ (diffMap h g) (u, s, s')) (u, s, s') :=
    (((contDiff_diffMap hs gs).differentiable (by simp)) (u, s, s')).hasFDerivAt
  have h4 : HasFDerivAt (crossPairMap h g) _ (u, s, s') := h1.prodMk (h2.prodMk h3)
  have e1 : P₁ (σ, τ, τ') = (σ, τ) := rfl
  have e2 : P₂ (σ, τ, τ') = (σ, τ') := rfl
  rw [h4.fderiv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, e2,
    fderiv_moving_apply' (γ := fun v t => deriv (h v) t) hV,
    fderiv_moving_apply' (γ := fun v t => deriv (g v) t) gV, fderiv_diffMap_apply hs gs]
  simp only [timeDeriv, smul_eq_mul]

/-- At a pair of nondegenerate critical points of the two families on one level whose values
move with different speeds, the derivative of `crossPairMap` is injective. -/
theorem injective_fderiv_crossPairMap (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (gs : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2)
    {u s s' : ℝ} (hc : deriv (h u) s = 0) (hc' : deriv (g u) s' = 0)
    (hn : deriv (deriv (h u)) s ≠ 0) (hn' : deriv (deriv (g u)) s' ≠ 0)
    (ht : deriv (fun v => h v s) u ≠ deriv (fun v => g v s') u) :
    Function.Injective (fderiv ℝ (crossPairMap h g) (u, s, s')) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨σ, τ, τ'⟩ hv
  rw [fderiv_crossPairMap_apply hs gs, hc, hc'] at hv
  simp only [Prod.mk_eq_zero, mul_zero, add_zero, sub_zero] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  have hσ : σ = 0 := (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 ht)
  subst hσ
  simp only [zero_mul, zero_add] at h1 h2
  have hτ : τ = 0 := (mul_eq_zero.1 h1).resolve_right hn
  have hτ' : τ' = 0 := (mul_eq_zero.1 h2).resolve_right hn'
  rw [hτ, hτ']
  rfl

/-- Conversely, at a pair of critical points of the two families at which the derivative of
`crossPairMap` is injective, the two values move with different speeds: otherwise the last
component of the derivative would vanish, while an injective linear map of a space of finite
dimension to itself is onto. -/
theorem deriv_ne_deriv_of_injective_fderiv_crossPairMap
    (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (gs : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2)
    {u s s' : ℝ} (hc : deriv (h u) s = 0) (hc' : deriv (g u) s' = 0)
    (hinj : Function.Injective (fderiv ℝ (crossPairMap h g) (u, s, s'))) :
    deriv (fun v => h v s) u ≠ deriv (fun v => g v s') u := by
  intro heq
  have hzero : ∀ w, (fderiv ℝ (crossPairMap h g) (u, s, s') w).2.2 = 0 := by
    rintro ⟨σ, τ, τ'⟩
    rw [fderiv_crossPairMap_apply hs gs, hc, hc', heq]
    simp
  have hsurj : Function.Surjective (fderiv ℝ (crossPairMap h g) (u, s, s')) :=
    (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (crossPairMap h g) (u, s, s')).toLinearMap)).1 hinj
  obtain ⟨w, hw⟩ := hsurj (0, 0, 1)
  have h0 := hzero w
  rw [hw] at h0
  exact one_ne_zero h0

/-- **Critical points of two families on one level occur at finitely many times.**  Let `h` and
`g` be smooth families of `2π`-periodic functions.  Suppose that whenever a critical point of
`h u` and a critical point of `g u` have the same value, both are nondegenerate and their values
move with different speeds.  Then this happens at finitely many times `u` of the unit
interval. -/
theorem finite_cross_level_times (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (gs : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2)
    (hper : ∀ u, Function.Periodic (h u) (2 * Real.pi))
    (gper : ∀ u, Function.Periodic (g u) (2 * Real.pi))
    (hpair : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', deriv (h u) s = 0 → deriv (g u) s' = 0 →
      h u s = g u s' →
      deriv (deriv (h u)) s ≠ 0 ∧ deriv (deriv (g u)) s' ≠ 0 ∧
        deriv (fun v => h v s) u ≠ deriv (fun v => g v s') u) :
    {u | u ∈ Icc (0 : ℝ) 1 ∧ ∃ s s', deriv (h u) s = 0 ∧ deriv (g u) s' = 0 ∧
      h u s = g u s'}.Finite := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ
      Icc (0 : ℝ) (2 * Real.pi))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hZ : {x : ℝ × ℝ × ℝ | x ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ
      Icc (0 : ℝ) (2 * Real.pi)) ∧ crossPairMap h g x = 0}.Finite := by
    refine TangleB.finite_of_forall_eventually_notMem hK (fun z hz => hz.1) fun z hz => ?_
    have hsm : ContDiff ℝ ∞ (crossPairMap h g) := contDiff_crossPairMap hs gs
    have key := TangleB.eventually_ne_zero_of_injective_fderiv (f := crossPairMap h g) (z := z)
      ((hsm.differentiable (by simp)) z) fun h0 => by
        obtain ⟨u, s, s'⟩ := z
        have h0' : deriv (h u) s = 0 ∧ deriv (g u) s' = 0 ∧ h u s - g u s' = 0 := by
          simpa only [crossPairMap, Prod.mk_eq_zero] using h0
        obtain ⟨hc, hc', hl⟩ := h0'
        obtain ⟨p1, p2, p3⟩ := hpair u hz.1 s s' hc hc' (sub_eq_zero.1 hl)
        exact injective_fderiv_crossPairMap hs gs hc hc' p1 p2 p3
    filter_upwards [key] with z' hz' hmem
    exact hz' hmem.2
  refine (hZ.image Prod.fst).subset ?_
  rintro u ⟨hu, s, s', hc, hc', hl⟩
  have hP : 0 < 2 * Real.pi := by positivity
  obtain ⟨k₀, m₀⟩ : ∃ k : ℤ, s - k • (2 * Real.pi) ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    ⟨toIcoDiv hP 0 s, by rw [self_sub_toIcoDiv_zsmul]; exact toIcoMod_mem_Ico hP 0 s⟩
  obtain ⟨k₁, m₁⟩ : ∃ k : ℤ, s' - k • (2 * Real.pi) ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    ⟨toIcoDiv hP 0 s', by rw [self_sub_toIcoDiv_zsmul]; exact toIcoMod_mem_Ico hP 0 s'⟩
  have f₀ : h u (s - k₀ • (2 * Real.pi)) = h u s := (hper u).sub_zsmul_eq k₀
  have f₁ : g u (s' - k₁ • (2 * Real.pi)) = g u s' := (gper u).sub_zsmul_eq k₁
  have d₀ : deriv (h u) (s - k₀ • (2 * Real.pi)) = 0 := by
    rw [(periodic_deriv_of_periodic (hper u)).sub_zsmul_eq k₀, hc]
  have d₁ : deriv (g u) (s' - k₁ • (2 * Real.pi)) = 0 := by
    rw [(periodic_deriv_of_periodic (gper u)).sub_zsmul_eq k₁, hc']
  refine ⟨(u, s - k₀ • (2 * Real.pi), s' - k₁ • (2 * Real.pi)),
    ⟨⟨hu, ⟨m₀.1, by linarith [m₀.2]⟩, ⟨m₁.1, by linarith [m₁.2]⟩⟩, ?_⟩, rfl⟩
  show (deriv (h u) (s - k₀ • (2 * Real.pi)), deriv (g u) (s' - k₁ • (2 * Real.pi)),
    h u (s - k₀ • (2 * Real.pi)) - g u (s' - k₁ • (2 * Real.pi))) = 0
  rw [d₀, d₁, f₀, f₁, hl, sub_self]
  rfl

end Analysis
