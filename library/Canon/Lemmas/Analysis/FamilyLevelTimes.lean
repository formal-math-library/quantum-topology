/-
Two critical points of a family of periodic functions lie on one level at finitely many times.
-/
import Canon.Lemmas.Tangle.DefectFinite
import Canon.Lemmas.Analysis.FamilyFlatTimes
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Times at which two critical points of a periodic family lie on one level

Let `h : ℝ → ℝ → ℝ` be a smooth family of `2π`-periodic functions `h u`, the time `u` running
through the unit interval.  A time is *nonstrict* when two critical points of `h u` that are
not congruent modulo `2π` have the same value.  This file shows that the nonstrict times are
finite in number when

* two critical points at distance less than `r` never have the same value, and
* at a nonstrict time the two critical points are nondegenerate and their values move with
  different speeds.

The pairs in question are the zeros of the map
`(u, s, s') ↦ (deriv (h u) s, deriv (h u) s', h u s - h u s')`.  By periodicity and the first
assumption every nonstrict time has a zero in the compact set of the triples with `u` in the
unit interval, `s` in `[0, 2π]` and `s + r ≤ s' ≤ s + 2π - r`; by the second assumption the
derivative of the map at such a zero is injective, so the zero is isolated.

## Main definitions

* `Analysis.levelPairMap`: the map whose zeros are the pairs of critical points on one level.
* `Analysis.levelPairDomain`: the compact set of normalised triples.

## Main results

* `Analysis.fderiv_levelPairMap_apply`: the derivative of `Analysis.levelPairMap`.
* `Analysis.exists_mem_levelPairDomain`: every pair of critical points on one level can be
  moved into `Analysis.levelPairDomain`.
* `Analysis.finite_nonstrict_times`: the nonstrict times are finite in number.
-/

open Set Filter Topology Reidemeister.Smooth
open scoped ContDiff

namespace Analysis

variable {h : ℝ → ℝ → ℝ}

/-- The map whose zeros are the pairs of critical points of a family of functions that lie on
one level: at time `u` and parameters `s`, `s'` it records the derivatives of `h u` at `s` and
at `s'` and the difference of its values there. -/
noncomputable def levelPairMap (h : ℝ → ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (deriv (h x.1) x.2.1, deriv (h x.1) x.2.2, h x.1 x.2.1 - h x.1 x.2.2)

/-- The map `levelPairMap` of a smooth family is smooth. -/
theorem contDiff_levelPairMap (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2) :
    ContDiff ℝ ∞ (levelPairMap h) := by
  have hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (h p.1) p.2 := contDiff_deriv_moving hs
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => deriv (h x.1) x.2.1 :=
    hV.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => deriv (h x.1) x.2.2 :=
    hV.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  exact h1.prodMk (h2.prodMk (contDiff_diffMap hs hs))

/-- The derivative of `levelPairMap` in terms of the partial derivatives of the family. -/
theorem fderiv_levelPairMap_apply (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (u s s' σ τ τ' : ℝ) :
    fderiv ℝ (levelPairMap h) (u, s, s') (σ, τ, τ') =
      (σ * deriv (fun v => deriv (h v) s) u + τ * deriv (deriv (h u)) s,
        σ * deriv (fun v => deriv (h v) s') u + τ' * deriv (deriv (h u)) s',
        σ * (deriv (fun v => h v s) u - deriv (fun v => h v s') u) + τ * deriv (h u) s -
          τ' * deriv (h u) s') := by
  have hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => (fun v t => deriv (h v) t) p.1 p.2 :=
    contDiff_deriv_moving hs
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
  have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => deriv (h x.1) x.2.2)
      ((fderiv ℝ (fun p : ℝ × ℝ => (fun v t => deriv (h v) t) p.1 p.2) (u, s')).comp P₂)
      (u, s, s') :=
    (hasFDerivAt_moving (γ := fun v t => deriv (h v) t) hV (P₂ (u, s, s'))).comp (u, s, s')
      P₂.hasFDerivAt
  have h3 : HasFDerivAt (diffMap h h) (fderiv ℝ (diffMap h h) (u, s, s')) (u, s, s') :=
    (((contDiff_diffMap hs hs).differentiable (by simp)) (u, s, s')).hasFDerivAt
  have h4 : HasFDerivAt (levelPairMap h) _ (u, s, s') := h1.prodMk (h2.prodMk h3)
  have e1 : P₁ (σ, τ, τ') = (σ, τ) := rfl
  have e2 : P₂ (σ, τ, τ') = (σ, τ') := rfl
  rw [h4.fderiv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, e2,
    fderiv_moving_apply' (γ := fun v t => deriv (h v) t) hV,
    fderiv_moving_apply' (γ := fun v t => deriv (h v) t) hV, fderiv_diffMap_apply hs hs]
  simp only [timeDeriv, smul_eq_mul]

/-- At a pair of nondegenerate critical points on one level whose values move with different
speeds, the derivative of `levelPairMap` is injective. -/
theorem injective_fderiv_levelPairMap (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    {u s s' : ℝ} (hc : deriv (h u) s = 0) (hc' : deriv (h u) s' = 0)
    (hn : deriv (deriv (h u)) s ≠ 0) (hn' : deriv (deriv (h u)) s' ≠ 0)
    (ht : deriv (fun v => h v s) u ≠ deriv (fun v => h v s') u) :
    Function.Injective (fderiv ℝ (levelPairMap h) (u, s, s')) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨σ, τ, τ'⟩ hv
  rw [fderiv_levelPairMap_apply hs, hc, hc'] at hv
  simp only [Prod.mk_eq_zero, mul_zero, add_zero, sub_zero] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  have hσ : σ = 0 := (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 ht)
  subst hσ
  simp only [zero_mul, zero_add] at h1 h2
  have hτ : τ = 0 := (mul_eq_zero.1 h1).resolve_right hn
  have hτ' : τ' = 0 := (mul_eq_zero.1 h2).resolve_right hn'
  rw [hτ, hτ']
  rfl

/-- The set of the triples of a time `u` in the unit interval and two parameters `s`, `s'` with
`s` in `[0, 2π]` and `s + r ≤ s' ≤ s + 2π - r`. -/
def levelPairDomain (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.1 ∈ Icc (0 : ℝ) (2 * Real.pi) ∧ x.2.1 + r ≤ x.2.2 ∧
    x.2.2 ≤ x.2.1 + 2 * Real.pi - r}

/-- The set `levelPairDomain r` is compact. -/
theorem isCompact_levelPairDomain (r : ℝ) : IsCompact (levelPairDomain r) := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
        (isCompact_Icc (a := r) (b := 2 * Real.pi + 2 * Real.pi - r)))) ?_ ?_
  · have e : levelPairDomain r = (Prod.fst ⁻¹' Icc (0 : ℝ) 1) ∩
        ((fun x : ℝ × ℝ × ℝ => x.2.1) ⁻¹' Icc (0 : ℝ) (2 * Real.pi)) ∩
        {x : ℝ × ℝ × ℝ | x.2.1 + r ≤ x.2.2} ∩
        {x : ℝ × ℝ × ℝ | x.2.2 ≤ x.2.1 + 2 * Real.pi - r} := by
      ext x
      simp only [levelPairDomain, mem_ofPred_eq, mem_inter_iff, mem_preimage, and_assoc]
    rw [e]
    exact (((isClosed_Icc.preimage continuous_fst).inter
      (isClosed_Icc.preimage (by fun_prop))).inter
        (isClosed_le (by fun_prop) (by fun_prop))).inter
          (isClosed_le (by fun_prop) (by fun_prop))
  · rintro ⟨u, s, s'⟩ ⟨hu, hs, h1, h2⟩
    dsimp only at hu hs h1 h2
    exact ⟨hu, hs, by linarith [hs.1], by linarith [hs.2]⟩

/-- The two parameters of a triple in `levelPairDomain r` are not congruent modulo `2π`. -/
theorem not_exists_int_of_mem_levelPairDomain {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ levelPairDomain r) : ¬ ∃ k : ℤ, x.2.1 - x.2.2 = k * (2 * Real.pi) := by
  rintro ⟨k, hk⟩
  obtain ⟨-, -, h1, h2⟩ := hx
  have hP : 0 < 2 * Real.pi := by positivity
  have hk0 : (k : ℝ) < 0 := by
    by_contra hcon
    have h3 := mul_nonneg (not_lt.1 hcon) hP.le
    linarith
  have hk1 : (k : ℝ) ≤ -1 := by
    have h3 : k < 0 := by exact_mod_cast hk0
    have h4 : k ≤ -1 := by omega
    exact_mod_cast h4
  have h5 : (k : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
    mul_le_mul_of_nonneg_right hk1 hP.le
  linarith

/-- Normalisation: if two critical points at distance less than `r` never have the same value,
every pair of critical points of `h u` on one level that are not congruent modulo `2π` can be
moved, by multiples of the period, to a zero of `levelPairMap` in `levelPairDomain r`. -/
theorem exists_mem_levelPairDomain (hper : ∀ u, Function.Periodic (h u) (2 * Real.pi)) {r : ℝ}
    (hgap : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', s < s' → s' < s + r → deriv (h u) s = 0 →
      deriv (h u) s' = 0 → h u s ≠ h u s')
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s s' : ℝ} (hc : deriv (h u) s = 0)
    (hc' : deriv (h u) s' = 0) (hl : h u s = h u s')
    (hn : ¬ ∃ k : ℤ, s - s' = k * (2 * Real.pi)) :
    ∃ x ∈ levelPairDomain r, x.1 = u ∧ levelPairMap h x = 0 := by
  have hP : 0 < 2 * Real.pi := by positivity
  have hD := periodic_deriv_of_periodic (hper u)
  obtain ⟨k₀, m₀⟩ : ∃ k : ℤ, s - k • (2 * Real.pi) ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    ⟨toIcoDiv hP 0 s, by rw [self_sub_toIcoDiv_zsmul]; exact toIcoMod_mem_Ico hP 0 s⟩
  obtain ⟨k₁, m₁⟩ : ∃ k : ℤ, s' - k • (2 * Real.pi) ∈
      Ico (s - k₀ • (2 * Real.pi)) (s - k₀ • (2 * Real.pi) + 2 * Real.pi) :=
    ⟨toIcoDiv hP _ s', by rw [self_sub_toIcoDiv_zsmul]; exact toIcoMod_mem_Ico hP _ s'⟩
  have f₀ : h u (s - k₀ • (2 * Real.pi)) = h u s := (hper u).sub_zsmul_eq k₀
  have f₁ : h u (s' - k₁ • (2 * Real.pi)) = h u s' := (hper u).sub_zsmul_eq k₁
  have d₀ : deriv (h u) (s - k₀ • (2 * Real.pi)) = 0 := by rw [hD.sub_zsmul_eq k₀, hc]
  have d₁ : deriv (h u) (s' - k₁ • (2 * Real.pi)) = 0 := by rw [hD.sub_zsmul_eq k₁, hc']
  have hne : s - k₀ • (2 * Real.pi) ≠ s' - k₁ • (2 * Real.pi) := by
    intro heq
    refine hn ⟨k₀ - k₁, ?_⟩
    simp only [zsmul_eq_mul] at heq
    push_cast
    linarith
  have hlt : s - k₀ • (2 * Real.pi) < s' - k₁ • (2 * Real.pi) := lt_of_le_of_ne m₁.1 hne
  have g₁ : s - k₀ • (2 * Real.pi) + r ≤ s' - k₁ • (2 * Real.pi) := by
    by_contra hcon
    exact hgap u hu _ _ hlt (not_le.1 hcon) d₀ d₁ (f₀.trans (hl.trans f₁.symm))
  have g₂ : s' - k₁ • (2 * Real.pi) + r ≤ s - k₀ • (2 * Real.pi) + 2 * Real.pi := by
    by_contra hcon
    refine hgap u hu _ _ m₁.2 (not_le.1 hcon) d₁ ((hD _).trans d₀) ?_
    rw [hper u (s - k₀ • (2 * Real.pi))]
    exact f₁.trans (hl.symm.trans f₀.symm)
  refine ⟨(u, s - k₀ • (2 * Real.pi), s' - k₁ • (2 * Real.pi)),
    ⟨hu, ⟨m₀.1, by linarith [m₀.2]⟩, g₁, by linarith⟩, rfl, ?_⟩
  show (deriv (h u) (s - k₀ • (2 * Real.pi)), deriv (h u) (s' - k₁ • (2 * Real.pi)),
    h u (s - k₀ • (2 * Real.pi)) - h u (s' - k₁ • (2 * Real.pi))) = 0
  rw [d₀, d₁, f₀, f₁, hl, sub_self]
  rfl

/-- **Two critical points on one level occur at finitely many times.**  Let `h` be a smooth
family of `2π`-periodic functions.  Suppose that two critical points of `h u` at distance less
than `r` never have the same value, and that whenever two critical points of `h u` that are not
congruent modulo `2π` have the same value, both are nondegenerate and their values move with
different speeds.  Then this happens at finitely many times `u` of the unit interval. -/
theorem finite_nonstrict_times (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (hper : ∀ u, Function.Periodic (h u) (2 * Real.pi)) {r : ℝ} (hr : 0 < r)
    (hgap : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', s < s' → s' < s + r → deriv (h u) s = 0 →
      deriv (h u) s' = 0 → h u s ≠ h u s')
    (hpair : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', deriv (h u) s = 0 → deriv (h u) s' = 0 →
      h u s = h u s' → (¬ ∃ k : ℤ, s - s' = k * (2 * Real.pi)) →
      deriv (deriv (h u)) s ≠ 0 ∧ deriv (deriv (h u)) s' ≠ 0 ∧
        deriv (fun v => h v s) u ≠ deriv (fun v => h v s') u) :
    {u | u ∈ Icc (0 : ℝ) 1 ∧ ∃ s s', deriv (h u) s = 0 ∧ deriv (h u) s' = 0 ∧
      h u s = h u s' ∧ ¬ ∃ k : ℤ, s - s' = k * (2 * Real.pi)}.Finite := by
  have hZ : {x : ℝ × ℝ × ℝ | x ∈ levelPairDomain r ∧ levelPairMap h x = 0}.Finite := by
    refine TangleB.finite_of_forall_eventually_notMem (isCompact_levelPairDomain r)
      (fun z hz => hz.1) fun z hz => ?_
    have hsm : ContDiff ℝ ∞ (levelPairMap h) := contDiff_levelPairMap hs
    have key := TangleB.eventually_ne_zero_of_injective_fderiv (f := levelPairMap h) (z := z)
      ((hsm.differentiable (by simp)) z) fun h0 => by
        obtain ⟨u, s, s'⟩ := z
        have h0' : deriv (h u) s = 0 ∧ deriv (h u) s' = 0 ∧ h u s - h u s' = 0 := by
          simpa only [levelPairMap, Prod.mk_eq_zero] using h0
        obtain ⟨hc, hc', hl⟩ := h0'
        obtain ⟨p1, p2, p3⟩ := hpair u hz.1 s s' hc hc' (sub_eq_zero.1 hl)
          (not_exists_int_of_mem_levelPairDomain hr hz)
        exact injective_fderiv_levelPairMap hs hc hc' p1 p2 p3
    filter_upwards [key] with z' hz' hmem
    exact hz' hmem.2
  refine (hZ.image Prod.fst).subset ?_
  rintro u ⟨hu, s, s', hc, hc', hl, hn⟩
  obtain ⟨x, hx, hxu, hx0⟩ := exists_mem_levelPairDomain hper hgap hu hc hc' hl hn
  exact ⟨x, ⟨hx, hx0⟩, hxu⟩

end Analysis
