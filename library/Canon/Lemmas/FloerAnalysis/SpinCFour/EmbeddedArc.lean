/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.FloerAnalysis.SpinCFour.FlatHalfSpace
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Embedded one-manifolds around a point

Around each of its points an embedded one-manifold is the image of one smooth arc with a velocity
that is not zero.  In the half-space this arc is a smooth curve of `ℝ⁴`.  So an embedded
one-manifold has no cusps: where `g² = f³ k` for functions on the arc, with `k` not zero, the
derivatives of `f` and `g` vanish at an isolated zero of `f`.

## Main results

* `FloerAnalysis.IsEmbeddedOneManifold.exists_arc`: **the arc around a point**.
* `FloerAnalysis.IsEmbeddedOneManifold.exists_curve`: the same in the half-space.
* `FloerAnalysis.derivWithin_eq_zero_of_sq_eq_cube`, `IsEmbeddedOneManifold.not_cusp`: **cusps**.
-/

noncomputable section

namespace FloerAnalysis

open scoped Manifold ContDiff Topology
open Set Filter

/-- Around each of its points an embedded one-manifold is the image of one smooth arc with a
velocity that is not zero there. -/
theorem IsEmbeddedOneManifold.exists_arc {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {C : Set X} {p : X} (hC : IsEmbeddedOneManifold C)
    (hp : p ∈ C) : ∃ (a : ℝ → X) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ a s = p ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ a (Icc 0 1) ∧
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) a (Icc 0 1) s) ∧
      InjOn a (Icc 0 1) ∧ MapsTo a (Icc 0 1) C ∧ map a (𝓝[Icc 0 1] s) = 𝓝[C] p := by
  obtain ⟨m, n, a, c, ha, hc, -, -, he, rfl⟩ := hC
  obtain ⟨⟨i, s, hs⟩ | ⟨i, z⟩, rfl⟩ := hp
  · refine ⟨a i, s, hs, rfl, (ha i).1, (ha i).2 s hs, fun t ht u hu h => ?_,
      fun t ht => ⟨.inl (i, ⟨t, ht⟩), rfl⟩, ?_⟩
    · simpa using he.injective (a₁ := .inl (i, ⟨t, ht⟩)) (a₂ := .inl (i, ⟨u, hu⟩)) h
    · rw [← he.map_nhds_eq, nhds_inl, nhds_prod_eq, nhds_discrete, pure_prod, map_map, map_map,
        nhdsWithin_eq_map_subtype_coe hs, map_map]
      rfl
  · obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp (θ + 1 / 2) = z := ⟨Complex.arg z - 1 / 2, by simp⟩
    have hI : Icc (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (θ + t) :=
      contMDiff_circleExp.comp (contMDiff_const.add contMDiff_id)
    refine ⟨fun t => c i (Circle.exp (θ + t)), 1 / 2, mem_of_mem_nhds hI, rfl,
      ((hc i).1.comp h1).contMDiffOn, ?_, fun t ht u hu h => ?_,
      fun t _ => ⟨.inr (i, Circle.exp (θ + t)), rfl⟩, ?_⟩
    · rw [mfderivWithin_of_mem_nhds hI]
      have hs : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => θ + t) (1 / 2)
          (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id (𝕜 := ℝ) _).const_add θ).hasMFDerivAt
      have he := (((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp
        (1 / 2 : ℝ) hs)
      have := ((((hc i).1.mdifferentiableAt (by simp)).hasMFDerivAt).comp (1 / 2 : ℝ) he).mfderiv
      exact this ▸ ((hc i).2 _).comp (Manifold.injective_of_ne_zero_of_finrank_eq_one (V := ℝ)
        (W := EuclideanSpace ℝ (Fin 1)) (Module.finrank_self ℝ)
        (Manifold.mfderiv_circleExp_ne_zero (θ + 1 / 2)))
    · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd
        (Sum.inr_injective (he.injective (a₁ := .inr (i, _)) (a₂ := .inr (i, _)) h)))
      obtain rfl : k = 0 := by
        have hπ := Real.two_le_pi
        by_contra hk0
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have h2 : |(k : ℝ) * (2 * Real.pi)| ≤ 1 :=
          abs_le.2 ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
        nlinarith
      simpa using hk
    · rw [nhdsWithin_eq_nhds.2 hI, ← he.map_nhds_eq, nhds_inr, nhds_prod_eq, nhds_discrete (Fin n),
        pure_prod, map_map, map_map, ← isLocalHomeomorph_circleExp.map_nhds_eq,
        ← map_add_left_nhds, map_map, map_map]
      rfl

/-- Around each of its points an embedded one-manifold in the half-space is the image of one smooth
curve in `ℝ⁴` with a velocity that is not zero there. -/
theorem IsEmbeddedOneManifold.exists_curve
    {C : Set ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4))} (hC : IsEmbeddedOneManifold C)
    {p : ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4))} (hp : p ∈ C) :
    ∃ (a : ℝ → ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4))) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧
      (∀ j, ContDiffOn ℝ ∞ (fun t => (a t).1.val j) (Icc 0 1)) ∧
      (∃ j, derivWithin (fun t => (a t).1.val j) (Icc 0 1) s ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, a t = p ↔ t = s) ∧ MapsTo a (Icc 0 1) C ∧
      map a (𝓝[Icc 0 1] s) = 𝓝[C] p := by
  obtain ⟨a, s, hs, rfl, ha, hv, hi, hm⟩ := hC.exists_arc hp
  have hchart : ∀ y, ⇑(extChartAt (𝓡∂ 4) (y : ↥(⊤ : TopologicalSpace.Opens
      (EuclideanHalfSpace 4)))) = fun q => q.1.val := fun y => by
    funext q
    rw [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      FlatHalfSpace.atlas_eq _ _ (chart_mem_atlas (EuclideanHalfSpace 4) y)]
    rfl
  refine ⟨a, s, hs, contDiffOn_euclidean.1 fun t ht => ?_, ?_, fun t ht => hi.eq_iff ht hs, hm⟩
  · have := (contMDiffWithinAt_iff.1 (ha t ht)).2
    rw [hchart] at this
    simpa [Function.comp_def, chartAt_self_eq] using this
  · have hd := (ha.mdifferentiableOn (by simp) s hs).hasMFDerivWithinAt.2
    rw [writtenInExtChartAt, hchart] at hd
    replace hd : HasFDerivWithinAt (fun t => (a t).1.val)
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) a (Icc 0 1) s) (Icc 0 1) s := by
      simpa [Function.comp_def, chartAt_self_eq] using hd
    by_contra! h
    refine one_ne_zero (α := ℝ) (hv (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) ?_)
    refine Eq.trans (PiLp.ext fun j => ?_) (map_zero _).symm
    exact (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasFDerivWithinAt s
      hd).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)).symm.trans (h j)

/-- **Cusps.**  Where `g² = f³ k` on an interval and `k` is not zero at the only zero of `f`, the
derivatives of the smooth functions `f` and `g` vanish there. -/
theorem derivWithin_eq_zero_of_sq_eq_cube {f g k : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 1))
    (hg : ContDiffOn ℝ ∞ g (Icc 0 1)) (hk : ContDiffOn ℝ ∞ k (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, g t ^ 2 = f t ^ 3 * k t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 ↔ t = s) (hks : k s ≠ 0) :
    derivWithin f (Icc 0 1) s = 0 ∧ derivWithin g (Icc 0 1) s = 0 := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hf' : ContDiffOn ℝ ∞ (derivWithin f (Icc 0 1)) (Icc 0 1) := hf.derivWithin hu (by simp)
  have hg' : ContDiffOn ℝ ∞ (derivWithin g (Icc 0 1)) (Icc 0 1) := hg.derivWithin hu (by simp)
  have hk' : ContDiffOn ℝ ∞ (derivWithin k (Icc 0 1)) (Icc 0 1) := hk.derivWithin hu (by simp)
  have d {u : ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt u (derivWithin u (Icc 0 1) t) (Icc 0 1) t :=
    (hu.differentiableOn (by simp) t ht).hasDerivWithinAt
  let L : ℝ → ℝ := fun t => 3 * (derivWithin f (Icc 0 1) t * k t) + f t * derivWithin k (Icc 0 1) t
  let H : ℝ → ℝ := fun t => 4 * (k t * derivWithin g (Icc 0 1) t ^ 2) - f t * L t ^ 2
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ s → H t = 0 := fun t ht hts => by
    have e := (hu t ht).eq_deriv _ ((d hg ht).pow 2)
      ((((d hf ht).pow 3).mul (d hk ht)).congr h (h t ht))
    have e2 : f t ^ 3 * H t = 0 := by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply] at e
      linear_combination (2 * g t * derivWithin g (Icc 0 1) t + f t ^ 2 * L t) * e -
        4 * derivWithin g (Icc 0 1) t ^ 2 * h t ht
    exact (mul_eq_zero.1 e2).resolve_left (pow_ne_zero 3 fun h => hts ((h0 t ht).1 h))
  have hL := (((d hf' hs).mul (d hk hs)).const_mul 3).add ((d hf hs).mul (d hk' hs))
  have hH := (((d hk hs).mul ((d hg' hs).pow 2)).const_mul 4).sub ((d hf hs).mul (hL.pow 2))
  have h2 : H s = 0 := by
    have := accPt_principal_iff_nhdsWithin.1 (hu s hs).accPt
    exact tendsto_nhds_unique (hH.continuousWithinAt.mono (sdiff_subset (t := {s}))) <|
      tendsto_const_nhds.congr'
        (eventually_mem_nhdsWithin.mono fun t ht => (h1 t ht.1 ht.2).symm)
  have h3 := (hu s hs).eq_deriv _ hH ((hasDerivWithinAt_const s (Icc 0 1) 0).congr
    (fun t ht => if e : t = s then e ▸ h2 else h1 t ht e) h2)
  have hg0 : derivWithin g (Icc 0 1) s = 0 := by simpa [H, (h0 s hs).2 rfl, hks] using h2
  refine ⟨?_, hg0⟩
  simpa [hg0, (h0 s hs).2 rfl, hks] using h3

/-- An embedded one-manifold in the plane of the first two coordinates has no cusp, a point `p` with
`x₁² = (x₀ - p₀)³ k` along it for a function `k` of `x₀` that is not zero at `p`. -/
theorem IsEmbeddedOneManifold.not_cusp
    {C : Set ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4))} (hC : IsEmbeddedOneManifold C)
    {p : ↥(⊤ : TopologicalSpace.Opens (EuclideanHalfSpace 4))} (hp : p ∈ C) {k : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hkp : k (p.1.val 0) ≠ 0)
    (h : ∀ x ∈ C, x.1.val 1 ^ 2 = (x.1.val 0 - p.1.val 0) ^ 3 * k (x.1.val 0) ∧
      x.1.val 2 = 0 ∧ x.1.val 3 = 0) : False := by
  obtain ⟨a, s, hs, ha, ⟨j, hj⟩, hap, hm, -⟩ := hC.exists_curve hp
  have hps := (hap s hs).2 rfl
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, (a t).1.val 0 - p.1.val 0 = 0 ↔ t = s := fun t ht => by
    refine ⟨fun h' => (hap t ht).1 (Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))),
      fun h' => by simp [h', hps]⟩
    obtain ⟨h1, h2, h3⟩ := h _ (hm ht)
    obtain ⟨p1, p2, p3⟩ := h _ hp
    fin_cases i
    · exact sub_eq_zero.1 h'
    · exact (by simpa [h'] using h1 : (a t).1.val 1 = 0).trans
        (by simpa using p1 : p.1.val 1 = 0).symm
    · exact h2.trans p2.symm
    · exact h3.trans p3.symm
  obtain ⟨h0, h1⟩ := derivWithin_eq_zero_of_sq_eq_cube ((ha 0).sub contDiffOn_const) (ha 1)
    (hk.comp_contDiffOn (ha 0)) (fun t ht => (h _ (hm ht)).1) hs hz (by simpa [hps])
  refine hj ?_
  fin_cases j
  · simpa [derivWithin_sub_const] using h0
  · exact h1
  · exact (derivWithin_congr (fun t ht => (h _ (hm ht)).2.1) (h _ (hm hs)).2.1).trans
      (congrFun (derivWithin_fun_const ..) s)
  · exact (derivWithin_congr (fun t ht => (h _ (hm ht)).2.2) (h _ (hm hs)).2.2).trans
      (congrFun (derivWithin_fun_const ..) s)

end FloerAnalysis
