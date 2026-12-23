/-
The nearby fibres of a non-constant holomorphic function of one variable.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Order
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Nearby fibres of a holomorphic function

Near a point `z₀` where it is not locally constant a holomorphic function is the `n`th power of a
coordinate, up to an additive constant: there are arbitrarily small neighbourhoods in which every
value near `f z₀`, other than `f z₀`, is taken exactly `n` times, each time with non-zero
derivative, and `f z₀` only at `z₀`.

## Main results

* `HolomorphicLocalFibres.exists_coordinate_pow`
* `HolomorphicLocalFibres.exists_fibres`
-/

noncomputable section

open Complex Set Metric Filter Topology

namespace HolomorphicLocalFibres

/-- A holomorphic function with non-zero derivative at a point is injective near it. -/
theorem exists_injOn_of_deriv_ne_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hd : deriv f z ≠ 0) : ∃ U ∈ 𝓝 z, InjOn f U := by
  have h := hf.hasStrictDerivAt
  refine ⟨_, (h.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph f |>.open_source.mem_nhds
    (h.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source, ?_⟩
  have := ((h.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph f).injOn
  rwa [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at this

/-- A coordinate in which the increment of a holomorphic function is a power. -/
theorem exists_coordinate_pow {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hne : ¬ ∀ᶠ z in 𝓝 z₀, f z = f z₀) :
    ∃ (n : ℕ) (φ : ℂ → ℂ), 0 < n ∧ AnalyticAt ℂ φ z₀ ∧ φ z₀ = 0 ∧ deriv φ z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, f z = f z₀ + φ z ^ n := by
  have hG : AnalyticAt ℂ (fun z => f z - f z₀) z₀ := hf.sub analyticAt_const
  have htop : analyticOrderAt (fun z => f z - f z₀) z₀ ≠ ⊤ := fun h => hne <| by
    filter_upwards [analyticOrderAt_eq_top.1 h] with z hz
    exact sub_eq_zero.1 hz
  obtain ⟨g, hg, hg0, hfg⟩ := hG.analyticOrderAt_ne_top.1 htop
  set n := analyticOrderNatAt (fun z => f z - f z₀) z₀
  have hn : n ≠ 0 := fun h => hg0 <| by
    have := hfg.self_of_nhds
    simp only [sub_self, h, pow_zero, one_smul] at this
    exact this.symm
  set c := g z₀
  -- the root of `g` which is `c ^ (1 / n)` at the point
  let h : ℂ → ℂ := fun z => c ^ (1 / n : ℂ) * (g z / c) ^ (1 / n : ℂ)
  have hh : AnalyticAt ℂ h z₀ := by
    refine analyticAt_const.mul ((hg.div analyticAt_const hg0).cpow analyticAt_const ?_)
    show g z₀ / c ∈ slitPlane
    rw [div_self hg0]
    exact one_mem_slitPlane
  have hpow : ∀ z, h z ^ n = g z := fun z => by
    simp only [h, mul_pow]
    rw [← cpow_nat_mul, ← cpow_nat_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 hn), cpow_one,
      cpow_one, mul_div_cancel₀ _ hg0]
  refine ⟨n, fun z => (z - z₀) * h z, Nat.pos_of_ne_zero hn,
    (analyticAt_id.sub analyticAt_const).mul hh, by simp, ?_, ?_⟩
  · have : HasDerivAt (fun z => (z - z₀) * h z) (h z₀) z₀ := by
      simpa using ((hasDerivAt_id z₀).sub_const z₀).fun_mul hh.differentiableAt.hasDerivAt
    rw [this.deriv]
    intro h0
    have := hpow z₀
    rw [h0, zero_pow hn] at this
    exact hg0 this.symm
  · filter_upwards [hfg] with z hz
    rw [mul_pow, hpow, ← smul_eq_mul, ← hz]
    ring

/-- The fibres of a non-constant holomorphic function near a point. -/
theorem exists_fibres {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hne : ¬ ∀ᶠ z in 𝓝 z₀, f z = f z₀) :
    ∃ n : ℕ, 0 < n ∧ ∀ N ∈ 𝓝 z₀, ∃ U ⊆ N, IsOpen U ∧ z₀ ∈ U ∧
      (∀ z ∈ U, f z = f z₀ → z = z₀) ∧ (n = 1 → InjOn f U) ∧
      ∀ᶠ w in 𝓝 (f z₀), w ≠ f z₀ →
        {z ∈ U | f z = w}.ncard = n ∧ ∀ z ∈ U, f z = w → AnalyticAt ℂ f z ∧ deriv f z ≠ 0 := by
  obtain ⟨n, φ, hn, hφ, hφ0, hdφ, hfφ⟩ := exists_coordinate_pow hf hne
  have hs := hφ.hasStrictDerivAt.hasStrictFDerivAt_equiv hdφ
  set e := hs.toOpenPartialHomeomorph φ
  have he : (e : ℂ → ℂ) = φ := hs.toOpenPartialHomeomorph_coe
  refine ⟨n, hn, fun N hN => ?_⟩
  obtain ⟨W, hWsub, hWo, hW⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (inter_mem
    (e.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source)
    (hfφ.and (hφ.eventually_analyticAt.and
      (hφ.deriv.continuousAt.eventually_ne hdφ)))))
  have hW' : IsOpen (e '' W) := e.isOpen_image_of_subset_source hWo fun z hz => (hWsub hz).2.1
  have h0 : (0 : ℂ) ∈ e '' W := ⟨z₀, hW, by rw [he, hφ0]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW' 0 h0
  have hinjW : InjOn φ W := by
    rw [← he]
    exact e.injOn.mono fun z hz => (hWsub hz).2.1
  refine ⟨W ∩ φ ⁻¹' ball 0 ε, fun z hz => (hWsub hz.1).1,
    (ContinuousOn.isOpen_inter_preimage
      (fun z hz => (hWsub hz).2.2.2.1.continuousAt.continuousWithinAt) hWo isOpen_ball),
    ⟨hW, by simp [hφ0, hε]⟩, fun z hz h => ?_, fun h1 z hz z' hz' h => ?_, ?_⟩
  · have h2 := (hWsub hz.1).2.2.1
    rw [h, left_eq_add, pow_eq_zero_iff hn.ne'] at h2
    exact hinjW hz.1 hW (h2.trans hφ0.symm)
  · have h2 := (hWsub hz.1).2.2.1
    have h3 := (hWsub hz'.1).2.2.1
    rw [h1, pow_one] at h2 h3
    exact hinjW hz.1 hz'.1 (add_left_cancel (h2.symm.trans (h.trans h3)))
  · have hlim : ∀ᶠ w in 𝓝 (f z₀), ‖w - f z₀‖ < ε ^ n := by
      filter_upwards [ball_mem_nhds (f z₀) (pow_pos hε n)] with w hw
      exact mem_ball_iff_norm.1 hw
    filter_upwards [hlim] with w hw hwne
    set a := w - f z₀ with ha
    have ha0 : a ≠ 0 := sub_ne_zero.2 hwne
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, isPrimitiveRoot_exp n hn.ne'⟩
    obtain ⟨r, hr⟩ : ∃ r : ℂ, r ^ n = a := ⟨_, cpow_nat_inv_pow a hn.ne'⟩
    -- the preimages correspond to the roots of the increment
    have hroots : φ '' {z ∈ W ∩ φ ⁻¹' ball 0 ε | f z = w} =
        ↑(Polynomial.nthRoots n a).toFinset := by
      ext u
      simp only [mem_image, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
      constructor
      · rintro ⟨z, ⟨hz, rfl⟩, rfl⟩
        have h2 := (hWsub hz.1).2.2.1
        rw [ha, h2]
        ring
      · intro hu
        have hun : ‖u‖ < ε := by
          refine lt_of_pow_lt_pow_left₀ n hε.le ?_
          rw [← norm_pow, hu]
          exact hw
        obtain ⟨z, hz, hzu⟩ := hball (mem_ball_zero_iff.2 hun)
        rw [he] at hzu
        refine ⟨z, ⟨⟨hz, by simp [hzu, hun]⟩, ?_⟩, hzu⟩
        rw [(hWsub hz).2.2.1, hzu, hu, ha]
        ring
    refine ⟨?_, fun z hz hzw => ?_⟩
    · rw [← Set.InjOn.ncard_image (hinjW.mono fun z hz => hz.1.1), hroots, ncard_coe_finset,
        Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup ha0), hζ.card_nthRoots,
        if_pos ⟨r, hr⟩]
    · obtain ⟨-, -, h2, h3, h4⟩ := hWsub hz.1
      have hev : f =ᶠ[𝓝 z] fun x => f z₀ + φ x ^ n := by
        filter_upwards [hWo.mem_nhds hz.1] with x hx
        exact (hWsub hx).2.2.1
      refine ⟨(analyticAt_const.add (h3.pow n)).congr hev.symm, ?_⟩
      rw [hev.deriv_eq, ((h3.differentiableAt.hasDerivAt.fun_pow n).const_add (f z₀)).deriv]
      have hu : φ z ≠ 0 := fun h => hwne <| by
        rw [← hzw, h2, h, zero_pow hn.ne', add_zero]
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hn.ne') (pow_ne_zero _ hu)) h4

end HolomorphicLocalFibres
