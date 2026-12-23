/-
Analytic continuation along a path: uniqueness, and the branches of the logarithm.
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.UnitInterval

/-!
# Analytic continuation along a path

A family `g` of functions continues a germ along a path `γ` when `g t` is analytic at `γ t` and
the germs of `g s` and `g t` agree at `γ s` for `s` near `t`.

* `Complex.continuation_unique`: two continuations with the same first germ have the same germs.
* `Complex.logAlong`: the logarithm of `1 + z` along a path, from its values `L t` on the path.
-/

open Filter

open scoped Topology unitInterval

namespace Complex

/-- Two continuations along a path with the same germ at the start agree along the path. -/
theorem continuation_unique {γ : C(I, ℂ)} {g h : I → ℂ → ℂ}
    (hg : ∀ t, AnalyticAt ℂ (g t) (γ t)) (hh : ∀ t, AnalyticAt ℂ (h t) (γ t))
    (hg' : ∀ t, ∀ᶠ s in 𝓝 t, g s =ᶠ[𝓝 (γ s)] g t) (hh' : ∀ t, ∀ᶠ s in 𝓝 t, h s =ᶠ[𝓝 (γ s)] h t)
    (h0 : g 0 =ᶠ[𝓝 (γ 0)] h 0) (t : I) : g t =ᶠ[𝓝 (γ t)] h t := by
  have hopen : IsOpen {t : I | g t =ᶠ[𝓝 (γ t)] h t} := isOpen_iff_mem_nhds.mpr fun t ht => by
    filter_upwards [hg' t, hh' t, γ.continuous.continuousAt.eventually
      (eventually_eventually_nhds.mpr ht)] with s h1 h2 h3
    exact (h1.trans h3).trans h2.symm
  have hclosed : IsClosed {t : I | g t =ᶠ[𝓝 (γ t)] h t} := isOpen_compl_iff.mp <|
    isOpen_iff_mem_nhds.mpr fun t ht => by
      have hne := ((hg t).eventually_eq_or_eventually_ne (hh t)).resolve_left ht
      filter_upwards [hg' t, hh' t, γ.continuous.continuousAt.eventually
        (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hne))] with s h1 h2 h3 h4
      have h5 : ∀ᶠ z in 𝓝 (γ s), z = γ t := by
        filter_upwards [h1.symm.trans (h4.trans h2), h3] with z hz hz'
        exact not_not.mp fun h => hz' h hz
      have h6 : ∀ᶠ z in 𝓝[≠] (γ s), False := by
        have e := h5.self_of_nhds
        rw [eventually_nhdsWithin_iff]
        filter_upwards [h5] with z hz hz'
        exact hz' (hz.trans e.symm)
      exact h6.exists.elim fun _ h => h
  exact Set.eq_univ_iff_forall.mp ((isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨0, h0⟩)) t

/-- The logarithm of `1 + z` continued along the path `γ`, with the value `L t` at `γ t`. -/
noncomputable def logAlong (γ L : C(I, ℂ)) (t : I) (z : ℂ) : ℂ :=
  L t + log ((1 + z) / (1 + γ t))

section logAlong

variable {γ L : C(I, ℂ)} (hL : ∀ t, exp (L t) = 1 + γ t)

include hL

theorem one_add_ne_zero_of_exp_eq (t : I) : 1 + γ t ≠ 0 := hL t ▸ exp_ne_zero _

theorem logAlong_self (t : I) : logAlong γ L t (γ t) = L t := by
  rw [logAlong, div_self (one_add_ne_zero_of_exp_eq hL t), log_one, add_zero]

theorem exp_logAlong (t : I) {z : ℂ} (hz : 1 + z ≠ 0) : exp (logAlong γ L t z) = 1 + z := by
  rw [logAlong, exp_add, hL, exp_log (div_ne_zero hz (one_add_ne_zero_of_exp_eq hL t)),
    mul_div_cancel₀ _ (one_add_ne_zero_of_exp_eq hL t)]

theorem analyticAt_logAlong (t : I) : AnalyticAt ℂ (logAlong γ L t) (γ t) :=
  analyticAt_const.add ((analyticAt_const.add analyticAt_id).div_const.clog
    (by simp [div_self (one_add_ne_zero_of_exp_eq hL t)]))

theorem logAlong_eventuallyEq (t : I) :
    ∀ᶠ s in 𝓝 t, logAlong γ L s =ᶠ[𝓝 (γ s)] logAlong γ L t := by
  have hne := one_add_ne_zero_of_exp_eq hL
  have hin : ∀ᶠ s in 𝓝 t, (1 + γ s) / (1 + γ t) ∈ slitPlane :=
    (((continuous_const.add γ.continuous).div_const _).tendsto t).eventually_mem
      (isOpen_slitPlane.mem_nhds (by simp [div_self (hne t)]))
  have hsmall : ∀ᶠ s in 𝓝 t, ‖logAlong γ L t (γ s) - L s‖ < 1 := by
    have hc : ContinuousAt (fun s => logAlong γ L t (γ s) - L s) t :=
      ((analyticAt_logAlong hL t).continuousAt.comp (f := γ) γ.continuous.continuousAt).sub
        L.continuous.continuousAt
    exact hc.norm.eventually_lt continuousAt_const (by simp [logAlong_self hL])
  filter_upwards [hin, hsmall] with s hs hs1
  have hat : AnalyticAt ℂ (logAlong γ L t) (γ s) :=
    analyticAt_const.add ((analyticAt_const.add analyticAt_id).div_const.clog hs)
  have hd := (hat.continuousAt.sub (analyticAt_logAlong hL s).continuousAt).norm.eventually_lt
    (continuousAt_const (y := (1 : ℝ))) (by simpa [logAlong_self hL] using hs1)
  have hz1 : ∀ᶠ z in 𝓝 (γ s), 1 + z ≠ 0 :=
    (continuousAt_const.add continuousAt_id).eventually_ne (hne s)
  filter_upwards [hd, hz1] with z hz hz'
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp
    ((exp_logAlong hL s hz').trans (exp_logAlong hL t hz').symm)
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using hn
  · exfalso
    simp only [Pi.sub_apply] at hz
    rw [norm_sub_rev, hn, add_sub_cancel_left] at hz
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    simp [abs_of_pos Real.pi_pos, norm_intCast] at hz
    nlinarith [Real.two_le_pi]

end logAlong

end Complex
