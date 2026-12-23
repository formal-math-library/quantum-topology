/-
Two paths of a half plane with interleaved ends meet.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Order.ProjIcc

/-!
# Paths of a half plane with interleaved ends meet

Two paths in the half plane `re ≥ 0` whose ends lie on the imaginary axis and alternate there have
a common point. Otherwise their difference would have a logarithm on the square of times, and
along the boundary of the square this logarithm would grow by `2πi`, since on each side of the
square the difference stays in a half plane.

## Main results

* `Aarhus.Closure.exists_eq_of_interleaved`
-/

noncomputable section

open Complex Set
open scoped Real Topology

namespace Aarhus.Closure

/-- Two continuous logarithms of one path that agree at one time agree. -/
theorem eq_of_exp_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {f g : A → ℂ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ a, exp (f a) = exp (g a)) (a₀ : A)
    (h₀ : f a₀ = g a₀) : f = g :=
  isCoveringMap_exp.eq_of_comp_eq hf hg (funext fun a => Subtype.ext (h a)) a₀ h₀

/-- Between two times, a logarithm of a path whose multiple by `κ` stays in the slit plane changes
as the principal logarithm of that multiple. -/
private theorem sub_eq_log_sub {G γ : ℝ → ℂ} (hG : Continuous G) (hγ : Continuous γ)
    (he : ∀ t, exp (G t) = γ t) {κ : ℂ} (hκ : κ ≠ 0) (hs : ∀ t, κ * γ t ∈ slitPlane) (a b : ℝ) :
    G b - G a = log (κ * γ b) - log (κ * γ a) := by
  have h := eq_of_exp_eq (f := G) (g := fun t => log (κ * γ t) + (G a - log (κ * γ a))) hG
    (((continuous_const.mul hγ).clog hs).add continuous_const) (fun t => by
      rw [exp_add, exp_sub, exp_log (slitPlane_ne_zero (hs t)),
        exp_log (slitPlane_ne_zero (hs a)), he, he]
      field_simp [hκ, slitPlane_ne_zero (hs a), show γ a ≠ 0 from he a ▸ exp_ne_zero _]) a (by ring)
  linear_combination congrFun h b

/-- A non-zero number with real part at least zero is in the slit plane. -/
private theorem mem_slitPlane_of_re_nonneg {z : ℂ} (h : 0 ≤ z.re) (h0 : z ≠ 0) : z ∈ slitPlane := by
  rcases h.lt_or_eq with h | h
  · exact .inl h
  · exact .inr fun e => h0 (Complex.ext h.symm e)

/-- The argument of a number on the upper imaginary axis. -/
private theorem arg_of_re_zero_of_im_pos {z : ℂ} (h : z.re = 0) (h' : 0 < z.im) : arg z = π / 2 :=
  arg_eq_pi_div_two_iff.2 ⟨h, h'⟩

/-- The argument of a number on the lower imaginary axis. -/
private theorem arg_of_re_zero_of_im_neg {z : ℂ} (h : z.re = 0) (h' : z.im < 0) : arg z = -(π / 2) :=
  arg_eq_neg_pi_div_two_iff.2 ⟨h, h'⟩

/-- Paths in the half plane with alternating ends on its edge meet. -/
theorem exists_eq_of_interleaved {u v : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hu' : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (u s).re)
    (hv' : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (v t).re) (hu₀ : (u 0).re = 0) (hu₁ : (u 1).re = 0)
    (hv₀ : (v 0).re = 0) (hv₁ : (v 1).re = 0) (hac : (u 0).im < (v 0).im)
    (hcb : (v 0).im < (u 1).im) (hbd : (u 1).im < (v 1).im) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, u s = v t := by
  by_contra hne
  push Not at hne
  set p : ℝ → ℝ := fun r => (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) with hp
  have hpm : ∀ r, p r ∈ Icc (0 : ℝ) 1 := fun r => (projIcc (0 : ℝ) 1 zero_le_one r).2
  have hpc : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hp0 : p 0 = 0 := by simp [hp]
  have hp1 : p 1 = 1 := by simp [hp]
  set U : ℝ → ℂ := fun r => u (p r) with hU
  set V : ℝ → ℂ := fun r => v (p r) with hV
  have hUc : Continuous U := hu.comp_continuous hpc hpm
  have hVc : Continuous V := hv.comp_continuous hpc hpm
  have h0 : ∀ q : ℝ × ℝ, U q.1 - V q.2 ≠ 0 := fun q =>
    sub_ne_zero.2 (hne _ (hpm _) _ (hpm _))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun q : ℝ × ℝ => ⟨U q.1 - V q.2, h0 q⟩,
      ((hUc.comp continuous_fst).sub (hVc.comp continuous_snd)).subtype_mk _⟩ : C(ℝ × ℝ, _))
    (0, 0) (log (U 0 - V 0)) (Subtype.ext (exp_log (h0 (0, 0))))
  have he : ∀ q, exp (L q) = U q.1 - V q.2 := fun q => congrArg Subtype.val (congrFun hL q)
  have hre : ∀ r, 0 ≤ (U r).re ∧ 0 ≤ (V r).re := fun r => ⟨hu' _ (hpm r), hv' _ (hpm r)⟩
  have hU0 : U 0 = u 0 := by simp [hU, hp0]
  have hU1 : U 1 = u 1 := by simp [hU, hp1]
  have hV0 : V 0 = v 0 := by simp [hV, hp0]
  have hV1 : V 1 = v 1 := by simp [hV, hp1]
  -- the four sides
  have side : ∀ (γ : ℝ → ℝ × ℝ), Continuous γ → ∀ κ : ℂ, κ ≠ 0 →
      (∀ r, 0 ≤ (κ * (U (γ r).1 - V (γ r).2)).re) → ∀ a b : ℝ, (L (γ b) - L (γ a)).im =
        arg (κ * (U (γ b).1 - V (γ b).2)) - arg (κ * (U (γ a).1 - V (γ a).2)) :=
    fun γ hγ κ hκ hr a b => by
    have h := sub_eq_log_sub (G := fun r => L (γ r)) (γ := fun r => U (γ r).1 - V (γ r).2)
      (L.continuous.comp hγ)
      ((hUc.comp (continuous_fst.comp hγ)).sub (hVc.comp (continuous_snd.comp hγ)))
      (fun r => he _) hκ
      (fun r => mem_slitPlane_of_re_nonneg (hr r) (mul_ne_zero hκ (h0 _))) a b
    rw [h, sub_im, log_im, log_im]
  have e₁ := side (fun r => (r, 0)) (by fun_prop) 1 one_ne_zero
    (fun r => by simp [hV0, hv₀, (hre r).1]) 0 1
  have e₂ := side (fun r => (1, r)) (by fun_prop) (-1) (by norm_num)
    (fun r => by simp [hU1, hu₁, (hre r).2]) 0 1
  have e₃ := side (fun r => (r, 1)) (by fun_prop) 1 one_ne_zero
    (fun r => by simp [hV1, hv₁, (hre r).1]) 1 0
  have e₄ := side (fun r => (0, r)) (by fun_prop) (-1) (by norm_num)
    (fun r => by simp [hU0, hu₀, (hre r).2]) 1 0
  simp only [hU0, hU1, hV0, hV1] at e₁ e₂ e₃ e₄
  rw [arg_of_re_zero_of_im_pos (by simp [hu₁, hv₀]) (by simpa using hcb),
    arg_of_re_zero_of_im_neg (by simp [hu₀, hv₀]) (by simpa using hac)] at e₁
  rw [arg_of_re_zero_of_im_pos (by simp [hu₁, hv₁]) (by simpa using hbd),
    arg_of_re_zero_of_im_neg (by simp [hu₁, hv₀]) (by simpa using hcb)] at e₂
  rw [arg_of_re_zero_of_im_neg (by simp [hu₀, hv₁]) (by simpa using hac.trans (hcb.trans hbd)),
    arg_of_re_zero_of_im_neg (by simp [hu₁, hv₁]) (by simpa using hbd)] at e₃
  rw [arg_of_re_zero_of_im_pos (by simp [hu₀, hv₀]) (by simpa using hac),
    arg_of_re_zero_of_im_pos (by simp [hu₀, hv₁])
      (by simpa using hac.trans (hcb.trans hbd))] at e₄
  simp only [sub_im] at e₁ e₂ e₃ e₄
  linarith [Real.pi_pos]

end Aarhus.Closure

end
