/-
Smooth extension of maps with bounded derivatives over the side of a ball in a product.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ExtendFrom

/-!
# Extension over the side of a ball

A smooth map on a convex open set all of whose derivatives are bounded extends smoothly to the
closure.  A ball of a product `X × ℂ` is a product of balls, and near a point of its side, over the
boundary circle of the second factor, Seeley's theorem extends the map to a neighbourhood.

## Main results

* `SeeleyExtension.exists_contDiffOn_closure_of_bounded`: extension to the closure of a convex
  open set.
* `SeeleyExtension.exists_contDiffOn_extension_ball`: extension over the side of a ball.
-/

open Set Filter Metric Topology
open scoped ContDiff

universe u

namespace SeeleyExtension

section Closure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {U : Set E} {f : E → F}

/-- A differentiable map on a convex open set with bounded derivative has a limit at each point of
the closure. -/
theorem exists_tendsto_of_norm_fderiv_le (hconv : Convex ℝ U) {C : ℝ}
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (hb : ∀ x ∈ U, ‖fderiv ℝ f x‖ ≤ C) {x : E}
    (hx : x ∈ closure U) : ∃ y, Tendsto f (𝓝[U] x) (𝓝 y) := by
  have hne : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hlip : LipschitzOnWith C.toNNReal f U :=
    hconv.lipschitzOnWith_of_nnnorm_fderiv_le hf fun y hy =>
      (norm_toNNReal (a := fderiv ℝ f y)).symm.trans_le (Real.toNNReal_mono (hb y hy))
  exact CompleteSpace.complete ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
    hlip.uniformContinuousOn (le_principal_iff.2 self_mem_nhdsWithin))

/-- **Extension to the closure.**  A smooth map on a convex open set all of whose derivatives are
bounded there is the restriction of a map that is smooth on the closure. -/
theorem exists_contDiffOn_closure_of_bounded (hU : IsOpen U) (hconv : Convex ℝ U)
    (hf : ContDiffOn ℝ ∞ f U) (hb : ∀ n, ∃ C, ∀ x ∈ U, ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g (closure U) ∧ EqOn g f U := by
  have hd : ∀ n, ∀ x ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x := fun n x hx =>
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top _)
  set p : E → FormalMultilinearSeries ℝ E F := fun x n => extendFrom U (iteratedFDeriv ℝ n f) x
  have hcont : ∀ n, ContinuousOn (fun x => p x n) (closure U) := fun n => by
    obtain ⟨C, hC⟩ := hb (n + 1)
    exact continuousOn_extendFrom Subset.rfl fun _ hx => exists_tendsto_of_norm_fderiv_le hconv
      (hd n) (fun y hy => norm_fderiv_iteratedFDeriv.trans_le (hC y hy)) hx
  have hpeq : ∀ n, EqOn (fun x => p x n) (iteratedFDeriv ℝ n f) U := fun n x hx =>
    extendFrom_eq (subset_closure hx) (hd n x hx).continuousAt.continuousWithinAt
  have hder : ∀ n, ∀ x ∈ closure U,
      HasFDerivWithinAt (fun y => p y n) (p x (n + 1)).curryLeft (closure U) x := by
    intro n x hx
    have hat : ∀ y ∈ U, HasFDerivAt (fun z => p z n) (p y (n + 1)).curryLeft y := fun y hy => by
      have h : HasFDerivAt (iteratedFDeriv ℝ n f) (p y (n + 1)).curryLeft y := by
        have h' := (hd n y hy).hasFDerivAt
        rw [fderiv_iteratedFDeriv] at h'
        rw [show p y (n + 1) = _ from hpeq (n + 1) hy]
        exact h'
      exact h.congr_of_eventuallyEq (eventuallyEq_of_mem (hU.mem_nhds hy) (hpeq n))
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hat y hy).differentiableAt.differentiableWithinAt) hconv hU
      (fun y hy => (hcont n y hy).mono subset_closure) ?_
    refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun y hy => (hat y hy).fderiv.symm) ?_
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).continuous
      |>.continuousAt.tendsto.comp ((hcont (n + 1) x hx).mono subset_closure))
  refine ⟨fun x => (p x 0).curry0, ?_, fun x hx => ?_⟩
  · exact HasFTaylorSeriesUpToOn.contDiffOn (f' := p)
      { zero_eq := fun _ _ => rfl
        fderivWithin := fun m _ => hder m
        cont := fun m _ => hcont m }
  · change (p x 0).curry0 = f x
    rw [show p x 0 = _ from hpeq 0 hx]
    rfl

end Closure

variable {X F : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Extension over the side of a ball.**  Let `f` be a smooth map with bounded derivatives on a
ball of `X × ℂ`, the product of a ball and a disc, and `x` a point over the boundary circle of the
disc.  Near `x` the map `f` is the restriction of a smooth map. -/
theorem exists_contDiffOn_extension_ball {f : X × ℂ → F} {c : X × ℂ} {R : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball c R))
    (hb : ∀ n, ∃ C, ∀ x ∈ ball c R, ‖iteratedFDeriv ℝ n f x‖ ≤ C) {x : X × ℂ}
    (h1 : ‖x.1 - c.1‖ < R) (h2 : ‖x.2 - c.2‖ = R) :
    ∃ (g : X × ℂ → F) (O : Set (X × ℂ)), IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ g O ∧
      ∀ y ∈ O, y ∈ ball c R → g y = f y := by
  have hR : 0 < R := (norm_nonneg _).trans_lt h1
  obtain ⟨g₀, hg₀, hgf⟩ :=
    exists_contDiffOn_closure_of_bounded isOpen_ball (convex_ball c R) hf hb
  rw [closure_ball c hR.ne'] at hg₀
  have hd : HasFDerivAt (fun y : X × ℂ => R ^ 2 - ‖y.2 - c.2‖ ^ 2)
      (-(2 • innerSL ℝ (x.2 - c.2)).comp (ContinuousLinearMap.snd ℝ X ℂ)) x :=
    ((hasStrictFDerivAt_norm_sq (x.2 - c.2)).hasFDerivAt.comp x
      (hasFDerivAt_snd.sub_const c.2)).const_sub (R ^ 2)
  obtain ⟨g, O, hO, hxO, hg, hgg⟩ := exists_contDiffOn_extension_of_regular
    (ρ := fun y : X × ℂ => R ^ 2 - ‖y.2 - c.2‖ ^ 2) isOpen_univ (mem_univ x)
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))).contDiffOn
    (v := (0, x.2 - c.2)) (by
      have h : fderiv ℝ (fun y : X × ℂ => R ^ 2 - ‖y.2 - c.2‖ ^ 2) x (0, x.2 - c.2) =
          -(2 • inner ℝ (x.2 - c.2) (x.2 - c.2)) := by
        rw [hd.fderiv]
        rfl
      rw [h, real_inner_self_eq_norm_sq, h2]
      exact neg_ne_zero.2 (smul_ne_zero two_ne_zero (pow_ne_zero 2 hR.ne')))
    (f := g₀) ((isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).mem_nhds h1)
    (hg₀.mono fun y hy => by
      rw [mem_closedBall_iff_norm, Prod.norm_def]
      exact max_le hy.1.le (abs_le_of_sq_le_sq' (sub_nonneg.1 hy.2) hR.le).2)
  refine ⟨g, O, hO, hxO, hg, fun y hy hyb => ?_⟩
  rw [hgg y hy ?_, hgf hyb]
  rw [mem_ball_iff_norm] at hyb
  exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_snd_le (y - c)).trans hyb.le) 2)

end SeeleyExtension
