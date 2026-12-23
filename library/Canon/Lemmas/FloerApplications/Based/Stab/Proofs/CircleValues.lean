/-
Lemmas only: values of paths along closed curves.
-/
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.FreeLoops
import Canon.Lemmas.FloerAnalysis.CLS.PathPotential
import Canon.Lemmas.Topology.CircleDegree

/-!
# Values along a closed curve

The value of the path along a closed curve between two angles depends on them up to whole turns
in common, adds up along the curve, and between angles that differ by whole turns is a power of
the value of one turn.

## Main results

* `FarFloer.Based.OneCircle.curveValue_add_turns`: whole turns.
* `FarFloer.Based.OneCircle.turnValue_eq_conj`: a turn from another angle.
* `FarFloer.Based.OneCircle.turnHom_turnValue`: the turns of a map to the circle along the curve.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology FloerAnalysis
open scoped Real unitInterval

noncomputable section

namespace FarFloer.Based.OneCircle

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (p : X)
  {c : Circle → X} (hc : Continuous c)

/-- The value of the path along `c` from the angle `s` to the angle `t`. -/
def curveValue (s t : ℝ) : FundamentalGroup X p :=
  pathValue p (curvePath c hc s t)

/-- The value of one turn from the angle `s`. -/
abbrev turnValue (s : ℝ) : FundamentalGroup X p :=
  curveValue p hc s (s + 2 * π)

/-- Consecutive pieces multiply. -/
theorem curveValue_trans (s t r : ℝ) :
    curveValue p hc s t * curveValue p hc t r = curveValue p hc s r := by
  have hmap : Continuous fun a : ℝ => c (Circle.exp a) := hc.comp Circle.exp.continuous
  have he : ∀ a b, curvePath c hc a b = (Path.segment a b).map hmap := fun a b => by
    refine Path.ext (funext fun v => ?_)
    simp [curvePath, Path.segment_apply, AffineMap.lineMap_apply_module]
  rw [curveValue, curveValue, curveValue, ← pathValue_trans, he, he, he, ← Path.map_trans]
  exact pathValue_homotopic p ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨_, hmap⟩)

/-- A piece of no length has value one. -/
theorem curveValue_self (s : ℝ) : curveValue p hc s s = 1 :=
  mul_eq_left.1 (curveValue_trans p hc s s s)

/-- A piece run back has the inverse value. -/
theorem curveValue_swap (s t : ℝ) : curveValue p hc t s = (curveValue p hc s t)⁻¹ :=
  eq_inv_of_mul_eq_one_right ((curveValue_trans p hc s t s).trans (curveValue_self p hc s))

/-- Whole turns of both ends do not matter. -/
theorem curveValue_shift (s t : ℝ) (k : ℤ) :
    curveValue p hc (s + k * (2 * π)) (t + k * (2 * π)) = curveValue p hc s t :=
  pathValue_congr p _ _ fun r => by
    show c (Circle.exp _) = c (Circle.exp _)
    exact congrArg c (Circle.exp_eq_exp.2 ⟨k, by ring⟩)

/-- **Whole turns.** -/
theorem curveValue_add_turns (s : ℝ) (k : ℤ) :
    curveValue p hc s (s + k * (2 * π)) = turnValue p hc s ^ k := by
  induction k using Int.induction_on with
  | zero => simp [curveValue_self]
  | succ n ih =>
    rw [zpow_add_one, ← ih, turnValue, ← curveValue_shift p hc s (s + 2 * π) n,
      curveValue_trans]
    congr 1
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub_one, ← ih, turnValue, ← curveValue_shift p hc s (s + 2 * π) (-n - 1),
      ← curveValue_swap]
    rw [show s + 2 * π + ((-n - 1 : ℤ) : ℝ) * (2 * π) = s + ((-n : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, curveValue_trans]

/-- **A turn from another angle** is conjugate by the piece between. -/
theorem turnValue_eq_conj (s t : ℝ) :
    turnValue p hc t =
      (curveValue p hc s t)⁻¹ * turnValue p hc s * curveValue p hc s t := by
  have h := curveValue_shift p hc s t 1
  rw [Int.cast_one, one_mul] at h
  rw [← curveValue_swap, turnValue, turnValue, curveValue_trans]
  conv_rhs => rw [← h, curveValue_trans]

/-- A path with continuous angles along `c` has the value between its end angles. -/
theorem pathValue_eq_curveValue {x y : X} (γ : Path x y) (L : ℝ → ℝ)
    (hL : ContinuousOn L (Icc 0 1)) (hγ : ∀ r : I, γ r = c (Circle.exp (L r))) :
    pathValue p γ = curveValue p hc (L 0) (L 1) := by
  let P : Path (L 0) (L 1) :=
    ⟨⟨fun r => L r, hL.comp_continuous continuous_subtype_val fun r => r.2⟩, by simp, by simp⟩
  have hmap : Continuous fun a : ℝ => c (Circle.exp a) := hc.comp Circle.exp.continuous
  rw [pathValue_congr p γ (P.map hmap) fun r => hγ r, curveValue,
    pathValue_congr p (curvePath c hc (L 0) (L 1)) ((Path.segment (L 0) (L 1)).map hmap)
      fun r => by simp [curvePath, Path.segment_apply, AffineMap.lineMap_apply_module]]
  exact pathValue_homotopic p ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨_, hmap⟩)

/-- **The turns of a map to the circle** along one turn of the curve are its degree there. -/
theorem turnHom_turnValue (u : C(X, Circle)) (s : ℝ) :
    turnHom p u (turnValue p hc s) =
      Multiplicative.ofAdd (-(Circle.degree (u.comp ⟨c, hc⟩) : ℝ)) := by
  set γ : Path (c (Circle.exp s)) (c (Circle.exp s)) :=
    (curvePath c hc s (s + 2 * π)).cast rfl (congrArg c (Circle.exp_add_two_pi s).symm)
  have h1 : pathValue p (Path.refl (c (Circle.exp s))) = 1 := by
    rw [← curveValue_self p hc s]
    exact pathValue_congr p _ _ fun r => congrArg c (congrArg Circle.exp (by ring))
  have h2 := turnHom_pathValue_mul p u γ (Path.refl (c (Circle.exp s)))
  rw [h1, mul_one, pathValue_congr p γ (curvePath c hc s (s + 2 * π)) fun _ => rfl] at h2
  refine h2.trans ?_
  obtain ⟨F, hFexp⟩ := Circle.exists_lift (u.comp ⟨c, hc⟩)
  have hF : Continuous (F : ℝ → ℝ) := F.continuous
  rw [Circle.displacement_eq u γ ⟨fun r => F ((1 - (r : ℝ)) * s + r * (s + 2 * π)), by fun_prop⟩
      fun r => hFexp _,
    Circle.displacement_eq u (Path.refl _) (ContinuousMap.const _ (F s)) fun r => hFexp s]
  have h := Circle.lift_add_two_pi hF hFexp s
  congr 2
  simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, sub_self, zero_div, add_zero,
    Icc.coe_zero, Icc.coe_one, sub_zero, one_mul, zero_mul, zero_add]
  rw [h]
  field_simp
  ring

end FarFloer.Based.OneCircle

end
