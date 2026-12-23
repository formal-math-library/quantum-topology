import Canon.Braid.Homological.HalfTwist
import Canon.Braid.Perm
import Mathlib.Topology.Homotopy.Path

/-!
# Configurations of points of the disc and the rotation paths

A braid on `n` strands, as a mapping class of the disc with `n` punctures, is the end of an
isotopy of the disc along which the punctures move.  This file fixes the vocabulary for such
motions: the space of labelled configurations of `n` distinct points of the open unit disc, the
standard configurations (the standard punctures in any order), and the paths of configurations
along which two neighbouring standard punctures exchange their places by half a turn about
their midpoint.

## Main definitions

* `Braid.DiscConf n`: the labelled configurations of `n` distinct points of the open unit disc.
* `Braid.stdConf n α`: the standard punctures, the label `k` at the puncture `α k`.
* `Braid.rotPoint n i b j s`: the place at time `s` of the point that starts at the standard
  puncture `j`, while the punctures `i` and `i + 1` make half a turn about their midpoint,
  counterclockwise if `b` is true and clockwise otherwise.
* `Braid.rotPath n i b α`: the corresponding path of configurations, from `stdConf n α` to
  `stdConf n (BraidGroup.adjSwap n i * α)`.
* `Braid.IsRotWord n α β q`: the homotopy class `q` of paths of configurations is a product of
  classes of rotation paths.
-/

namespace Braid

open Metric

/-- The labelled configurations of `n` distinct points of the open unit disc of the complex
plane, with the topology of pointwise convergence. -/
abbrev DiscConf (n : ℕ) : Type :=
  {Q : Fin n → ℂ // Function.Injective Q ∧ ∀ k, ‖Q k‖ < 1}

/-- The coordinates of the standard punctures increase with the index. -/
theorem standardCoord_strictMono (n : ℕ) : StrictMono (standardCoord n) := by
  intro j k hjk
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h : (j : ℝ) < k := by exact_mod_cast hjk
  rw [standardCoord, standardCoord, div_lt_div_iff_of_pos_right hn]
  linarith

/-- The standard configuration with the labels permuted by `α`: the point with the label `k` is
the standard puncture `p_{α k}`. -/
noncomputable def stdConf (n : ℕ) (α : Equiv.Perm (Fin n)) : DiscConf n :=
  ⟨fun k => (standardCoord n (α k) : ℂ), by
    refine ⟨fun j k hjk => ?_, fun k => ?_⟩
    · have h1 : standardCoord n (α j) = standardCoord n (α k) := Complex.ofReal_injective hjk
      exact α.injective (Fin.val_injective ((standardCoord_strictMono n).injective h1))
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_standardCoord_lt (α k).isLt⟩

/-- The point with the label `k` of a standard configuration. -/
theorem stdConf_apply (n : ℕ) (α : Equiv.Perm (Fin n)) (k : Fin n) :
    (stdConf n α).1 k = (standardCoord n (α k) : ℂ) :=
  rfl

/-- The place at time `s` of the point that starts at the standard puncture `p_j`, while the
punctures `p_i` and `p_{i+1}` turn about their midpoint through the angle `π s`
(counterclockwise) if `b` is true and `-π s` (clockwise) if `b` is false, and the other
punctures rest.  It is the image of `p_j` under the twist about the midpoint with the radius
`2 / (n + 1)` of the half twists and that angle. -/
noncomputable def rotPoint (n : ℕ) (i : Fin (n - 1)) (b : Bool) (j : Fin n) (s : ℝ) : ℂ :=
  DiscTwist.rotate (standardMid n i) (2 / ((n : ℝ) + 1))
    ((bif b then Real.pi else -Real.pi) * s) (standardCoord n j)

/-- A twist of the plane is injective. -/
theorem rotate_injective' (c : ℂ) (ρ a : ℝ) : Function.Injective (DiscTwist.rotate c ρ a) := by
  intro z w h
  have h1 := congrArg (DiscTwist.rotate c ρ (-a)) h
  rwa [DiscTwist.rotate_rotate, DiscTwist.rotate_rotate, neg_add_cancel, DiscTwist.rotate_zero,
    DiscTwist.rotate_zero] at h1

/-- A twist whose disc lies in the closed unit disc maps the open unit disc to itself. -/
theorem norm_rotate_lt {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1) (a : ℝ) {z : ℂ}
    (hz : ‖z‖ < 1) : ‖DiscTwist.rotate c ρ a z‖ < 1 := by
  by_cases h : ρ ≤ ‖z - c‖
  · rwa [DiscTwist.rotate_of_le hρ a h]
  · have h1 : ‖DiscTwist.rotate c ρ a z - c‖ < ρ := by
      rw [DiscTwist.norm_rotate_sub]
      exact not_le.1 h
    have h2 : ‖DiscTwist.rotate c ρ a z‖ ≤ ‖DiscTwist.rotate c ρ a z - c‖ + ‖c‖ := by
      simpa using norm_add_le (DiscTwist.rotate c ρ a z - c) c
    linarith

/-- At the start of a rotation every point is at its standard puncture. -/
theorem rotPoint_zero (n : ℕ) (i : Fin (n - 1)) (b : Bool) (j : Fin n) :
    rotPoint n i b j 0 = (standardCoord n j : ℂ) := by
  rw [rotPoint, mul_zero, DiscTwist.rotate_zero]

/-- At the end of a rotation the punctures `p_i` and `p_{i+1}` have exchanged their places. -/
theorem rotPoint_one (n : ℕ) (i : Fin (n - 1)) (b : Bool) (j : Fin n) :
    rotPoint n i b j 1 = (standardCoord n (BraidGroup.adjSwap n i j) : ℂ) := by
  have ha : Complex.exp ((((bif b then Real.pi else -Real.pi) * 1 : ℝ) : ℂ) * Complex.I) = -1 := by
    cases b
    · simp only [cond_false, mul_one, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
        Complex.exp_pi_mul_I, inv_neg_one]
    · simp only [cond_true, mul_one, Complex.exp_pi_mul_I]
  have hn : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  rw [rotPoint]
  by_cases h1 : (j : ℕ) = i
  · have hj : j = ⟨i.val, by omega⟩ := Fin.ext h1
    rw [hj, BraidGroup.adjSwap, Equiv.swap_apply_left]
    exact rotate_standardCoord_left n i le_rfl ha
  by_cases h2 : (j : ℕ) = i + 1
  · have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h2
    rw [hj, BraidGroup.adjSwap, Equiv.swap_apply_right]
    exact rotate_standardCoord_right n i le_rfl ha
  · have hj1 : j ≠ ⟨i.val, by omega⟩ := fun h => h1 (congrArg Fin.val h)
    have hj2 : j ≠ ⟨i.val + 1, by omega⟩ := fun h => h2 (congrArg Fin.val h)
    rw [BraidGroup.adjSwap, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    exact rotate_standardCoord_of_ne n h1 h2 hn (two_div_le_three_div n) _

/-- The points of a rotation move continuously. -/
theorem continuous_rotPoint (n : ℕ) (i : Fin (n - 1)) (b : Bool) (j : Fin n) :
    Continuous (rotPoint n i b j) := by
  unfold rotPoint
  exact DiscTwist.continuous_rotate_comp _ continuous_const (continuous_const.mul continuous_id)
    continuous_const fun _ => by positivity

/-- The points of a rotation stay distinct. -/
theorem rotPoint_injective (n : ℕ) (i : Fin (n - 1)) (b : Bool) (s : ℝ) :
    Function.Injective fun j => rotPoint n i b j s := by
  intro j k hjk
  have h1 : (standardCoord n j : ℂ) = standardCoord n k := rotate_injective' _ _ _ hjk
  exact Fin.val_injective ((standardCoord_strictMono n).injective (Complex.ofReal_injective h1))

/-- The points of a rotation stay in the open unit disc. -/
theorem norm_rotPoint_lt (n : ℕ) (i : Fin (n - 1)) (b : Bool) (j : Fin n) (s : ℝ) :
    ‖rotPoint n i b j s‖ < 1 := by
  refine norm_rotate_lt (by positivity) (norm_standardMid_add_le i.isLt (two_div_le_three_div n))
    _ ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_standardCoord_lt j.isLt

/-- The rotation path of configurations: starting from the standard configuration with the
labels permuted by `α`, the two points at the punctures `p_i` and `p_{i+1}` exchange their places
by half a turn about their midpoint, counterclockwise if `b` is true and clockwise otherwise, and
the other points rest. -/
noncomputable def rotPath (n : ℕ) (i : Fin (n - 1)) (b : Bool) (α : Equiv.Perm (Fin n)) :
    Path (stdConf n α) (stdConf n (BraidGroup.adjSwap n i * α)) where
  toFun s := ⟨fun k => rotPoint n i b (α k) s,
    fun j k hjk => α.injective (rotPoint_injective n i b s hjk),
    fun k => norm_rotPoint_lt n i b (α k) s⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun k =>
    (continuous_rotPoint n i b (α k)).comp continuous_subtype_val) _
  source' := Subtype.ext (funext fun k => by
    simp only [Set.Icc.coe_zero, rotPoint_zero, stdConf_apply])
  target' := Subtype.ext (funext fun k => by
    simp only [Set.Icc.coe_one, rotPoint_one, stdConf_apply, Equiv.Perm.mul_apply])

/-- The point with the label `k` at the time `s` of a rotation path. -/
theorem rotPath_apply (n : ℕ) (i : Fin (n - 1)) (b : Bool) (α : Equiv.Perm (Fin n))
    (s : unitInterval) (k : Fin n) : (rotPath n i b α s).1 k = rotPoint n i b (α k) s :=
  rfl

/-- A homotopy class of paths of configurations between standard configurations is a *rotation
word* when it is a product of classes of rotation paths: the class of a constant path is one,
and so is the class of a rotation path followed by a rotation word. -/
inductive IsRotWord (n : ℕ) :
    ∀ α β : Equiv.Perm (Fin n), Path.Homotopic.Quotient (stdConf n α) (stdConf n β) → Prop
  | refl (α : Equiv.Perm (Fin n)) : IsRotWord n α α (Path.Homotopic.Quotient.refl _)
  | cons (α β : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (b : Bool)
      (q : Path.Homotopic.Quotient (stdConf n (BraidGroup.adjSwap n i * α)) (stdConf n β)) :
      IsRotWord n (BraidGroup.adjSwap n i * α) β q →
      IsRotWord n α β ((Path.Homotopic.Quotient.mk (rotPath n i b α)).trans q)

end Braid
