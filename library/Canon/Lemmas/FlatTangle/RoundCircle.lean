/-
A round circle and the empty picture as flat tangles without end points.
-/
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A circle in the strip

The space of flat `(0, 0)`-tangles holds the empty picture and the pictures made of circles.
This file gives the empty picture and one round circle as points of this space, and shows that a
parametrised flat `(0, 0)`-tangle has no arc.

## Main definitions

* `FlatTangle.emptyTangle`: the empty flat `(0, 0)`-tangle.
* `FlatTangle.roundCircleEmbedding`, `FlatTangle.roundCircle`: the circle of radius `1/4` about
  `(0, 1/2)`, as a parametrised flat tangle with one loop and as a flat tangle.

## Main statements

* `FlatTangleEmbedding.nA_eq_zero`: a parametrised flat `(0, 0)`-tangle has no arc.
-/

open Set Topology
open scoped ContDiff

namespace FlatTangle

/-- There is no marked point when there is no end point. -/
theorem markedPoints_zero_zero : markedPoints 0 0 = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨k, ⟨hk, -⟩ | ⟨hk, -⟩⟩ <;> omega

end FlatTangle

namespace FlatTangleEmbedding

/-- A parametrised flat tangle without end points has no arc: the two ends of an arc are marked
points, and there is none. -/
theorem nA_eq_zero (p : FlatTangleEmbedding 0 0) : p.nA = 0 := by
  by_contra h
  have hx : p.arc ⟨0, Nat.pos_of_ne_zero h⟩ 0 ∈ FlatTangle.markedPoints 0 0 :=
    (p.ends _).2 ⟨_, Or.inl rfl⟩
  rw [FlatTangle.markedPoints_zero_zero] at hx
  exact hx

end FlatTangleEmbedding

namespace FlatTangle

/-- The empty picture, as a parametrised flat `(0, 0)`-tangle with no arc and no loop. -/
noncomputable def emptyEmbedding : FlatTangleEmbedding 0 0 where
  nA := 0
  nL := 0
  arc i := i.elim0
  loop j := j.elim0
  smooth_arc i := i.elim0
  smooth_loop j := j.elim0
  periodic j := j.elim0
  immersion_arc i := i.elim0
  immersion_loop j := j.elim0
  arc_inj i := i.elim0
  loop_inj j := j.elim0
  arc_ne_loop i := i.elim0
  arc_mem i := i.elim0
  loop_mem j := j.elim0
  ends x := by
    rw [markedPoints_zero_zero]
    exact ⟨fun h => h.elim, fun ⟨i, _⟩ => i.elim0⟩
  vertical i := i.elim0

/-- The empty flat `(0, 0)`-tangle. -/
noncomputable def emptyTangle : FlatTangle 0 0 :=
  ⟨emptyEmbedding.image, emptyEmbedding, rfl⟩

/-- The empty flat tangle has no point. -/
theorem carrier_emptyTangle : emptyTangle.carrier = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x (hx | hx)
  · obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact i.elim0
  · obtain ⟨j, -⟩ := mem_iUnion.1 hx
    exact j.elim0

/-- The circle of radius `1/4` about `(0, 1/2)`, run once by `s ↦ (cos (2 π s) / 4,
1/2 + sin (2 π s) / 4)`, as a parametrised flat `(0, 0)`-tangle with no arc and one loop. -/
noncomputable def roundCircleEmbedding : FlatTangleEmbedding 0 0 where
  nA := 0
  nL := 1
  arc i := i.elim0
  loop _ s := (Real.cos (2 * Real.pi * s) / 4, 1 / 2 + Real.sin (2 * Real.pi * s) / 4)
  smooth_arc i := i.elim0
  smooth_loop _ := by fun_prop
  periodic _ s := by
    simp only [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  immersion_arc i := i.elim0
  immersion_loop _ s := by
    have hd : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi)
    have h1 : HasDerivAt (fun s : ℝ => Real.cos (2 * Real.pi * s) / 4)
        (-Real.sin (2 * Real.pi * s) * (2 * Real.pi) / 4) s := hd.cos.div_const 4
    have h2 : HasDerivAt (fun s : ℝ => 1 / 2 + Real.sin (2 * Real.pi * s) / 4)
        (Real.cos (2 * Real.pi * s) * (2 * Real.pi) / 4) s :=
      (hd.sin.div_const 4).const_add (1 / 2)
    rw [h1.deriv, h2.deriv]
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have hp : (0 : ℝ) < 2 * Real.pi := by positivity
    have hs : Real.sin (2 * Real.pi * s) = 0 := by
      have h' : Real.sin (2 * Real.pi * s) * (2 * Real.pi) = 0 := by linarith [hcon.1]
      exact (mul_eq_zero.1 h').resolve_right hp.ne'
    have hc : Real.cos (2 * Real.pi * s) = 0 := by
      have h' : Real.cos (2 * Real.pi * s) * (2 * Real.pi) = 0 := by linarith [hcon.2]
      exact (mul_eq_zero.1 h').resolve_right hp.ne'
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rw [hs, hc] at h
    norm_num at h
  arc_inj i := i.elim0
  loop_inj j j' s s' h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    simp only [Prod.mk.injEq] at h
    have hc : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s') := by linarith [h.1]
    have hs : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s') := by linarith [h.2]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    have h0 : (2 * Real.pi) * (s - s' - k) = 0 := by linear_combination hk
    have h1 := (mul_eq_zero.1 h0).resolve_left (by positivity)
    refine ⟨-k, ?_⟩
    push_cast
    linarith
  arc_ne_loop i := i.elim0
  arc_mem i := i.elim0
  loop_mem _ s := by
    simp only [mem_Ioo]
    constructor <;>
      linarith [Real.neg_one_le_sin (2 * Real.pi * s), Real.sin_le_one (2 * Real.pi * s)]
  ends x := by
    rw [markedPoints_zero_zero]
    exact ⟨fun h => h.elim, fun ⟨i, _⟩ => i.elim0⟩
  vertical i := i.elim0

/-- The round circle, a flat `(0, 0)`-tangle. -/
noncomputable def roundCircle : FlatTangle 0 0 :=
  ⟨roundCircleEmbedding.image, roundCircleEmbedding, rfl⟩

/-- The picture of the round circle is the range of its one loop. -/
theorem carrier_roundCircle : roundCircle.carrier =
    range fun s : ℝ => (Real.cos (2 * Real.pi * s) / 4, 1 / 2 + Real.sin (2 * Real.pi * s) / 4) := by
  refine Subset.antisymm ?_ fun x hx => mem_union_right _ (mem_iUnion.2 ⟨(0 : Fin 1), hx⟩)
  rintro x (hx | hx)
  · obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact i.elim0
  · obtain ⟨_, hx⟩ := mem_iUnion.1 hx
    exact hx

/-- The round circle is the set of the points at distance `1/4` from `(0, 1/2)`. -/
theorem mem_carrier_roundCircle (x : ℝ × ℝ) :
    x ∈ roundCircle.carrier ↔ x.1 ^ 2 + (x.2 - 1 / 2) ^ 2 = 1 / 16 := by
  rw [carrier_roundCircle]
  constructor
  · rintro ⟨s, rfl⟩
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    simp only
    nlinarith [h]
  · intro h
    have h' : (4 * x.1) ^ 2 + (4 * (x.2 - 1 / 2)) ^ 2 = 1 := by nlinarith [h]
    have hz : ‖(⟨4 * x.1, 4 * (x.2 - 1 / 2)⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
      nlinarith [h']
    have hz0 : (⟨4 * x.1, 4 * (x.2 - 1 / 2)⟩ : ℂ) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hz
      exact zero_ne_one hz
    have hc := Complex.cos_arg hz0
    have hs := Complex.sin_arg (⟨4 * x.1, 4 * (x.2 - 1 / 2)⟩ : ℂ)
    rw [hz, div_one] at hc hs
    refine ⟨Complex.arg ⟨4 * x.1, 4 * (x.2 - 1 / 2)⟩ / (2 * Real.pi), ?_⟩
    have hp : (2 * Real.pi) * (Complex.arg ⟨4 * x.1, 4 * (x.2 - 1 / 2)⟩ / (2 * Real.pi)) =
        Complex.arg ⟨4 * x.1, 4 * (x.2 - 1 / 2)⟩ := by
      field_simp
    simp only [hp, hc, hs]
    ext <;> simp

/-- The round circle does not reach the bottom line or the top line of the strip. -/
theorem snd_mem_Ioo_of_mem_roundCircle {x : ℝ × ℝ} (hx : x ∈ roundCircle.carrier) :
    x.2 ∈ Ioo (0 : ℝ) 1 := by
  rw [mem_carrier_roundCircle] at hx
  constructor <;> nlinarith [sq_nonneg x.1, sq_nonneg (x.2 - 1 / 2)]

end FlatTangle
