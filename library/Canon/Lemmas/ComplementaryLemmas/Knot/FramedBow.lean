/-
A diameter of the unit ball bent in a plane, which leaves the sphere in another direction than the
diameter, for the tests and counter-proofs about local moves.
-/
import Canon.Lemmas.Knot.FramedTangleExamples

/-!
# The framed bow

The rotation of the point `x` about the third axis by the angle `1 - ‖x‖²` is a diffeomorphism of
the unit ball that fixes every point of the sphere, but its derivative there is not the identity.
It bends the first diameter of the unit ball in the plane of the first two coordinates into a
curve with the same ends that leaves the sphere in another direction.

* `ComplementaryLemmas.FramedBow.bow`: this curve.
* `ComplementaryLemmas.FramedBow.framedBow`: the curve as a framed tangle, framed by the third coordinate
  vector.
* `ComplementaryLemmas.FramedBow.upAxis`: the first diameter, framed by the third coordinate vector.
-/

open Set Metric
open scoped ContDiff

namespace ComplementaryLemmas.FramedBow

open Knot Knot.BallCurve Knot.FramedExample

/-- The angle of the rotation that bends the diameter, as a function of the square of the distance
from the origin. -/
def bendProfile (s : ℝ) : ℝ := 1 - s

/-- The angle of the rotation is a smooth function. -/
theorem contDiff_bendProfile : ContDiff ℝ ∞ bendProfile :=
  contDiff_const.sub contDiff_id

/-- The first diameter of the unit ball, bent by the rotation about the third axis by the angle
`1 - ‖x‖²` at the point `x`. -/
noncomputable def bow (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spin bendProfile (chord 0 1 (vec 1 0 0) t, 1)

/-- The bow in coordinates. -/
theorem bow_eq_vec (t : ℝ) :
    bow t = vec ((2 * t - 1) * Real.cos (1 - (2 * t - 1) ^ 2))
      ((2 * t - 1) * Real.sin (1 - (2 * t - 1) ^ 2)) 0 := by
  rw [bow, spin, vec_eq_iff]
  simp only [chord_zero_one_vec, norm_sq_vec, vec_apply_zero, vec_apply_one, vec_apply_two,
    bendProfile]
  refine ⟨?_, ?_, by ring⟩
  · ring_nf
  · ring_nf

/-- The velocity of the bow. -/
theorem deriv_bow (t : ℝ) : deriv bow t = vec
    (2 * Real.cos (1 - (2 * t - 1) ^ 2) + 4 * (2 * t - 1) ^ 2 * Real.sin (1 - (2 * t - 1) ^ 2))
    (2 * Real.sin (1 - (2 * t - 1) ^ 2) - 4 * (2 * t - 1) ^ 2 * Real.cos (1 - (2 * t - 1) ^ 2))
    0 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  have h2 : HasDerivAt (fun t : ℝ => 1 - (2 * t - 1) ^ 2) (-(4 * (2 * t - 1))) t := by
    have h := (h1.pow 2).const_sub 1
    refine h.congr_deriv ?_
    simp
    ring
  have h3 := hasDerivAt_vec (h1.mul h2.cos) (h1.mul h2.sin) (hasDerivAt_const t (0 : ℝ))
  rw [show bow = fun t => vec ((2 * t - 1) * Real.cos (1 - (2 * t - 1) ^ 2))
    ((2 * t - 1) * Real.sin (1 - (2 * t - 1) ^ 2)) 0 from funext bow_eq_vec]
  refine h3.deriv.trans ?_
  rw [vec_eq_iff]
  exact ⟨by ring, by ring, rfl⟩

/-- The bow starts where the diameter starts. -/
theorem bow_zero : bow 0 = vec (-1) 0 0 := by
  rw [bow_eq_vec, vec_eq_iff]
  norm_num

/-- The bow ends where the diameter ends. -/
theorem bow_one : bow 1 = vec 1 0 0 := by
  rw [bow_eq_vec, vec_eq_iff]
  norm_num

/-- At its start the bow leaves the sphere in another direction than the diameter. -/
theorem deriv_bow_zero : deriv bow 0 = vec 2 (-4) 0 := by
  rw [deriv_bow, vec_eq_iff]
  norm_num

/-- At its end the bow meets the sphere in another direction than the diameter. -/
theorem deriv_bow_one : deriv bow 1 = vec 2 (-4) 0 := by
  rw [deriv_bow, vec_eq_iff]
  norm_num

/-- The bow is an immersion. -/
theorem deriv_bow_ne_zero (t : ℝ) : deriv bow t ≠ 0 := by
  rw [deriv_bow, ← vec_zero, Ne, vec_eq_iff]
  rintro ⟨h1, h2, -⟩
  have h := Real.sin_sq_add_cos_sq (1 - (2 * t - 1) ^ 2)
  have h3 : (2 : ℝ) * (Real.sin (1 - (2 * t - 1) ^ 2) ^ 2 +
      Real.cos (1 - (2 * t - 1) ^ 2) ^ 2) = 0 := by
    linear_combination Real.cos (1 - (2 * t - 1) ^ 2) * h1 +
      Real.sin (1 - (2 * t - 1) ^ 2) * h2
  rw [h] at h3
  norm_num at h3

/-- The bow is injective. -/
theorem bow_injective : Function.Injective bow := by
  intro t t' h
  have h1 : chord 0 1 (vec 1 0 0) t = chord 0 1 (vec 1 0 0) t' := by
    have := congrArg (fun x => spin bendProfile (x, -1)) h
    simpa [bow, spin_neg_spin] using this
  exact chord_injective one_pos norm_vec_one_zero_zero h1

/-- The bow stays at the same distance from the origin as the diameter that it bends. -/
theorem dist_bow (t : ℝ) : dist (bow t) 0 = dist (chord 0 1 (vec 1 0 0) t) 0 := by
  rw [dist_zero_right, dist_zero_right, bow, norm_spin]

/-- The bow, a diameter of the unit ball bent in the plane of the first two coordinates, framed by
the third coordinate vector. -/
noncomputable def framedBow :
    FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 {chord 0 1 (vec 1 0 0) 0}
      {chord 0 1 (vec 1 0 0) 1} where
  arcs := 1
  circles := 0
  arc := fun _ => bow
  circle := fun j => j.elim0
  arc_contDiff := fun _ => (contDiff_spin contDiff_bendProfile).comp
    (contDiff_chord.prodMk contDiff_const)
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => deriv_bow_ne_zero t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' t _ t' _ h => ⟨Subsingleton.elim i i', bow_injective h⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_ball := fun _ t ht => by
    rw [mem_ball, dist_bow]
    exact chord_mem_ball one_pos norm_vec_one_zero_zero ht
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun _ => by
    rw [mem_sphere, dist_bow]
    exact chord_zero_mem_sphere one_pos norm_vec_one_zero_zero
  arc_one_mem_sphere := fun _ => by
    rw [mem_sphere, dist_bow]
    exact chord_one_mem_sphere one_pos norm_vec_one_zero_zero
  arc_zero_transverse := fun _ => by
    rw [sub_zero, deriv_bow_zero, bow_zero, inner_vec]
    norm_num
  arc_one_transverse := fun _ => by
    rw [sub_zero, deriv_bow_one, bow_one, inner_vec]
    norm_num
  range_arc_zero := by
    show range (fun _ : Fin 1 => bow 0) = _
    rw [range_const, bow_zero, chord_axis_zero]
  range_arc_one := by
    show range (fun _ : Fin 1 => bow 1) = _
    rw [range_const, bow_one, chord_axis_one]
  arcFrame := fun _ _ => vec 0 0 1
  circleFrame := fun j => j.elim0
  arcFrame_contDiff := fun _ => contDiff_const
  circleFrame_contDiff := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  arcFrame_ne_smul := fun _ t _ a => by
    show vec 0 0 1 ≠ a • deriv bow t
    rw [deriv_bow, smul_vec, Ne, vec_eq_iff]
    norm_num
  circleFrame_ne_smul := fun j => j.elim0

/-- The first diameter of the unit ball, framed by the third coordinate vector. -/
noncomputable abbrev upAxis :
    FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 {chord 0 1 (vec 1 0 0) 0}
      {chord 0 1 (vec 1 0 0) 1} :=
  framedAxis (fun _ => 0) (fun _ => 1) contDiff_const contDiff_const fun _ => Or.inr one_ne_zero

/-- The bow is a trivial tangle: it lies in the equatorial disc. -/
theorem isTrivial_framedBow : framedBow.toBallTangle.IsTrivial :=
  ⟨rfl, fun x => x, ⟨contDiff_id.contDiffOn, fun _ hx => hx, fun x => x, contDiff_id.contDiffOn,
    fun _ hx => hx, fun _ _ => rfl, fun _ _ => rfl⟩, fun p hp => by
    rcases hp with hp | hp
    · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
      show bow t 2 = (0 : EuclideanSpace ℝ (Fin 3)) 2
      rw [bow_eq_vec, vec_apply_two]
      rfl
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0⟩

/-- The rotation that bends the diameter does not move the third coordinate vector at the points
of the equatorial plane. -/
theorem fderiv_bend_vec (x : EuclideanSpace ℝ (Fin 3)) (hx : x 2 = 0) (u : ℝ) :
    fderiv ℝ (fun y => spin bendProfile (y, u)) x (vec 0 0 1) = vec 0 0 1 := by
  have hs : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => spin bendProfile (y, u) :=
    (contDiff_spin contDiff_bendProfile).comp (contDiff_id.prodMk contDiff_const)
  have hc : HasDerivAt (fun h : ℝ => x + h • vec 0 0 1) (vec 0 0 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (vec 0 0 1)).const_add x
  have hd : DifferentiableAt ℝ (fun y => spin bendProfile (y, u)) (x + (0 : ℝ) • vec 0 0 1) :=
    ((hs.differentiable (by simp)).differentiableAt)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  rw [zero_smul, add_zero] at h1
  have hn : ∀ h : ℝ, x + h • vec 0 0 1 = vec (x 0) (x 1) h := by
    intro h
    ext i
    fin_cases i <;> simp [hx]
  have ha : HasDerivAt (fun h : ℝ => u * (1 - (x 0 ^ 2 + x 1 ^ 2 + h ^ 2))) 0 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).pow 2).const_add
      (x 0 ^ 2 + x 1 ^ 2)).const_sub 1).const_mul u
    refine h.congr_deriv ?_
    simp
  have h2 := hasDerivAt_vec ((ha.cos.mul_const (x 0)).sub (ha.sin.mul_const (x 1)))
    ((ha.sin.mul_const (x 0)).add (ha.cos.mul_const (x 1))) (hasDerivAt_id (0 : ℝ))
  have e : (fun y => spin bendProfile (y, u)) ∘ (fun h : ℝ => x + h • vec 0 0 1) = fun h : ℝ => vec
      (Real.cos (u * (1 - (x 0 ^ 2 + x 1 ^ 2 + h ^ 2))) * x 0 -
        Real.sin (u * (1 - (x 0 ^ 2 + x 1 ^ 2 + h ^ 2))) * x 1)
      (Real.sin (u * (1 - (x 0 ^ 2 + x 1 ^ 2 + h ^ 2))) * x 0 +
        Real.cos (u * (1 - (x 0 ^ 2 + x 1 ^ 2 + h ^ 2))) * x 1) h := by
    funext h
    show spin bendProfile (x + h • vec 0 0 1, u) = _
    rw [hn, spin]
    simp only [norm_sq_vec, bendProfile, vec_apply_zero, vec_apply_one, vec_apply_two]
  rw [e] at h1
  refine (h1.unique h2).trans ?_
  rw [vec_eq_iff]
  simp

end ComplementaryLemmas.FramedBow
