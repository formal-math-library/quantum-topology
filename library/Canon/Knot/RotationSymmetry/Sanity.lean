/-
Tests for links and diagrams with a rotational symmetry.
-/
import Canon.Knot.RotationSymmetry
import Canon.Lemmas.Knot.AxisPower
import Canon.Knot.Periodic
import Canon.Knot.Periodic.Sanity
import Canon.Lemmas.Knot.RotationSymmetryLift
import Canon.Lemmas.Knot.PeriodicParameters
import Canon.Lemmas.Knot.RotationIsotopicEquiv
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.OverlappingCircles
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Knot.RotationQuotientDiagram
import Canon.Lemmas.FurtherNotions.RotationDirections
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Tests for rotational symmetry

Round horizontal circles with centre on the axis, beside it, and pairs of circles that a half turn
exchanges are the examples.  The number of turns about the axis is an integer and is constant
along equivariant isotopies.  The rotation and the quotient map keep heights, period one is
excluded, and invariance is the preservation of the oriented link by the rotation as a
diffeomorphism of space.  In the sphere an invariant link has a periodic symmetry that keeps its
orientation.  A link that the rotation carries to itself only as a set of points is invariant with
suitable directions.  Regular projections of invariant links are periodic diagrams; those of the
torus knots of types `(2, 3)` and `(3, 4)` have periods three and four.
-/

noncomputable section

open scoped Manifold ContDiff
open Real

namespace Knot

namespace RotationSymmetrySanity

/-- The velocity of a horizontal circle. -/
theorem hasDerivAt_circle (c r e : ℝ) (t : ℝ) :
    HasDerivAt (fun u => (!₂[c + r * cos u, e * (r * sin u), 0] : EuclideanSpace ℝ (Fin 3)))
      !₂[-(r * sin t), e * (r * cos t), 0] t := by
  rw [hasDerivAt_euclidean_iff]
  intro j
  fin_cases j
  · simpa using ((hasDerivAt_cos t).const_mul r).const_add c
  · simpa using ((hasDerivAt_sin t).const_mul r).const_mul e
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- The velocity of a horizontal circle is not zero. -/
theorem deriv_circle_ne_zero {c r e : ℝ} (hr : r ≠ 0) (he : e = 1 ∨ e = -1) (t : ℝ) :
    deriv (fun u => (!₂[c + r * cos u, e * (r * sin u), 0] : EuclideanSpace ℝ (Fin 3))) t ≠ 0 := by
  rw [(hasDerivAt_circle c r e t).deriv]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp [hr] at h0 h1
  rcases he with rfl | rfl <;> simp at h1 <;> nlinarith [sin_sq_add_cos_sq t]

/-- Equal points of a circle have parameters that differ by full turns. -/
theorem circle_param {c r e s t : ℝ} (hr : r ≠ 0) (he : e = 1 ∨ e = -1)
    (h : (!₂[c + r * cos s, e * (r * sin s), 0] : EuclideanSpace ℝ (Fin 3)) =
      !₂[c + r * cos t, e * (r * sin t), 0]) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have he' : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  simp [hr, he'] at h0 h1
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1

/-- The horizontal circle of radius `r` with centre `(c, 0, 0)`, counterclockwise for `e = 1`. -/
def circleLink (c r e : ℝ) (hr : r ≠ 0) (he : e = 1 ∨ e = -1) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ t => !₂[c + r * cos t, e * (r * sin t), 0])
    (fun _ => contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop)
    (fun _ t => by simp) (fun _ t => deriv_circle_ne_zero hr he t)
    (fun i j s t h => ⟨Subsingleton.elim i j, circle_param hr he h⟩)

@[simp] theorem circleLink_apply (c r e : ℝ) (hr : r ≠ 0) (he : e = 1 ∨ e = -1) (i : Fin 1)
    (t : ℝ) : circleLink c r e hr he i t = !₂[c + r * cos t, e * (r * sin t), 0] :=
  rfl

theorem deriv_circleLink (c r e : ℝ) (hr : r ≠ 0) (he : e = 1 ∨ e = -1) (i : Fin 1) (t : ℝ) :
    deriv (circleLink c r e hr he i) t = !₂[-(r * sin t), e * (r * cos t), 0] :=
  (hasDerivAt_circle c r e t).deriv

/-- The circle of radius `r` about the axis, counterclockwise. -/
abbrev round' (r : ℝ) (hr : r ≠ 0) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  circleLink 0 r 1 hr (Or.inl rfl)

/-- The circle of radius `r` about the axis, clockwise. -/
abbrev roundBack (r : ℝ) (hr : r ≠ 0) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  circleLink 0 r (-1) hr (Or.inr rfl)

/-- The unit circle with centre `(3, 0, 0)`. -/
abbrev besideCircle : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  circleLink 3 1 1 one_ne_zero (Or.inl rfl)

/-- A point of a circle about the axis is off the axis. -/
theorem circleLink_offAxis (r e : ℝ) (hr : r ≠ 0) (he : e = 1 ∨ e = -1) (i : Fin 1) (t : ℝ) :
    ¬ IsOnAxis (circleLink 0 r e hr he i t) := by
  rintro ⟨h0, h1⟩
  rcases he with rfl | rfl <;> simp [hr] at h0 h1 <;> nlinarith [sin_sq_add_cos_sq t]

/-- Example. Circles about the axis, of either direction, are invariant under every rotation. -/
theorem isRotationInvariant_circle {p : ℕ} (hp : 1 < p) (r e : ℝ) (hr : r ≠ 0)
    (he : e = 1 ∨ e = -1) : (circleLink 0 r e hr he).IsRotationInvariant p := by
  refine ⟨hp, circleLink_offAxis r e hr he, fun i t => ⟨i, t + e * (2 * π / p), ?_, 1, one_pos, ?_⟩⟩
  · rcases he with rfl | rfl <;> ext j <;> fin_cases j <;>
      simp [axisTurnBy, cos_add, sin_add] <;> ring
  · have hd : HasDerivAt (fun u => axisTurnBy p (circleLink 0 r e hr he i u))
        !₂[cos (2 * π / p) * -(r * sin t) - sin (2 * π / p) * (e * (r * cos t)),
          sin (2 * π / p) * -(r * sin t) + cos (2 * π / p) * (e * (r * cos t)), 0] t := by
      rw [hasDerivAt_euclidean_iff]
      intro j
      have h0 := hasDerivAt_euclidean_iff.1 (hasDerivAt_circle 0 r e t) 0
      have h1 := hasDerivAt_euclidean_iff.1 (hasDerivAt_circle 0 r e t) 1
      fin_cases j
      · simpa [axisTurnBy] using (h0.const_mul (cos (2 * π / p))).fun_sub
          (h1.const_mul (sin (2 * π / p)))
      · simpa [axisTurnBy] using (h0.const_mul (sin (2 * π / p))).fun_add
          (h1.const_mul (cos (2 * π / p)))
      · simpa [axisTurnBy] using hasDerivAt_const t (0 : ℝ)
    rw [hd.deriv, one_smul, deriv_circleLink]
    rcases he with rfl | rfl <;> ext j <;> fin_cases j <;>
      simp [cos_add, sin_add] <;> ring

/-- The velocity of the circle at height one. -/
theorem hasDerivAt_raised (t : ℝ) :
    HasDerivAt (fun u => (!₂[cos u, sin u, 1] : EuclideanSpace ℝ (Fin 3)))
      !₂[-sin t, cos t, 0] t := by
  rw [hasDerivAt_euclidean_iff]
  intro j
  fin_cases j
  · simpa using hasDerivAt_cos t
  · simpa using hasDerivAt_sin t
  · simpa using hasDerivAt_const t (1 : ℝ)

/-- The circle of radius one about the axis at height one. -/
def raised : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ t => !₂[cos t, sin t, 1])
    (fun _ => contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop)
    (fun _ t => by simp)
    (fun _ t h => by
      rw [(hasDerivAt_raised t).deriv] at h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp at h0 h1
      nlinarith [sin_sq_add_cos_sq t])
    (fun i j s t h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp at h0 h1
      exact ⟨Subsingleton.elim i j, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1⟩)

@[simp] theorem raised_apply (i : Fin 1) (t : ℝ) : raised i t = !₂[cos t, sin t, 1] := rfl

theorem raised_offAxis (i : Fin 1) (t : ℝ) : ¬ IsOnAxis (raised i t) := by
  rintro ⟨h0, h1⟩
  simp at h0 h1
  nlinarith [sin_sq_add_cos_sq t]

/-- Example. The circle about the axis at height one is invariant under every rotation: heights
stay. -/
theorem isRotationInvariant_raised {p : ℕ} (hp : 1 < p) : raised.IsRotationInvariant p := by
  have key : ∀ i u, axisTurnBy p (raised i u) = raised i (u + 2 * π / p) := by
    intro i u
    ext j
    fin_cases j <;> simp [axisTurnBy, cos_add, sin_add] <;> ring
  refine ⟨hp, raised_offAxis, fun i t => ⟨i, t + 2 * π / p, key i t, 1, one_pos, ?_⟩⟩
  rw [one_smul, show (fun u => axisTurnBy p (raised i u)) =
    fun u => raised i (u + 2 * π / p) from funext fun u => key i u]
  exact deriv_comp_add_const _ _ _

/-- Example. The circle about the axis at height one is its own quotient by the half turn: it is
covered twice, forwards, at the same height. -/
theorem isRotationQuotient_raised : raised.IsRotationQuotient 2 raised := by
  have key : ∀ i u, axisPower 2 (raised i u) = raised i (2 * u) := by
    intro i u
    ext j
    fin_cases j <;> simp [axisPower, pow_two, cos_two_mul', sin_two_mul] <;> ring
  refine ⟨isRotationInvariant_raised one_lt_two, ?_, fun i t j s h => ⟨2, two_pos, ?_⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
      exact ⟨raised i (t / 2), Set.mem_iUnion.2 ⟨i, t / 2, rfl⟩, by
        rw [key, mul_div_cancel₀ t two_ne_zero]⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hy
      exact Set.mem_iUnion.2 ⟨i, 2 * t, (key i t).symm⟩
  · obtain rfl : i = j := Subsingleton.elim _ _
    rw [key] at h
    obtain ⟨-, k, hk⟩ := raised.injective h
    rw [funext fun u => key i u, deriv_comp_mul_left 2 (raised i) t,
      show (2 : ℝ) * t = s + k * (2 * π) by linarith,
      (Link.deriv_periodic_of_periodic (raised.periodic i)).int_mul k]

/-- The circle beside the axis is invariant under no half turn. -/
theorem not_isRotationInvariant_beside : ¬ besideCircle.IsRotationInvariant 2 := by
  rintro ⟨-, -, h⟩
  obtain ⟨j, s, hs, -⟩ := h 0 0
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hs
  simp [axisTurnBy] at h0
  linarith [neg_one_le_cos s]

/-- A link that meets the axis is never invariant; nor is any link for `p = 1` or `p = 0`: the
identity is no rotation with an axis. -/
theorem not_isRotationInvariant_of_mem_axis :
    ¬ (circleLink 1 1 1 one_ne_zero (Or.inl rfl)).IsRotationInvariant 2 ∧
      ¬ (round' 1 one_ne_zero).IsRotationInvariant 1 ∧
      ¬ (round' 1 one_ne_zero).IsRotationInvariant 0 :=
  ⟨fun h => h.2.1 0 π ⟨by simp, by simp⟩, fun h => absurd h.1 (lt_irrefl 1),
    fun h => absurd h.1 (Nat.not_lt_zero 1)⟩

/-- The centre `3` or `-3` of one of two circles that the half turn exchanges. -/
def pairCentre (i : Fin 2) : ℝ := if i = 0 then 3 else -3

/-- The unit circle with centre `(± 3, 0, 0)`, passed through from its farther point for `e = 1`
counterclockwise. -/
def pairCircle (e : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[pairCentre i + pairCentre i / 3 * cos t, e i * (pairCentre i / 3 * sin t), 0]

/-- Two circles that the half turn exchanges, with chosen directions. -/
def pairCircles (e : Fin 2 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff (pairCircle e)
    (fun i => contDiff_euclidean.2 fun j => by fin_cases j <;> simp [pairCircle] <;> fun_prop)
    (fun i t => by simp [pairCircle])
    (fun i t => deriv_circle_ne_zero (by unfold pairCentre; split <;> norm_num) (he i) t)
    (fun i j s t h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have hij : i = j := by
        fin_cases i <;> fin_cases j <;> simp [pairCircle, pairCentre] at h0 ⊢ <;>
          linarith [cos_le_one s, cos_le_one t, neg_one_le_cos s, neg_one_le_cos t]
      subst hij
      exact ⟨rfl, circle_param (by unfold pairCentre; split <;> norm_num) (he i) h⟩)

@[simp] theorem pairCircles_apply (e : Fin 2 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (i : Fin 2)
    (t : ℝ) : pairCircles e he i t = pairCircle e i t :=
  rfl

theorem deriv_pairCircles (e : Fin 2 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (i : Fin 2) (t : ℝ) :
    deriv (pairCircles e he i) t =
      !₂[-(pairCentre i / 3 * sin t), e i * (pairCentre i / 3 * cos t), 0] :=
  (hasDerivAt_circle _ _ _ t).deriv

/-- The pair with the same directions. -/
abbrev samePair : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  pairCircles (fun _ => 1) fun _ => Or.inl rfl

/-- The pair with opposite directions. -/
abbrev oppositePair : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  pairCircles (fun i => if i = 0 then 1 else -1) fun i => by split <;> simp

theorem pairCircle_turn (e : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    axisTurnBy 2 (pairCircle e i t) =
      !₂[pairCentre (i + 1) + pairCentre (i + 1) / 3 * cos t,
        e i * (pairCentre (i + 1) / 3 * sin t), 0] := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [axisTurnBy, pairCircle, pairCentre] <;> ring

theorem deriv_turn_pair (e : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    deriv (fun u => axisTurnBy 2 (pairCircle e i u)) t =
      !₂[-(pairCentre (i + 1) / 3 * sin t), e i * (pairCentre (i + 1) / 3 * cos t), 0] := by
  rw [show (fun u => axisTurnBy 2 (pairCircle e i u)) = fun u =>
    !₂[pairCentre (i + 1) + pairCentre (i + 1) / 3 * cos u,
      e i * (pairCentre (i + 1) / 3 * sin u), 0] from funext fun u => pairCircle_turn e i u]
  exact (hasDerivAt_circle _ _ _ t).deriv

theorem pairCircles_offAxis (e : Fin 2 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (i : Fin 2) (t : ℝ) :
    ¬ IsOnAxis (pairCircles e he i t) := by
  rintro ⟨h0, -⟩
  fin_cases i <;> simp [pairCircle, pairCentre] at h0 <;>
    linarith [cos_le_one t, neg_one_le_cos t]

/-- Example. Two circles exchanged with their directions are invariant under the half turn. -/
theorem isRotationInvariant_pair : samePair.IsRotationInvariant 2 := by
  refine ⟨one_lt_two, pairCircles_offAxis _ _, fun i t => ⟨i + 1, t, ?_, 1, one_pos, ?_⟩⟩
  · exact pairCircle_turn (fun _ => 1) i t
  · rw [one_smul, deriv_pairCircles]
    exact deriv_turn_pair (fun _ => 1) i t

/-- Two circles exchanged against their directions are not invariant: directions count. -/
theorem not_isRotationInvariant_opposite : ¬ oppositePair.IsRotationInvariant 2 := by
  rintro ⟨-, -, h⟩
  obtain ⟨j, s, hs, r, hr, hd⟩ := h 0 0
  rw [pairCircles_apply, pairCircles_apply, pairCircle_turn] at hs
  rw [show (fun u => axisTurnBy 2 (oppositePair 0 u)) =
    fun u => axisTurnBy 2 (pairCircle (fun i => if i = 0 then 1 else -1) 0 u) from rfl,
    deriv_turn_pair, deriv_pairCircles] at hd
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hs
  have d1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hd
  fin_cases j
  · simp [pairCircle, pairCentre] at h0
    linarith [neg_one_le_cos s]
  · simp [pairCircle, pairCentre] at h0 d1
    nlinarith [neg_one_le_cos s]

/-- **Links without directions.**  The rotation carries a link off the axis to itself as a set of
points exactly when some choice of directions makes the link invariant. -/
theorem image_carrier_eq_iff_exists_isRotationInvariant {n p : ℕ} (hp : 1 < p)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : ∀ i t, ¬ IsOnAxis (L i t)) :
    axisTurnBy p '' L.carrier = L.carrier ↔ ∃ ε, (L.reorient ε).IsRotationInvariant p :=
  Link.image_carrier_eq_iff hp hL

/-- Two circles exchanged against their directions are invariant after one of them is reversed. -/
theorem isRotationInvariant_reorient_opposite :
    (oppositePair.reorient ![false, true]).IsRotationInvariant 2 := by
  have h : oppositePair.reorient ![false, true] = samePair := Link.ext fun i t => by
    ext j
    fin_cases i <;> fin_cases j <;> simp [Link.flip, pairCircle]
  exact h ▸ isRotationInvariant_pair

/-- The half turn carries these two circles to themselves as a set of points. -/
theorem image_carrier_opposite : axisTurnBy 2 '' oppositePair.carrier = oppositePair.carrier :=
  (image_carrier_eq_iff_exists_isRotationInvariant one_lt_two (pairCircles_offAxis _ _)).2
    ⟨_, isRotationInvariant_reorient_opposite⟩

/-! ### Quotients -/

/-- The map `(z, h) ↦ (z ^ 2, h)` in coordinates. -/
theorem axisPower_two (x : EuclideanSpace ℝ (Fin 3)) :
    axisPower 2 x = !₂[x 0 ^ 2 - x 1 ^ 2, 2 * (x 0 * x 1), x 2] := by
  ext j
  fin_cases j <;> simp [axisPower, pow_two] <;> ring

/-- The image of the circle of radius `2` about the axis. -/
theorem axisPower_round (t : ℝ) :
    axisPower 2 (round' 2 two_ne_zero 0 t) = round' 4 (by norm_num) 0 (2 * t) := by
  rw [axisPower_two]
  ext j
  fin_cases j <;> simp [cos_two_mul, sin_two_mul] <;> nlinarith [sin_sq_add_cos_sq t]

/-- The velocity of that image. -/
theorem deriv_axisPower_round (t : ℝ) :
    deriv (fun u => axisPower 2 (round' 2 two_ne_zero 0 u)) t =
      (2 : ℝ) • !₂[-(4 * sin (2 * t)), 1 * (4 * cos (2 * t)), 0] := by
  rw [funext axisPower_round]
  have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  exact ((hasDerivAt_circle 0 4 1 (2 * t)).scomp t h2).deriv

theorem carrier_round :
    (round' 4 (by norm_num : (4 : ℝ) ≠ 0)).carrier =
      axisPower 2 '' (round' 2 two_ne_zero).carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    refine ⟨round' 2 two_ne_zero 0 (t / 2), Set.mem_iUnion.2 ⟨0, t / 2, rfl⟩, ?_⟩
    rw [axisPower_round, Subsingleton.elim i 0]
    congr 1
    ring
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hy
    exact Set.mem_iUnion.2 ⟨0, 2 * t, by rw [Subsingleton.elim i 0, axisPower_round]⟩

/-- Value. The quotient by the half turn of the circle of radius `2` about the axis is the circle of
radius `4` with the same direction. -/
theorem isRotationQuotient_round :
    (round' 2 two_ne_zero).IsRotationQuotient 2 (round' 4 (by norm_num)) := by
  refine ⟨isRotationInvariant_circle one_lt_two 2 1 two_ne_zero (Or.inl rfl), carrier_round,
    fun i t j s h => ⟨2, two_pos, ?_⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [axisPower_round] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp at h0 h1
  rw [deriv_axisPower_round, deriv_circleLink, h0, h1]

/-- The quotient keeps the direction, and its radius is the square. -/
theorem not_isRotationQuotient_round :
    ¬ (round' 2 two_ne_zero).IsRotationQuotient 2 (roundBack 4 (by norm_num)) ∧
      ¬ (round' 2 two_ne_zero).IsRotationQuotient 2 (round' 2 two_ne_zero) := by
  constructor
  · rintro ⟨-, -, h⟩
    obtain ⟨r, hr, hd⟩ := h 0 0 0 0 (by
      rw [axisPower_round]
      ext j
      fin_cases j <;> simp)
    rw [deriv_axisPower_round, deriv_circleLink] at hd
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hd
    simp at h1
    nlinarith
  · rintro ⟨-, hc, -⟩
    have : axisPower 2 (round' 2 two_ne_zero 0 0) ∈ (round' 2 two_ne_zero).carrier :=
      hc ▸ Set.mem_image_of_mem _ (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 this
    rw [axisPower_round] at ht
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) ht
    simp at h0
    linarith [cos_le_one t]

/-- Value. The power is the order of the rotation: `(2, 5)` goes to `(8, 5)` for order three. -/
theorem axisPower_three :
    axisPower 3 !₂[2, 0, 5] = (!₂[8, 0, 5] : EuclideanSpace ℝ (Fin 3)) := by
  ext j
  fin_cases j <;> simp [axisPower, pow_succ]; norm_num

/-- For order three the quotient of the circle of radius two is not the circle of radius four. -/
theorem not_isRotationQuotient_three :
    ¬ (round' 2 two_ne_zero).IsRotationQuotient 3 (round' 4 (by norm_num)) := by
  rintro ⟨-, hc, -⟩
  have hm : axisPower 3 (round' 2 two_ne_zero 0 0) ∈ (round' 4 (by norm_num)).carrier :=
    hc.symm ▸ Set.mem_image_of_mem _ (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)
  obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 hm
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) ht
  simp [axisPower, pow_succ] at h0
  linarith [cos_le_one t]

/-- A link that is not invariant has no quotient. -/
theorem not_isRotationQuotient_beside {m : ℕ}
    (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) : ¬ besideCircle.IsRotationQuotient 2 L' :=
  fun h => not_isRotationInvariant_beside h.1

/-- The image under `(z, h) ↦ (z ^ 2, h)` of the unit circle with centre `(3, 0, 0)`. -/
def pairImage (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(3 + cos t) ^ 2 - sin t ^ 2, 2 * ((3 + cos t) * sin t), 0]

theorem hasDerivAt_pairImage (t : ℝ) : HasDerivAt pairImage
    !₂[2 * ((3 + cos t) * -sin t) - 2 * (sin t * cos t),
      2 * (-sin t * sin t + (3 + cos t) * cos t), 0] t := by
  rw [hasDerivAt_euclidean_iff]
  intro j
  have hc : HasDerivAt (fun u => 3 + cos u) (-sin t) t := (hasDerivAt_cos t).const_add 3
  fin_cases j <;> simp [pairImage]
  · exact ((hc.pow 2).fun_sub ((hasDerivAt_sin t).pow 2)).congr_deriv (by simp; ring)
  · exact ((hc.fun_mul (hasDerivAt_sin t)).const_mul 2).congr_deriv (by ring)
  · exact hasDerivAt_const t (0 : ℝ)

/-- Equal image points come from equal points of the circle. -/
theorem pairImage_eq {s t : ℝ} (h : pairImage s = pairImage t) :
    cos s = cos t ∧ sin s = sin t := by
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp [pairImage] at e0 e1
  have hs : 2 ≤ 3 + cos s := by linarith [neg_one_le_cos s]
  have ht : 2 ≤ 3 + cos t := by linarith [neg_one_le_cos t]
  have key : ((3 + cos s) ^ 2 - (3 + cos t) ^ 2) * ((3 + cos t) ^ 2 + sin s ^ 2) = 0 := by
    linear_combination (3 + cos t) ^ 2 * e0 +
      ((3 + cos s) * sin s + (3 + cos t) * sin t) * e1
  have hsq : (3 + cos s) ^ 2 = (3 + cos t) ^ 2 := sub_eq_zero.1
    ((mul_eq_zero.1 key).resolve_right (by nlinarith [sq_nonneg (sin s)]))
  have hc : cos s = cos t := by
    linarith [(pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 hsq]
  refine ⟨hc, ?_⟩
  rw [hc] at e1
  exact mul_left_cancel₀ (by linarith : (3 + cos t) ≠ 0) e1

/-- The quotient of two circles that the half turn exchanges: one knot. -/
def pairQuotient : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => pairImage)
    (fun _ => contDiff_euclidean.2 fun j => by fin_cases j <;> simp [pairImage] <;> fun_prop)
    (fun _ t => by simp [pairImage])
    (fun _ t h => by
      rw [(hasDerivAt_pairImage t).deriv] at h
      have a := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have b := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp at a b
      have hp : 0 < (3 + cos t) ^ 2 + sin t ^ 2 := by nlinarith [neg_one_le_cos t]
      have h0 : sin t * ((3 + cos t) ^ 2 + sin t ^ 2) = 0 := by
        linear_combination -(3 + cos t) / 2 * a - sin t * b
      have h1 : cos t * ((3 + cos t) ^ 2 + sin t ^ 2) = 0 := by
        linear_combination -sin t / 2 * a + (3 + cos t) * b
      have h0' := (mul_eq_zero.1 h0).resolve_right hp.ne'
      have h1' := (mul_eq_zero.1 h1).resolve_right hp.ne'
      nlinarith [sin_sq_add_cos_sq t])
    (fun i j s t h => ⟨Subsingleton.elim i j,
      Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (pairImage_eq h).1 (pairImage_eq h).2⟩)

/-- Both circles of the pair have the same image. -/
theorem axisPower_samePair (i : Fin 2) (t : ℝ) : axisPower 2 (samePair i t) = pairImage t := by
  rw [axisPower_two]
  ext j
  fin_cases i <;> fin_cases j <;> simp [pairCircle, pairCentre, pairImage] <;> ring

/-- Example. Two circles that the half turn exchanges have a quotient with one component. -/
theorem isRotationQuotient_pair : samePair.IsRotationQuotient 2 pairQuotient := by
  refine ⟨isRotationInvariant_pair, ?_, fun i t j s h => ⟨1, one_pos, ?_⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨-, t, rfl⟩ := Set.mem_iUnion.1 hx
      exact ⟨samePair 0 t, Set.mem_iUnion.2 ⟨0, t, rfl⟩, axisPower_samePair 0 t⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hy
      exact Set.mem_iUnion.2 ⟨0, t, (axisPower_samePair i t).symm⟩
  · rw [axisPower_samePair] at h
    obtain ⟨hc, hs⟩ := pairImage_eq (t := s) h
    rw [funext (axisPower_samePair i), (hasDerivAt_pairImage t).deriv, one_smul,
      show deriv (pairQuotient j) s = _ from (hasDerivAt_pairImage s).deriv, hc, hs]

/-- The circles of radii `4` and `5` about the axis. -/
def twoRounds : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff (fun i t => !₂[0 + ((i : ℕ) + 4 : ℝ) * cos t,
      1 * (((i : ℕ) + 4 : ℝ) * sin t), 0])
    (fun i => contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop)
    (fun i t => by simp) (fun i t => deriv_circle_ne_zero (by positivity) (Or.inl rfl) t)
    (fun i j s t h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp at h0 h1
      have hr : (((i : ℕ) : ℝ) + 4) ^ 2 = (((j : ℕ) : ℝ) + 4) ^ 2 := by
        linear_combination -(((i : ℕ) : ℝ) + 4) ^ 2 * sin_sq_add_cos_sq s +
          (((j : ℕ) : ℝ) + 4) ^ 2 * sin_sq_add_cos_sq t +
          ((((i : ℕ) : ℝ) + 4) * cos s + (((j : ℕ) : ℝ) + 4) * cos t) * h0 +
          ((((i : ℕ) : ℝ) + 4) * sin s + (((j : ℕ) : ℝ) + 4) * sin t) * h1
      obtain rfl : i = j := by
        fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hr
      exact ⟨rfl, circle_param (by positivity) (Or.inl rfl) h⟩)

/-- The quotient is the whole image and nothing more: the circle of radius `4` with a second
component is no quotient of the circle of radius `2`, although it contains the image. -/
theorem not_isRotationQuotient_twoRounds :
    axisPower 2 '' (round' 2 two_ne_zero).carrier ⊆ twoRounds.carrier ∧
      ¬ (round' 2 two_ne_zero).IsRotationQuotient 2 twoRounds := by
  constructor
  · rw [← carrier_round]
    intro x hx
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨0, t, ?_⟩
    ext j
    fin_cases j <;> simp [twoRounds]
  · rintro ⟨-, hc, -⟩
    rw [← carrier_round] at hc
    have hm : twoRounds 1 0 ∈ (round' 4 (by norm_num : (4 : ℝ) ≠ 0)).carrier :=
      hc ▸ Set.mem_iUnion.2 ⟨1, 0, rfl⟩
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 hm
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) ht
    simp [twoRounds] at h0
    linarith [cos_le_one t]

/-! ### The rotation as a diffeomorphism -/

/-- The rotation about the vertical axis as a diffeomorphism of space. -/
def turnDiffeo (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := Knot.rotZ θ
  invFun := Knot.rotZ (-θ)
  left_inv x := by ext j; fin_cases j <;> simp [Knot.rotZ_apply] <;>
    grind [sin_sq_add_cos_sq θ]
  right_inv x := by ext j; fin_cases j <;> simp [Knot.rotZ_apply] <;>
    grind [sin_sq_add_cos_sq θ]
  contMDiff_toFun := (Knot.rotZ θ).contDiff.contMDiff
  contMDiff_invFun := (Knot.rotZ (-θ)).contDiff.contMDiff

/-- Invariance says that the rotation carries the oriented link to itself with its orientation:
for `p ≥ 2` it is `Knot.Link.IsPreservedBy` for the rotation, off the axis. -/
theorem isRotationInvariant_iff_isPreservedBy {n p : ℕ} (hp : 1 < p)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.IsRotationInvariant p ↔
      (∀ i t, ¬ IsOnAxis (L i t)) ∧ L.IsPreservedBy (turnDiffeo (2 * π / p)) := by
  have hd : ∀ (f : ℝ → EuclideanSpace ℝ (Fin 3)) t,
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ) = deriv f t := fun f t => by
    rw [mfderiv_eq_fderiv, ← fderiv_apply_one_eq_deriv]
    rfl
  constructor
  · intro hL
    obtain ⟨π', φ, hsym, hφ, hpos, hper⟩ := hL.exists_symmetry
    have hsurj : ∀ i, Function.Surjective (φ i) := fun i =>
      surjective_of_add_period (hφ i).continuous one_ne_zero
        (fun t => by rw [hper, Nat.cast_one, one_mul])
    refine ⟨hL.2.1, ?_, fun i t j s hs => ?_⟩
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hy
        exact Set.mem_iUnion.2 ⟨π' i, φ i t, (hsym i t).symm⟩
      · intro hx
        obtain ⟨j, s, rfl⟩ := Set.mem_iUnion.1 hx
        obtain ⟨t, ht⟩ := hsurj (π'.symm j) s
        refine ⟨L (π'.symm j) t, Set.mem_iUnion.2 ⟨_, t, rfl⟩, ?_⟩
        show Knot.rotZ (2 * π / p) (L (π'.symm j) t) = L j s
        rw [hsym, ht, Equiv.apply_symm_apply]
    · obtain ⟨j', s', hs', r, hr, hv⟩ := hL.2.2 i t
      have hs₀ : axisTurnBy p (L i t) = L j s := hs
      obtain ⟨rfl, k, hk⟩ := L.injective (hs₀.symm.trans hs')
      refine ⟨r, hr, ?_⟩
      rw [hd, hd, show s = s' + k * (2 * π) by linarith,
        (Link.deriv_periodic_of_periodic (L.periodic j)).int_mul k]
      exact hv
  · rintro ⟨hoff, himg, hdir⟩
    refine ⟨hp, hoff, fun i t => ?_⟩
    obtain ⟨j, s, hs⟩ := Set.mem_iUnion.1
      (himg.subset (Set.mem_image_of_mem _ (Set.mem_iUnion.2 ⟨i, t, rfl⟩)))
    obtain ⟨r, hr, hv⟩ := hdir i t j s hs.symm
    rw [hd, hd] at hv
    exact ⟨j, s, hs.symm, r, hr, hv⟩

/-! ### Turns about the axis -/

/-- The rotation of the sphere by `2π / p` in the first two coordinates has order `p`. -/
theorem exists_sphereTurn {p : ℕ} (hp : 2 ≤ p) :
    ∃ h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h ∧
        (⇑h)^[p] = id ∧ (∀ k, 0 < k → k < p → (⇑h)^[k] ≠ id) ∧
        ∀ x, (h x : EuclideanSpace ℝ (Fin 4)) = fourTurnBy (2 * π / p) x := by
  obtain ⟨hper, hmin, -, -⟩ := PeriodicSanity.turn_axis hp
  have hex : ∀ x, PeriodicSanity.exchange (PeriodicSanity.exchange x) = x := fun x => by
    refine Subtype.ext ?_
    rw [PeriodicSanity.coe_exchange, PeriodicSanity.coe_exchange]
    ext k
    fin_cases k <;> simp [Manifold.swapPairs_apply]
  have hiter : ∀ k x,
      (⇑(PeriodicSanity.conj PeriodicSanity.exchange (PeriodicSanity.turn (2 * π / p))))^[k] x =
        PeriodicSanity.exchange
          ((⇑(PeriodicSanity.turn (2 * π / p)))^[k] (PeriodicSanity.exchange x)) := fun k x => by
    conv_lhs => rw [← hex x, PeriodicSanity.conj_iterate]
  have hd : ∀ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, MDifferentiable (𝓡 3) (𝓡 3) f :=
    fun f => f.contMDiff.mdifferentiable (by simp)
  refine ⟨PeriodicSanity.conj PeriodicSanity.exchange (PeriodicSanity.turn (2 * π / p)), ?_,
    funext fun x => ?_, fun k hk hkp he => hmin k hk hkp (funext fun x => ?_), fun x => ?_⟩
  · exact (PeriodicSanity.preserves_exchange.comp (PeriodicSanity.preserves_turn _) (hd _)
      (hd _)).comp (PeriodicSanity.preserves_exchange.of_inverse
      PeriodicSanity.exchange.apply_symm_apply (hd _) (hd _)) ((hd _).comp (hd _)) (hd _)
  · rw [hiter, hper]
    exact hex x
  · have h5 := congrArg PeriodicSanity.exchange
      ((hiter k (PeriodicSanity.exchange x)).symm.trans (congrFun he _))
    rw [hex, hex, id_eq, hex] at h5
    exact h5
  · conv_lhs => rw [← hex x, PeriodicSanity.conj_apply]
    rw [PeriodicSanity.coe_exchange, PeriodicSanity.coe_turn, PeriodicSanity.coe_exchange,
      Manifold.swapPairs_apply]
    ext k
    fin_cases k <;> simp [fourTurnBy, Manifold.swapPairs_apply]

/-- A rotation of the sphere in the first two coordinates, not by whole turns, fixes the great
circle of the last two coordinates. -/
theorem carrier_poleCircle {θ : ℝ} (hθ : cos θ ≠ 1)
    {h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hval : ∀ x, (h x : EuclideanSpace ℝ (Fin 4)) = fourTurnBy θ x) :
    Link.poleCircle.carrier = {x | h x = x} ∧
      ∀ x, h x = x → (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
  have hfix : ∀ x, h x = x ↔
      (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 := fun x => by
    rw [Subtype.ext_iff, hval]
    constructor
    · intro he
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) he
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) he
      simp [fourTurnBy] at e0 e1
      have h0 : 0 < 1 - cos θ := sub_pos.2 (lt_of_le_of_ne (cos_le_one θ) hθ)
      have hs := sin_sq_add_cos_sq θ
      constructor
      · have : (1 - cos θ) * (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
          linear_combination -(1 - cos θ) / 2 * e0 + sin θ / 2 * e1 -
            (x : EuclideanSpace ℝ (Fin 4)) 0 / 2 * hs
        exact (mul_eq_zero.1 this).resolve_left h0.ne'
      · have : (1 - cos θ) * (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
          linear_combination -sin θ / 2 * e0 - (1 - cos θ) / 2 * e1 -
            (x : EuclideanSpace ℝ (Fin 4)) 1 / 2 * hs
        exact (mul_eq_zero.1 this).resolve_left h0.ne'
    · rintro ⟨h0, h1⟩
      ext k
      fin_cases k <;> simp [fourTurnBy, h0, h1]
  refine ⟨?_, fun x => (hfix x).1⟩
  ext x
  rw [Set.mem_ofPred_eq, hfix]
  constructor
  · intro hx
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    simp [Link.coe_poleCircle_apply]
  · rintro ⟨h0, h1⟩
    have hn : (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
      have h6 := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
      rw [mem_sphere_zero_iff_norm.1 x.2, one_pow, Fin.sum_univ_four] at h6
      simpa [h0, h1] using h6.symm
    set z : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 4)) 3, (x : EuclideanSpace ℝ (Fin 4)) 2⟩ with hz
    have hnz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, hz, Real.sqrt_eq_one]
      linear_combination hn
    refine Set.mem_iUnion.2 ⟨0, Complex.arg z, Subtype.ext ?_⟩
    rw [Link.coe_poleCircle_apply, Complex.sin_arg, Complex.cos_arg (by
      rw [← norm_ne_zero_iff, hnz]; exact one_ne_zero), hnz]
    ext k
    fin_cases k <;> simp [h0, h1, hz]

/-- The velocity of a curve in the sphere given in the stereographic chart. -/
theorem mfderiv_stereoInv_comp (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ)
    (hγ : DifferentiableAt ℝ γ u) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x => stereoInv (γ x)) u (1 : ℝ) =
      mfderiv (𝓡 3) (𝓡 3) stereoInv (γ u) (deriv γ u) := by
  rw [show (fun x => stereoInv (γ x)) = stereoInv ∘ γ from rfl,
    mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (I'' := 𝓡 3) u
      (contMDiff_stereoInv.mdifferentiable (by simp) _)
      (mdifferentiableAt_iff_differentiableAt.2 hγ), mfderiv_eq_fderiv]
  rfl

/-- The derivative of the inverse stereographic chart is linear. -/
theorem mfderiv_stereoInv_map_smul (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) stereoInv x (r • v) = r • mfderiv (𝓡 3) (𝓡 3) stereoInv x v :=
  map_smul _ r v

/-- The derivatives of the chart at equal points agree. -/
theorem mfderiv_stereoInv_congr (x y : EuclideanSpace ℝ (Fin 3)) (h : x = y) (v : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) (𝓡 3) stereoInv x v : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) stereoInv y v := by
  subst h; rfl

/-- Velocities that differ by a factor in the chart differ by it in the sphere. -/
theorem mfderiv_stereoInv_smul_chart (γ δ : ℝ → EuclideanSpace ℝ (Fin 3)) (t s r : ℝ)
    (hγ : DifferentiableAt ℝ γ t) (hδ : DifferentiableAt ℝ δ s) (hs : γ t = δ s)
    (hv : deriv γ t = r • deriv δ s) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => stereoInv (γ u)) t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      r • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => stereoInv (δ u)) s (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
  refine (mfderiv_stereoInv_comp γ t hγ).trans ?_
  refine (mfderiv_stereoInv_congr _ _ hs _).trans ?_
  refine Eq.trans ?_ (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => r • z) (mfderiv_stereoInv_comp δ s hδ).symm)

  exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => mfderiv (𝓡 3) (𝓡 3) stereoInv (δ s) v) hv).trans (mfderiv_stereoInv_map_smul _ r _)

/-- The same for curves of the sphere given through the chart. -/
theorem mfderiv_stereoInv_smul (γ δ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c d : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (t s r : ℝ)
    (hc : ∀ u, c u = stereoInv (γ u)) (hd : ∀ u, d u = stereoInv (δ u))
    (hγ : DifferentiableAt ℝ γ t) (hδ : DifferentiableAt ℝ δ s) (hs : γ t = δ s)
    (hv : deriv γ t = r • deriv δ s) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ) = r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) d s (1 : ℝ) := by
  obtain rfl : c = fun u => stereoInv (γ u) := funext hc
  obtain rfl : d = fun u => stereoInv (δ u) := funext hd
  exact mfderiv_stereoInv_smul_chart γ δ t s r hγ hδ hs hv

/-- The stereographic chart turns the rotation about the axis into the rotation of the sphere. -/
theorem fourTurnBy_stereoInv_axis (p : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    fourTurnBy (2 * π / p) (stereoInv x : EuclideanSpace ℝ (Fin 4)) =
      stereoInv (axisTurnBy p x) := by
  have hn : ‖axisTurnBy p x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp [axisTurnBy]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * cos_sq_add_sin_sq (2 * π / p)
  rw [stereoInv_apply, stereoInv_apply, hn]
  ext k
  fin_cases k <;> simp [fourTurnBy, axisTurnBy] <;> ring

/-- In the sphere an invariant link has a symmetry of period `p` that keeps its orientation, the
rotation of the sphere in the first two coordinates. -/
theorem isPeriodicSymmetry_toSphere {n p : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.IsRotationInvariant p) :
    ∃ h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      L.toSphere.IsPeriodicSymmetry p h ∧ L.toSphere.IsPreservedBy h := by
  have hp : 2 ≤ p := hL.1
  obtain ⟨h, hor, hper, hmin, hval⟩ := exists_sphereTurn hp
  obtain ⟨hA, hfix⟩ := carrier_poleCircle
    (by simpa using PeriodicSanity.cos_ne_one (k := 1) Nat.one_pos hL.1) hval
  have hstereo : ∀ x : EuclideanSpace ℝ (Fin 3), h (stereoInv x) = stereoInv (axisTurnBy p x) :=
    fun x => Subtype.ext ((hval _).trans (fourTurnBy_stereoInv_axis p x))
  have hdiff : ∀ i t, DifferentiableAt ℝ (L i) t := fun i t =>
    (L.contDiff i).differentiable (by simp) t
  have hmove : ∀ i t, ∃ (j : Fin n) (s : ℝ), h (L.toSphere i t) = L.toSphere j s ∧
      ∃ r : ℝ, 0 < r ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => h (L.toSphere i u)) t (1 : ℝ) =
        r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere j) s (1 : ℝ) := by
    intro i t
    obtain ⟨j, s, hs, r, hr, hv⟩ := hL.2.2 i t
    refine ⟨j, s, (hstereo _).trans (congrArg stereoInv hs), r, hr, ?_⟩
    have hdt : DifferentiableAt ℝ (fun u => axisTurnBy p (L i u)) t := by
      simp only [axisTurnBy_eq_rotZ]
      exact (Knot.rotZ (2 * π / p)).differentiableAt.comp t (hdiff i t)
    exact mfderiv_stereoInv_smul (fun u => axisTurnBy p (L i u)) (L j) _ _ t s r
      (fun u => hstereo _) (fun u => Link.toSphere_apply L j u) hdt (hdiff j s) hs hv
  have hpres := PeriodicSanity.isPreservedBy_of_forall (p := p) (by omega) hper hmove
  refine ⟨h, ⟨by omega, hor, hper, hmin,
    ⟨Link.poleCircle, Link.poleCircle_isotopic_unknot_toSphere, hA⟩,
    ⟨PeriodicSanity.exchange.trans PeriodicSanity.exchange, 1, ?_, Nat.coprime_one_left p,
      fun x => ?_⟩, ?_, hpres.1⟩, hpres⟩
  · have hd : MDifferentiable (𝓡 3) (𝓡 3) PeriodicSanity.exchange :=
      PeriodicSanity.exchange.contMDiff.mdifferentiable (by simp)
    exact PeriodicSanity.preserves_exchange.comp PeriodicSanity.preserves_exchange hd hd
  · have hex : ∀ y, ((PeriodicSanity.exchange.trans PeriodicSanity.exchange) y :
        EuclideanSpace ℝ (Fin 4)) = y := fun y => by
      show Manifold.swapPairs (Manifold.swapPairs (y : EuclideanSpace ℝ (Fin 4))) = _
      ext k
      fin_cases k <;> simp [Manifold.swapPairs_apply]
    rw [hex, hval, Nat.cast_one, mul_one]
    exact congrArg _ (hex x).symm
  · intro x hx hfx
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨h0, h1⟩ := hfix _ hfx
    have hne : ‖L i t‖ ^ 2 + 1 ≠ 0 := by positivity
    refine hL.2.1 i t ⟨?_, ?_⟩
    · simpa [stereoInv_apply, hne] using h0
    · simpa [stereoInv_apply, hne] using h1

/-- The turns of the `i`-th component about the axis. -/
def turns {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) : ℝ :=
  (∫ t in (0 : ℝ)..(2 * π),
    (L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0) / (L i t 0 ^ 2 + L i t 1 ^ 2)) / (2 * π)

/-- The turns of a component off the axis are an integer. -/
theorem exists_int_turns {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i t, ¬ IsOnAxis (L i t)) (i : Fin n) : ∃ k : ℤ, turns L i = k := by
  set z : ℝ → ℂ := fun t => horiz (L i t) with hzdef
  have hz0 : ∀ t, z t ≠ 0 := fun t ht => h i t
    ⟨by simpa [hzdef] using congrArg Complex.re ht, by simpa [hzdef] using congrArg Complex.im ht⟩
  have hd : ∀ t, HasDerivAt z (horiz (deriv (L i) t)) t := fun t =>
    horiz.hasFDerivAt.comp_hasDerivAt t
      (((L.contDiff i).differentiable (by simp)) t).hasDerivAt
  set f : ℝ → ℂ := fun t => horiz (deriv (L i) t) / z t with hfdef
  have hf : Continuous f := (horiz.continuous.comp ((L.contDiff i).continuous_deriv (by simp))).div
    (horiz.continuous.comp (L.contDiff i).continuous) hz0
  have hG : ∀ t, HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, f x) (f t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hc : ∀ t, HasDerivAt (fun u => Complex.exp (∫ x in (0 : ℝ)..u, f x) / z u) 0 t := by
    intro t
    refine ((hG t).cexp.div (hd t) (hz0 t)).congr_deriv ?_
    have := hz0 t
    simp only [hfdef]
    field_simp
    ring
  have hper : z (2 * π) = z 0 := by
    have := L.periodic i 0
    rw [zero_add] at this
    simp [hzdef, this]
  have he := is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt) (fun t => (hc t).deriv)
    (2 * π) 0
  rw [hper, intervalIntegral.integral_same, Complex.exp_zero,
    div_eq_div_iff (hz0 0) (hz0 0)] at he
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (mul_right_cancel₀ (hz0 0) he)
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
    (hf.intervalIntegrable _ _)] at him
  simp only [Complex.imCLM_apply, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.I_re, Complex.I_im] at him
  rw [turns, div_eq_iff (by positivity)]
  refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_) (him.trans (by simp))
  simp only [hfdef, hzdef, Complex.div_im, horiz_re, horiz_im, Complex.normSq_apply]
  ring

/-- Off the axis the linking number with the axis is the sum of the turns. -/
theorem axisLinkingNumber_eq {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i t, ¬ IsOnAxis (L i t)) : (L.axisLinkingNumber : ℝ) = ∑ i, turns L i := by
  rw [Link.axisLinkingNumber, if_pos h, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨k, hk⟩ := exists_int_turns L h i
  show ((round (turns L i) : ℤ) : ℝ) = _
  rw [hk, round_intCast]

theorem turns_circle (r e : ℝ) (hr : r ≠ 0) (he : e = 1 ∨ e = -1) (i : Fin 1) :
    turns (circleLink 0 r e hr he) i = e := by
  rw [turns, div_eq_iff (by positivity)]
  have : ∀ t, (circleLink 0 r e hr he i t 0 * deriv (circleLink 0 r e hr he i) t 1 -
      circleLink 0 r e hr he i t 1 * deriv (circleLink 0 r e hr he i) t 0) /
        (circleLink 0 r e hr he i t 0 ^ 2 + circleLink 0 r e hr he i t 1 ^ 2) = e := by
    intro t
    rw [deriv_circleLink]
    have hs := sin_sq_add_cos_sq t
    have h2 : (r * cos t) ^ 2 + (r * sin t) ^ 2 = r ^ 2 := by linear_combination r ^ 2 * hs
    rcases he with rfl | rfl <;> simp <;> rw [h2, div_eq_iff (pow_ne_zero 2 hr)] <;>
      first | linear_combination h2 | linear_combination -h2
  simp_rw [this]
  simp [mul_comm]

/-- Value. A circle about the axis has linking number `1` counterclockwise and `-1` clockwise,
whatever its radius. -/
theorem axisLinkingNumber_circle (r : ℝ) (hr : r ≠ 0) :
    (round' r hr).axisLinkingNumber = 1 ∧ (roundBack r hr).axisLinkingNumber = -1 := by
  constructor <;> apply Int.cast_injective (α := ℝ) <;>
    rw [axisLinkingNumber_eq _ (circleLink_offAxis r _ hr _)] <;> simp [turns_circle]

/-- Value. A circle beside the axis has linking number `0`. -/
theorem axisLinkingNumber_beside : besideCircle.axisLinkingNumber = 0 := by
  have hoff : ∀ i t, ¬ IsOnAxis (besideCircle i t) := by
    rintro i t ⟨h0, -⟩
    simp at h0
    linarith [neg_one_le_cos t]
  obtain ⟨k, hk⟩ := exists_int_turns besideCircle hoff 0
  have hle : |turns besideCircle 0| ≤ 1 / 2 := by
    have hb : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * π),
        ‖(besideCircle 0 t 0 * deriv (besideCircle 0) t 1 -
          besideCircle 0 t 1 * deriv (besideCircle 0) t 0) /
            (besideCircle 0 t 0 ^ 2 + besideCircle 0 t 1 ^ 2)‖ ≤ 1 / 2 := by
      intro t _
      rw [deriv_circleLink]
      have h2 : 0 < 10 + 6 * cos t := by linarith [neg_one_le_cos t]
      simp [Real.norm_eq_abs]
      rw [show (3 + cos t) * cos t + sin t * sin t = 1 + 3 * cos t by
        linear_combination sin_sq_add_cos_sq t,
        show (3 + cos t) ^ 2 + sin t ^ 2 = 10 + 6 * cos t by
        linear_combination sin_sq_add_cos_sq t, abs_of_pos h2, div_le_iff₀ h2, abs_le]
      constructor <;> linarith [neg_one_le_cos t]
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos two_pi_pos] at this
    rw [turns, abs_div, abs_of_pos two_pi_pos, div_le_iff₀ two_pi_pos]
    exact this
  have hk0 : k = 0 := by
    rw [hk] at hle
    have : |k| < 1 := by
      exact_mod_cast (show |(k : ℝ)| < 1 by linarith)
    exact Int.abs_lt_one_iff.1 this
  apply Int.cast_injective (α := ℝ)
  rw [axisLinkingNumber_eq _ hoff, Fin.sum_univ_one, hk, hk0]

/-- A link that meets the axis gets the value `0`. -/
theorem axisLinkingNumber_onAxis :
    (circleLink 1 1 1 one_ne_zero (Or.inl rfl)).axisLinkingNumber = 0 :=
  if_neg fun h => h 0 π ⟨by simp, by simp⟩

/-- Value. The linking numbers of two circles about the axis add. -/
theorem axisLinkingNumber_two (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (h0 : L 0 = round' 1 one_ne_zero 0) (h1 : L 1 = round' 2 two_ne_zero 0) :
    L.axisLinkingNumber = 2 := by
  have hoff : ∀ i t, ¬ IsOnAxis (L i t) := by
    intro i t
    fin_cases i
    · simp only [Fin.zero_eta, h0]
      exact circleLink_offAxis 1 1 one_ne_zero (Or.inl rfl) 0 t
    · simp only [Fin.mk_one, h1]
      exact circleLink_offAxis 2 1 two_ne_zero (Or.inl rfl) 0 t
  apply Int.cast_injective (α := ℝ)
  rw [axisLinkingNumber_eq _ hoff, Fin.sum_univ_two,
    show turns L 0 = turns (round' 1 one_ne_zero) 0 by unfold turns; rw [h0],
    show turns L 1 = turns (round' 2 two_ne_zero) 0 by unfold turns; rw [h1],
    turns_circle, turns_circle]
  norm_num

/-- Two such circles exist. -/
theorem exists_two_circles : ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
    L 0 = round' 1 one_ne_zero 0 ∧ L 1 = round' 2 two_ne_zero 0 := by
  refine ⟨Link.ofContDiff (fun i t => !₂[0 + ((i : ℕ) + 1 : ℝ) * cos t,
      1 * (((i : ℕ) + 1 : ℝ) * sin t), 0])
    (fun i => contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop)
    (fun i t => by simp) (fun i t => deriv_circle_ne_zero (by positivity) (Or.inl rfl) t)
    (fun i j s t h => ?_), ?_, ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp at h0 h1
    have hij : i = j := by
      have hr : (((i : ℕ) : ℝ) + 1) ^ 2 = (((j : ℕ) : ℝ) + 1) ^ 2 := by
        linear_combination -(((i : ℕ) : ℝ) + 1) ^ 2 * sin_sq_add_cos_sq s +
          (((j : ℕ) : ℝ) + 1) ^ 2 * sin_sq_add_cos_sq t +
          ((((i : ℕ) : ℝ) + 1) * cos s + (((j : ℕ) : ℝ) + 1) * cos t) * h0 +
          ((((i : ℕ) : ℝ) + 1) * sin s + (((j : ℕ) : ℝ) + 1) * sin t) * h1
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hr
    subst hij
    exact ⟨rfl, circle_param (by positivity) (Or.inl rfl) h⟩
  · funext t; ext j; fin_cases j <;> simp
  · funext t; ext j; fin_cases j <;> simp <;> norm_num

/-! ### Equivariant isotopy -/

/-- Example. Circles about the axis with one direction and positive radii are equivariantly
isotopic. -/
theorem rotationIsotopic_circle {p : ℕ} (hp : 1 < p) :
    Link.RotationIsotopic p (round' 1 one_ne_zero) (round' (Real.exp 1) (Real.exp_ne_zero 1)) := by
  refine ⟨fun u => round' (Real.exp u) (Real.exp_ne_zero u), fun i => ?_, ?_, rfl,
    fun u => isRotationInvariant_circle hp _ _ _ _⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp <;> fun_prop
  · exact Link.ext fun i t => by ext j; fin_cases j <;> simp

/-- A link is equivariantly isotopic to itself exactly when it is invariant. -/
theorem rotationIsotopic_self_iff {n p : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.RotationIsotopic p L ↔ L.IsRotationInvariant p :=
  Link.RotationIsotopic.refl_iff

/-- **Isotopy without directions.**  Links off the axis that the rotation carries to themselves as
sets of points lead from `L` to `L'` in a smooth family exactly when `L` and `L'` are equivariantly
isotopic with suitable directions. -/
theorem exists_family_iff_exists_rotationIsotopic {n p : ℕ} (hp : 1 < p)
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    (∃ F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun q : ℝ × ℝ => F q.1 i q.2) ∧
        F 0 = L ∧ F 1 = L' ∧ ∀ u, (∀ i t, ¬ IsOnAxis (F u i t)) ∧
          axisTurnBy p '' (F u).carrier = (F u).carrier) ↔
      ∃ ε, (L.reorient ε).RotationIsotopic p (L'.reorient ε) :=
  Link.exists_family_iff_exists_rotationIsotopic hp

/-- Two circles exchanged against their directions are equivariantly isotopic to themselves after
one of them is reversed. -/
theorem rotationIsotopic_reorient_opposite : (oppositePair.reorient ![false, true]).RotationIsotopic
    2 (oppositePair.reorient ![false, true]) :=
  (rotationIsotopic_self_iff _).2 isRotationInvariant_reorient_opposite

/-- Equivariant isotopy is symmetric and transitive. -/
theorem rotationIsotopic_symm_trans {n p : ℕ}
    (L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : L.RotationIsotopic p L') :
    L'.RotationIsotopic p L ∧ (L'.RotationIsotopic p L'' → L.RotationIsotopic p L'') :=
  ⟨h.symm, fun h' => h.trans h'⟩

/-- The velocity of the unit circle started at the angle `a`. -/
theorem hasDerivAt_shifted (a t : ℝ) :
    HasDerivAt (fun v => (!₂[cos (v + a), sin (v + a), 0] : EuclideanSpace ℝ (Fin 3)))
      !₂[-sin (t + a), cos (t + a), 0] t := by
  rw [hasDerivAt_euclidean_iff]
  intro j
  fin_cases j
  · simpa using (hasDerivAt_id t).add_const a |>.cos
  · simpa using (hasDerivAt_id t).add_const a |>.sin
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- The unit circle about the axis, started at the angle `a`. -/
def shifted (a : ℝ) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ t => !₂[cos (t + a), sin (t + a), 0])
    (fun _ => contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop)
    (fun _ t => by simp [add_right_comm t _ a])
    (fun _ t h => by
      rw [(hasDerivAt_shifted a t).deriv] at h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp at h0 h1
      nlinarith [sin_sq_add_cos_sq (t + a)])
    (fun i j s t h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp at h0 h1
      obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1
      exact ⟨Subsingleton.elim i j, k, by linarith⟩)

@[simp] theorem shifted_apply (a : ℝ) (i : Fin 1) (t : ℝ) :
    shifted a i t = !₂[cos (t + a), sin (t + a), 0] :=
  rfl

/-- The circle started at any angle is invariant. -/
theorem isRotationInvariant_shifted {p : ℕ} (hp : 1 < p) (a : ℝ) :
    (shifted a).IsRotationInvariant p := by
  have key : ∀ i u, axisTurnBy p (shifted a i u) = shifted a i (u + 2 * π / p) := by
    intro i u
    ext j
    fin_cases j <;>
      simp [axisTurnBy, add_right_comm u _ a, cos_add (u + a), sin_add (u + a)] <;> ring
  refine ⟨hp, fun i t h => ?_, fun i t => ⟨i, t + 2 * π / p, key i t, 1, one_pos, ?_⟩⟩
  · obtain ⟨h0, h1⟩ := h
    simp at h0 h1
    nlinarith [sin_sq_add_cos_sq (t + a)]
  · rw [one_smul, show (fun u => axisTurnBy p (shifted a i u)) =
      fun u => shifted a i (u + 2 * π / p) from funext fun u => key i u]
    exact deriv_comp_add_const _ _ _

/-- Example. The circle about the axis is equivariantly isotopic to itself started half a turn
later, although on the straight segments between corresponding points it would cross the axis. -/
theorem rotationIsotopic_shift {p : ℕ} (hp : 1 < p) :
    Link.RotationIsotopic p (round' 1 one_ne_zero) (round' (-1) (by norm_num)) := by
  refine ⟨fun u => shifted (π * u), fun i => ?_, ?_, ?_,
    fun u => isRotationInvariant_shifted hp _⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp <;> fun_prop
  · exact Link.ext fun i t => by ext j; fin_cases j <;> simp
  · exact Link.ext fun i t => by ext j; fin_cases j <;> simp

/-- Equivariantly isotopic links are invariant and have the same linking number with the axis. -/
theorem rotationIsotopic_axisLinkingNumber {n p : ℕ}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.RotationIsotopic p L') :
    L.IsRotationInvariant p ∧ L'.IsRotationInvariant p ∧
      L.axisLinkingNumber = L'.axisLinkingNumber := by
  obtain ⟨F, hF, h0, h1, hinv⟩ := h
  refine ⟨h0 ▸ hinv 0, h1 ▸ hinv 1, ?_⟩
  have hcont : ∀ i, Continuous fun u => turns (F u) i := by
    intro i
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2 := by
      have := hF i
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at this
    have hder : ∀ u t, deriv (F u i) t =
        fderiv ℝ (fun q : ℝ × ℝ => F q.1 i q.2) (u, t) (0, 1) := by
      intro u t
      exact ((hs.differentiable (by simp) (u, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))).deriv
    have hx : ∀ k, Continuous fun q : ℝ × ℝ => F q.1 i q.2 k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hs.continuous
    have hv : ∀ k, Continuous fun q : ℝ × ℝ => deriv (F q.1 i) q.2 k := by
      intro k
      simp only [hder]
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
        ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
    refine Continuous.div_const ?_ _
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    refine (((hx 0).mul (hv 1)).sub ((hx 1).mul (hv 0))).div
      (((hx 0).pow 2).add ((hx 1).pow 2)) fun q hq => (hinv q.1).2.1 i q.2 ?_
    constructor
    · nlinarith [sq_nonneg (F q.1 i q.2 1), sq_nonneg (F q.1 i q.2 0)]
    · nlinarith [sq_nonneg (F q.1 i q.2 1), sq_nonneg (F q.1 i q.2 0)]
  apply Int.cast_injective (α := ℝ)
  rw [← h0, ← h1, axisLinkingNumber_eq _ (hinv 0).2.1, axisLinkingNumber_eq _ (hinv 1).2.1]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_contra hne
  obtain ⟨a, ha⟩ := exists_int_turns (F 0) (hinv 0).2.1 i
  obtain ⟨b, hb⟩ := exists_int_turns (F 1) (hinv 1).2.1 i
  rw [ha, hb] at hne
  have hab : a ≠ b := fun h => hne (by rw [h])
  obtain ⟨u, hu⟩ : ((min a b : ℤ) : ℝ) + 1 / 2 ∈ Set.range fun u => turns (F u) i := by
    have hm : (min a b : ℤ) + 1 ≤ max a b := by
      rcases lt_or_gt_of_ne hab with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; omega
      · rw [min_eq_right h.le, max_eq_left h.le]; omega
    have hm' : ((min a b : ℤ) : ℝ) + 1 ≤ ((max a b : ℤ) : ℝ) := by exact_mod_cast hm
    rcases lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at *
      exact intermediate_value_univ 0 1 (hcont i)
        ⟨by simp only [ha]; linarith, by simp only [hb]; linarith⟩
    · rw [min_eq_right h.le, max_eq_left h.le] at *
      exact intermediate_value_univ 1 0 (hcont i)
        ⟨by simp only [hb]; linarith, by simp only [ha]; linarith⟩
  obtain ⟨c, hc⟩ := exists_int_turns (F u) (hinv u).2.1 i
  simp only [hc] at hu
  have h2 : (2 * c : ℤ) = 2 * min a b + 1 := by
    exact_mod_cast (show (2 * c : ℝ) = 2 * ((min a b : ℤ) : ℝ) + 1 by linarith)
  omega

/-- Circles about the axis with opposite directions are not equivariantly isotopic, nor is a
circle about the axis to one beside it. -/
theorem not_rotationIsotopic_circle (p : ℕ) :
    ¬ Link.RotationIsotopic p (round' 1 one_ne_zero) (roundBack 1 one_ne_zero) ∧
      ¬ Link.RotationIsotopic p (round' 1 one_ne_zero) besideCircle := by
  constructor <;> intro h <;> have := (rotationIsotopic_axisLinkingNumber h).2.2 <;>
    rw [(axisLinkingNumber_circle 1 one_ne_zero).1] at this
  · rw [(axisLinkingNumber_circle 1 one_ne_zero).2] at this
    norm_num at this
  · rw [axisLinkingNumber_beside] at this
    norm_num at this

end RotationSymmetrySanity

end Knot

namespace Diagram

namespace RotationSymmetrySanity

open PlaneExample

/-- A plane circle of radius `1` about `(c, 0)`, without crossings. -/
def roundDiagram (c : ℝ) : PlaneDiagram 1 where
  toFun _ t := !₂[c + cos t, sin t]
  contDiff' _ := contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
  periodic' _ t := by simp
  deriv_ne_zero' _ t := by
    have h : HasDerivAt (fun u => (!₂[c + cos u, sin u] : EuclideanSpace ℝ (Fin 2)))
        !₂[-sin t, cos t] t := by
      rw [Knot.hasDerivAt_euclidean_iff]
      intro j
      fin_cases j
      · simpa using (hasDerivAt_cos t).const_add c
      · simpa using hasDerivAt_sin t
    rw [h.deriv]
    intro h0
    have a := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    have b := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    simp at a b
    nlinarith [sin_sq_add_cos_sq t]
  transversal' i j s t h hne := absurd (samePoint i j s t h) hne
  no_triple' i j k s t u h _ := Or.inl (samePoint i j s t h)
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' i j s t h hne := absurd (samePoint i j s t h) hne
where
  /-- Equal points have equal parameters. -/
  samePoint (i j : Fin 1) (s t : ℝ)
      (h : (!₂[c + cos s, sin s] : EuclideanSpace ℝ (Fin 2)) = !₂[c + cos t, sin t]) :
      SameParam i j s t := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp at h0 h1
    exact ⟨Subsingleton.elim i j, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1⟩

/-- Example. A circle about the origin is periodic of every period. -/
theorem isRotationInvariant_roundDiagram {p : ℕ} (hp : 0 < p) :
    (roundDiagram 0).IsRotationInvariant p := by
  refine ⟨hp, fun i t h => ?_, fun i t => ⟨i, t + 2 * π / p, ?_, Iff.rfl, 1, one_pos, ?_⟩⟩
  · have a := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have b := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp [roundDiagram] at a b
    nlinarith [sin_sq_add_cos_sq t]
  · ext j
    fin_cases j <;> simp [planeTurnBy, roundDiagram, cos_add, sin_add] <;> ring
  · have hf : (fun u => planeTurnBy p (roundDiagram 0 i u)) =
        fun u => roundDiagram 0 i (u + 2 * π / p) := by
      funext u
      ext j
      fin_cases j <;> simp [planeTurnBy, roundDiagram, cos_add, sin_add] <;> ring
    rw [hf, deriv_comp_add_const, one_smul]

/-- A circle beside the origin and a circle through it are not periodic. -/
theorem not_isRotationInvariant_roundDiagram :
    ¬ (roundDiagram 3).IsRotationInvariant 2 ∧ ¬ (roundDiagram 1).IsRotationInvariant 1 := by
  constructor
  · rintro ⟨-, -, h⟩
    obtain ⟨j, s, hs, -⟩ := h 0 0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hs
    simp [planeTurnBy, roundDiagram] at h0
    linarith [neg_one_le_cos s]
  · rintro ⟨-, h, -⟩
    refine h 0 π ?_
    ext j
    fin_cases j <;> simp [roundDiagram]

/-- The centre `3` or `-3` of one of two plane circles. -/
def centre (i : Fin 2) : ℝ := if i = 0 then 3 else -3

/-- The velocity of a plane circle of radius `r` with centre `(c, 0)`. -/
theorem hasDerivAt_planeCircle (c r e t : ℝ) :
    HasDerivAt (fun u => (!₂[c + r * cos u, e * (r * sin u)] : EuclideanSpace ℝ (Fin 2)))
      !₂[-(r * sin t), e * (r * cos t)] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro j
  fin_cases j
  · simpa using ((hasDerivAt_cos t).const_mul r).const_add c
  · simpa using ((hasDerivAt_sin t).const_mul r).const_mul e

/-- Two plane unit circles that the half turn exchanges, run in opposite directions. -/
def oppositeDiagram : PlaneDiagram 2 where
  toFun i t := !₂[centre i + centre i / 3 * cos t,
    (if i = 0 then 1 else -1) * (centre i / 3 * sin t)]
  contDiff' _ := contDiff_euclidean.2 fun j => by fin_cases j <;>
    first | (simp; fun_prop) | exact contDiff_const.mul (contDiff_const.mul contDiff_sin)
  periodic' _ t := by simp
  deriv_ne_zero' i t := by
    rw [(hasDerivAt_planeCircle _ _ _ t).deriv]
    intro h
    have a := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have b := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    fin_cases i <;> simp [centre] at a b <;> nlinarith [sin_sq_add_cos_sq t]
  transversal' i j s t h hne := absurd (samePoint i j s t h) hne
  no_triple' i j k s t u h _ := Or.inl (samePoint i j s t h)
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' i j s t h hne := absurd (samePoint i j s t h) hne
where
  /-- Equal points have equal parameters. -/
  samePoint (i j : Fin 2) (s t : ℝ)
      (h : (!₂[centre i + centre i / 3 * cos s,
          (if i = 0 then 1 else -1) * (centre i / 3 * sin s)] :
          EuclideanSpace ℝ (Fin 2)) =
        !₂[centre j + centre j / 3 * cos t, (if j = 0 then 1 else -1) * (centre j / 3 * sin t)]) :
      SameParam i j s t := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    fin_cases i <;> fin_cases j <;> simp [centre] at h0 h1 <;> first
      | exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) (by linarith)⟩
      | (exfalso; linarith [cos_le_one s, cos_le_one t, neg_one_le_cos s, neg_one_le_cos t])

/-- Two plane circles exchanged against their directions have no period two: directions count. -/
theorem not_isRotationInvariant_oppositeDiagram : ¬ oppositeDiagram.IsRotationInvariant 2 := by
  rintro ⟨-, -, h⟩
  obtain ⟨j, s, hs, -, r, hr, hd⟩ := h 0 0
  have hf : (fun u => planeTurnBy 2 (oppositeDiagram 0 u)) = fun u =>
      (!₂[-3 + -1 * cos u, 1 * (-1 * sin u)] : EuclideanSpace ℝ (Fin 2)) := by
    funext u
    ext k
    fin_cases k <;> simp [planeTurnBy, oppositeDiagram, centre] <;> ring
  have a := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
    ((congrFun hf 0).symm.trans hs)
  rw [hf, (hasDerivAt_planeCircle _ _ _ _).deriv,
    show deriv (oppositeDiagram j) s = !₂[-(centre j / 3 * sin s),
      (if j = 0 then 1 else -1) * (centre j / 3 * cos s)] from
        (hasDerivAt_planeCircle _ _ _ s).deriv] at hd
  have b := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hd
  fin_cases j <;> simp [oppositeDiagram, centre] at a b
  · linarith [neg_one_le_cos s]
  · nlinarith [neg_one_le_cos s]

/-- Two unit circles with centres `(∓ 1/2, 0)`, with an arbitrary rule for the overcrossings. -/
def overlapping (over : Fin 2 → ℝ → Prop)
    (hper : ∀ i t, over i (t + 2 * π) ↔ over i t)
    (hcross : ∀ i s, over i s → ∃ j t, stackedCircles i s = stackedCircles j t ∧
      ¬ SameParam i j s t)
    (hxor : ∀ i j s t, stackedCircles i s = stackedCircles j t → ¬ SameParam i j s t →
      (over i s ↔ ¬ over j t)) : PlaneDiagram 2 where
  toFun i t := stackedCircles i t - !₂[1 / 2, 0]
  contDiff' i := (stackedCircles.contDiff i).sub contDiff_const
  periodic' i t := by simp only [stackedCircles.periodic i t]
  deriv_ne_zero' i t := by
    rw [deriv_sub_const]
    exact stackedCircles.deriv_ne_zero i t
  transversal' i j s t h hne := by
    rw [deriv_sub_const, deriv_sub_const]
    exact stackedCircles.transversal (sub_left_injective h) hne
  no_triple' i j k s t u h h' :=
    stackedCircles.no_triple (sub_left_injective h) (sub_left_injective h')
  IsOver := over
  isOver_periodic' := hper
  isOver_crossing' i s h := by
    obtain ⟨j, t, he, hne⟩ := hcross i s h
    exact ⟨j, t, congrArg (· - _) he, hne⟩
  isOver_xor' i j s t h hne := hxor i j s t (sub_left_injective h) hne

/-- The overcrossings of two overlapping circles that alternate: the first circle is over above
the axis of the centres and the second below it. -/
def alternatingOver (i : Fin 2) (s : ℝ) : Prop :=
  (∃ j t, stackedCircles i s = stackedCircles j t ∧ ¬ SameParam i j s t) ∧
    ((i = 0 ∧ 0 < sin s) ∨ (i = 1 ∧ sin s < 0))

/-- Two overlapping circles with alternating crossings. -/
def alternating : PlaneDiagram 2 :=
  overlapping alternatingOver
    (fun i t => by
      simp only [alternatingOver, sin_add_two_pi, stackedCircles.periodic i t]
      refine and_congr_left fun _ => exists_congr fun j => exists_congr fun u =>
        and_congr_right fun _ => not_congr (and_congr_right fun _ => ⟨?_, ?_⟩)
      · rintro ⟨k, hk⟩; exact ⟨k - 1, by push_cast; linarith⟩
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by push_cast; linarith⟩)
    (fun i s h => h.1)
    (fun i j s t h hne => by
      have h' := h
      rw [stackedCircles_isProjectionOf.1, stackedCircles_isProjectionOf.1] at h'
      obtain ⟨hij, hsin, -, hs2, -, -⟩ := stackedLink_double_point h' hne
      have hs : sin s ≠ 0 := fun h0 => by rw [h0] at hs2; norm_num at hs2
      have hne' : ¬ SameParam j i t s := fun h' => hij h'.1.symm
      have e1 : (∃ j' t', stackedCircles i s = stackedCircles j' t' ∧ ¬ SameParam i j' s t') :=
        ⟨j, t, h, hne⟩
      have e2 : (∃ j' t', stackedCircles j t = stackedCircles j' t' ∧ ¬ SameParam j j' t t') :=
        ⟨i, s, h.symm, hne'⟩
      simp only [alternatingOver, e1, e2, true_and, hsin]
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | (rcases lt_or_gt_of_ne hs with hs | hs <;> simp [hs, hs.not_gt]))

theorem turn_overlapping (i : Fin 2) (t : ℝ) :
    planeTurnBy 2 (stackedCircles i t - !₂[1 / 2, 0]) =
      stackedCircles (i + 1) (t + π) - !₂[1 / 2, 0] := by
  rw [stackedCircles_apply, stackedCircles_apply]
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [planeTurnBy] <;> ring

/-- Example. Two overlapping circles with alternating crossings have period two. -/
theorem isRotationInvariant_alternating : alternating.IsRotationInvariant 2 := by
  refine ⟨two_pos, fun i t h => ?_, fun i t =>
    ⟨i + 1, t + π, turn_overlapping i t, ?_, 1, one_pos, ?_⟩⟩
  · have h' : stackedCircles i t = !₂[1 / 2, 0] := sub_eq_zero.1 h
    rw [stackedCircles_apply] at h'
    have a := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
    have b := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'
    fin_cases i <;> simp at a b <;> nlinarith [sin_sq_add_cos_sq t]
  · have key : ∀ i t, (∃ j u, stackedCircles i t = stackedCircles j u ∧ ¬ SameParam i j t u) →
        ∃ j u, stackedCircles (i + 1) (t + π) = stackedCircles j u ∧
          ¬ SameParam (i + 1) j (t + π) u := by
      rintro i t ⟨j, u, he, hne⟩
      refine ⟨j + 1, u + π, sub_left_injective ((turn_overlapping i t).symm.trans
        ((congrArg (fun v => planeTurnBy 2 (v - !₂[1 / 2, 0])) he).trans (turn_overlapping j u))),
        fun hs => hne ⟨add_right_cancel hs.1, ?_⟩⟩
      obtain ⟨k, hk⟩ := hs.2
      exact ⟨k, by linarith⟩
    show alternatingOver (i + 1) (t + π) ↔ alternatingOver i t
    constructor
    · rintro ⟨hc, hb⟩
      obtain ⟨j, u, he, hne⟩ := key _ _ hc
      rw [show i + 1 + 1 = i by fin_cases i <;> rfl, add_assoc, show π + π = 2 * π by ring,
        stackedCircles.periodic i t] at he
      refine ⟨⟨j, u, he, fun hs => hne ⟨by rw [show i + 1 + 1 = i by fin_cases i <;> rfl, hs.1],
        ?_⟩⟩, ?_⟩
      · obtain ⟨k, hk⟩ := hs.2
        exact ⟨k + 1, by push_cast; linarith⟩
      · rw [sin_add_pi] at hb
        fin_cases i <;> simp_all
    · rintro ⟨hc, hb⟩
      refine ⟨key _ _ hc, ?_⟩
      rw [sin_add_pi]
      fin_cases i <;> simp_all
  · have hf : (fun u => planeTurnBy 2 (alternating i u)) = fun u => alternating (i + 1) (u + π) :=
      funext fun u => turn_overlapping i u
    rw [hf, deriv_comp_add_const, one_smul]

/-- Two overlapping circles with the second over the first at both crossings have no period two:
the overcrossings count. -/
theorem not_isRotationInvariant_stacked :
    ¬ (overlapping stackedCircles.IsOver stackedCircles.isOver_periodic'
      stackedCircles.isOver_crossing' stackedCircles.isOver_xor').IsRotationInvariant 2 := by
  rintro ⟨-, -, h⟩
  obtain ⟨j, s, hs, hover, r, -, hd⟩ := h 1 (2 * π / 3)
  have hs' : stackedCircles (1 + 1) (2 * π / 3 + π) = stackedCircles j s :=
    sub_left_injective ((turn_overlapping 1 _).symm.trans hs)
  have h1 := stackedCircles_isOver.1
  have h2 : stackedCircles.IsOver j s := hover.2 h1
  obtain ⟨k, u, hku, hne⟩ := stackedCircles.isOver_crossing h2
  have h' := hku
  rw [stackedCircles_isProjectionOf.1, stackedCircles_isProjectionOf.1] at h'
  obtain ⟨hjk, -, -, -, -, -⟩ := stackedLink_double_point h' hne
  have hj0 : j = 0 → False := by
    rintro rfl
    obtain rfl : k = 1 := by omega
    have hlt : stackedLink 0 s 2 < stackedLink 1 u 2 := by
      show stackedCurve 0 s 2 < stackedCurve 1 u 2
      simp [stackedCurve]
    exact absurd ((stackedCircles_isProjectionOf.2 0 1 s u hku hne).1 h2) hlt.not_gt
  fin_cases j
  · exact hj0 rfl
  · have hli := stackedCircles.transversal hs' fun h0 => absurd h0.1 (by decide)
    have e1 : deriv (fun u => planeTurnBy 2 (stackedCircles 1 u - !₂[1 / 2, 0])) (2 * π / 3) =
        deriv (stackedCircles (1 + 1)) (2 * π / 3 + π) := by
      rw [show (fun u => planeTurnBy 2 (stackedCircles 1 u - !₂[1 / 2, 0])) =
        fun u => stackedCircles (1 + 1) (u + π) - !₂[1 / 2, 0] from
          funext fun u => turn_overlapping 1 u, deriv_sub_const,
        deriv_comp_add_const (stackedCircles (1 + 1))]
    have e2 : deriv (fun u => stackedCircles 1 u - !₂[1 / 2, 0]) s =
        deriv (stackedCircles 1) s := deriv_sub_const _
    have hd' := e1.symm.trans (hd.trans (congrArg (r • ·) e2))
    rw [LinearIndependent.pair_iff] at hli
    exact one_ne_zero (hli 1 (-r) (by rw [one_smul, neg_smul, hd']; exact add_neg_cancel _)).1

/-- A regular projection of a link invariant under a rotation about the vertical axis is a
periodic diagram of the same period. -/
theorem isRotationInvariant_of_isProjectionOf {n p : ℕ} {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L)
    (hL : L.IsRotationInvariant p) : D.IsRotationInvariant p :=
  hD.isRotationInvariant hL

/-- Period one asks only that the diagram avoids the origin. -/
theorem isRotationInvariant_one_iff {n : ℕ} (D : PlaneDiagram n) :
    D.IsRotationInvariant 1 ↔ ∀ i t, D i t ≠ 0 := by
  refine ⟨fun h => h.2.1, fun h => ⟨one_pos, h, fun i t => ⟨i, t, ?_, Iff.rfl, 1, one_pos, ?_⟩⟩⟩
  · ext j; fin_cases j <;> simp [planeTurnBy]
  · rw [one_smul]
    congr 1
    funext u
    ext j; fin_cases j <;> simp [planeTurnBy]

/-- The third turn moves the trefoil curve along itself by two thirds of its parameter circle. -/
theorem axisTurnBy_leftTrefoil (i : Fin 1) (u : ℝ) :
    Knot.axisTurnBy 3 (Knot.leftTrefoil i u) = Knot.leftTrefoil i (u + 4 * π / 3) := by
  have h3 : cos (3 * (u + 4 * π / 3)) = cos (3 * u) := by
    rw [show 3 * (u + 4 * π / 3) = 3 * u + (2 : ℕ) * (2 * π) by push_cast; ring,
      cos_add_nat_mul_two_pi]
  have h3' : sin (3 * (u + 4 * π / 3)) = sin (3 * u) := by
    rw [show 3 * (u + 4 * π / 3) = 3 * u + (2 : ℕ) * (2 * π) by push_cast; ring,
      sin_add_nat_mul_two_pi]
  have h2 : 2 * (u + 4 * π / 3) = (2 * u + 2 * π / 3) + (1 : ℕ) * (2 * π) := by push_cast; ring
  have c2 : cos (2 * (u + 4 * π / 3)) = cos (2 * u + 2 * π / 3) := by
    rw [h2, cos_add_nat_mul_two_pi]
  have s2 : sin (2 * (u + 4 * π / 3)) = sin (2 * u + 2 * π / 3) := by
    rw [h2, sin_add_nat_mul_two_pi]
  show Knot.axisTurnBy 3 (Knot.trefoilCurve u) = Knot.trefoilCurve (u + 4 * π / 3)
  ext j
  fin_cases j <;>
    simp [Knot.axisTurnBy, Knot.trefoilCurve, h3, h3', c2, s2] <;>
      simp only [cos_add, sin_add] <;> ring

/-- The trefoil curve is invariant under the third turn about the vertical axis. -/
theorem isRotationInvariant_leftTrefoil : Knot.leftTrefoil.IsRotationInvariant 3 := by
  refine ⟨by norm_num, ?_, fun i t =>
    ⟨i, t + 4 * π / 3, axisTurnBy_leftTrefoil i t, 1, one_pos, ?_⟩⟩
  · rintro i t ⟨hx, hy⟩
    change TrefoilProjection.x t = 0 at hx
    change TrefoilProjection.y t = 0 at hy
    have := TrefoilProjection.one_le_radius t
    simp only [TrefoilProjection.x, TrefoilProjection.y, mul_eq_zero] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      nlinarith [sin_sq_add_cos_sq (2 * t)]
  · rw [one_smul, show (fun u => Knot.axisTurnBy 3 (Knot.leftTrefoil i u)) =
      fun u => Knot.leftTrefoil i (u + 4 * π / 3) from funext (axisTurnBy_leftTrefoil i)]
    exact deriv_comp_add_const _ _ _

/-- Example. The standard trefoil diagram, a torus knot diagram of type `(2, 3)`, has period three;
it has no period two. -/
theorem isRotationInvariant_trefoilPlane :
    Example.trefoilPlane.IsRotationInvariant 3 ∧ ¬ Example.trefoilPlane.IsRotationInvariant 2 := by
  refine ⟨isRotationInvariant_of_isProjectionOf Example.trefoilPlane_isProjectionOf
    isRotationInvariant_leftTrefoil, ?_⟩
  rintro ⟨-, -, h⟩
  obtain ⟨j, s, hs, -⟩ := h 0 0
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hs
  simp [planeTurnBy, Example.trefoilPlane_apply, Example.trefoilPlaneCurve,
    TrefoilProjection.x] at h0
  have a := neg_one_le_cos (3 * s)
  have b := cos_le_one (3 * s)
  have c := neg_one_le_cos (2 * s)
  have e : cos (2 * s) = -1 ∧ cos (3 * s) = 1 := by
    constructor <;> nlinarith
  have h6 : cos (6 * s) = -1 ∧ cos (6 * s) = 1 := by
    constructor
    · rw [show 6 * s = 3 * (2 * s) by ring, cos_three_mul, e.1]; norm_num
    · rw [show 6 * s = 2 * (3 * s) by ring, cos_two_mul, e.2]; norm_num
  linarith [h6.1, h6.2]

/-- The picture `(2 + cos 4t) (cos 3t, sin 3t)` of the torus knot of type `(3, 4)`. -/
def torusCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(2 + cos (4 * t)) * cos (3 * t), (2 + cos (4 * t)) * sin (3 * t)]

theorem periodic_torusCurve : Function.Periodic torusCurve (2 * π) := by
  intro t
  simp only [torusCurve, show 4 * (t + 2 * π) = 4 * t + (4 : ℕ) * (2 * π) by push_cast; ring,
    show 3 * (t + 2 * π) = 3 * t + (3 : ℕ) * (2 * π) by push_cast; ring,
    cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

theorem deriv_torusCurve (t : ℝ) : deriv torusCurve t =
    !₂[-(4 * sin (4 * t)) * cos (3 * t) - 3 * (2 + cos (4 * t)) * sin (3 * t),
      -(4 * sin (4 * t)) * sin (3 * t) + 3 * (2 + cos (4 * t)) * cos (3 * t)] := by
  refine HasDerivAt.deriv ?_
  rw [Knot.hasDerivAt_euclidean_iff]
  have h4 := ((hasDerivAt_id t).const_mul (4 : ℝ))
  have h3 := ((hasDerivAt_id t).const_mul (3 : ℝ))
  intro j
  fin_cases j
  · have := (h4.cos.const_add 2).mul h3.cos
    simp only [id_eq] at this
    exact this.congr_deriv (by simp; ring)
  · have := (h4.cos.const_add 2).mul h3.sin
    simp only [id_eq] at this
    exact this.congr_deriv (by simp; ring)

/-- Two branches through one point of the picture have opposite, non-zero heights `sin 4t`. -/
theorem torusCurve_double_point {s t : ℝ} (h : torusCurve s = torusCurve t)
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * π)) :
    cos (4 * s) = cos (4 * t) ∧ cos (3 * s) = cos (3 * t) ∧ sin (3 * s) = sin (3 * t) ∧
      sin (4 * s) = -sin (4 * t) ∧ sin (4 * t) ≠ 0 := by
  have hx : (2 + cos (4 * s)) * cos (3 * s) = (2 + cos (4 * t)) * cos (3 * t) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have hy : (2 + cos (4 * s)) * sin (3 * s) = (2 + cos (4 * t)) * sin (3 * t) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  have ps := neg_one_le_cos (4 * s)
  have pt := neg_one_le_cos (4 * t)
  have hc : cos (4 * s) = cos (4 * t) := by
    have e : (2 + cos (4 * s)) ^ 2 = (2 + cos (4 * t)) ^ 2 := by
      calc (2 + cos (4 * s)) ^ 2 = ((2 + cos (4 * s)) * cos (3 * s)) ^ 2 +
            ((2 + cos (4 * s)) * sin (3 * s)) ^ 2 := by
            linear_combination -(2 + cos (4 * s)) ^ 2 * sin_sq_add_cos_sq (3 * s)
        _ = (2 + cos (4 * t)) ^ 2 := by
            rw [hx, hy]; linear_combination (2 + cos (4 * t)) ^ 2 * sin_sq_add_cos_sq (3 * t)
    nlinarith
  rw [hc] at hx hy
  have c3 := mul_left_cancel₀ (by linarith) hx
  have s3 := mul_left_cancel₀ (by linarith) hy
  have key : sin (4 * s) ≠ sin (4 * t) := fun e => hne (by
    obtain ⟨a, ha⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj c3 s3)
    obtain ⟨b, hb⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc e)
    exact ⟨b - a, by push_cast; linarith⟩)
  have hsq : sin (4 * s) ^ 2 = sin (4 * t) ^ 2 := by rw [sin_sq, sin_sq, hc]
  have hopp := (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_left key
  exact ⟨hc, c3, s3, hopp, fun h0 => key (by rw [hopp, h0, neg_zero])⟩

/-- The parameter `t` is at a double point of the picture. -/
def TorusCrossing (t : ℝ) : Prop :=
  ∃ u, torusCurve t = torusCurve u ∧ ¬ ∃ k : ℤ, t - u = k * (2 * π)

/-- The quarter turn moves the picture along itself by three quarters of the parameter circle. -/
theorem planeTurnBy_torusCurve (t : ℝ) :
    planeTurnBy 4 (torusCurve t) = torusCurve (t + 3 * π / 2) := by
  have c4 : cos (4 * (t + 3 * π / 2)) = cos (4 * t) := by
    rw [show 4 * (t + 3 * π / 2) = 4 * t + (3 : ℕ) * (2 * π) by push_cast; ring,
      cos_add_nat_mul_two_pi]
  have e : 3 * (t + 3 * π / 2) = (3 * t + 2 * π / 4) + (2 : ℕ) * (2 * π) := by push_cast; ring
  have c3 : cos (3 * (t + 3 * π / 2)) = cos (3 * t + 2 * π / 4) := by
    rw [e, cos_add_nat_mul_two_pi]
  have s3 : sin (3 * (t + 3 * π / 2)) = sin (3 * t + 2 * π / 4) := by
    rw [e, sin_add_nat_mul_two_pi]
  ext j
  fin_cases j <;> simp [planeTurnBy, torusCurve, c4, c3, s3] <;>
    simp only [cos_add, sin_add] <;> ring

theorem torusCrossing_add (t : ℝ) : TorusCrossing (t + 3 * π / 2) ↔ TorusCrossing t := by
  have step : ∀ t, TorusCrossing t → TorusCrossing (t + 3 * π / 2) := by
    rintro t ⟨u, hu, hne⟩
    exact ⟨u + 3 * π / 2, by rw [← planeTurnBy_torusCurve, hu, planeTurnBy_torusCurve],
      fun ⟨k, hk⟩ => hne ⟨k, by linarith⟩⟩
  refine ⟨fun h => ?_, step t⟩
  obtain ⟨u, hu, hne⟩ := step _ (step _ (step _ h))
  have e : t + 3 * π / 2 + 3 * π / 2 + 3 * π / 2 + 3 * π / 2 = t + (3 : ℕ) * (2 * π) := by
    push_cast; ring
  rw [e, periodic_torusCurve.nat_mul 3 t] at hu
  exact ⟨u, hu, fun ⟨k, hk⟩ => hne ⟨k + 3, by push_cast; linarith⟩⟩

/-- Example. The torus knot diagram of type `(3, 4)`, the strands alternating in height as
`sin 4t` does. -/
def torusDiagram : PlaneDiagram 1 where
  toFun _ := torusCurve
  contDiff' _ := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [torusCurve] <;> fun_prop
  periodic' _ := periodic_torusCurve
  deriv_ne_zero' _ t h := by
    rw [deriv_torusCurve] at h
    have a := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have b := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp at a b
    have q : 3 * (2 + cos (4 * t)) = 0 := by
      linear_combination cos (3 * t) * b - sin (3 * t) * a -
        3 * (2 + cos (4 * t)) * sin_sq_add_cos_sq (3 * t)
    linarith [neg_one_le_cos (4 * t)]
  transversal' i j s t h hne := by
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * π) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨c4, c3, s3, hopp, h0⟩ := torusCurve_double_point h hne'
    refine linearIndependent_of_planeDet_ne_zero ?_
    have hd : planeDet (deriv torusCurve s) (deriv torusCurve t) =
        24 * (2 + cos (4 * t)) * sin (4 * t) := by
      rw [deriv_torusCurve, deriv_torusCurve]
      simp [planeDet, c4, c3, s3, hopp]
      linear_combination 24 * (2 + cos (4 * t)) * sin (4 * t) * sin_sq_add_cos_sq (3 * t)
    rw [hd]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith [neg_one_le_cos (4 * t)])) h0
  no_triple' i j k s t u h h' := by
    by_contra hc
    simp only [SameParam, Subsingleton.elim i j, Subsingleton.elim j k, true_and, not_or] at hc
    obtain ⟨-, -, -, e1, h0⟩ := torusCurve_double_point h hc.1
    obtain ⟨-, -, -, e2, -⟩ := torusCurve_double_point h' hc.2.1
    obtain ⟨-, -, -, e3, h3⟩ := torusCurve_double_point (h.trans h') hc.2.2
    exact h3 (by linarith)
  IsOver _ t := TorusCrossing t ∧ 0 < sin (4 * t)
  isOver_periodic' _ t := by
    refine and_congr (exists_congr fun u => and_congr (by rw [periodic_torusCurve t])
      (not_congr ⟨?_, ?_⟩)) (by
        rw [show 4 * (t + 2 * π) = 4 * t + (4 : ℕ) * (2 * π) by push_cast; ring,
          sin_add_nat_mul_two_pi])
    · rintro ⟨k, hk⟩; exact ⟨k - 1, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by push_cast; linarith⟩
  isOver_crossing' i s h := by
    obtain ⟨⟨u, hu, hne⟩, -⟩ := h
    exact ⟨i, u, hu, fun h' => hne h'.2⟩
  isOver_xor' i j s t h hne := by
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * π) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨-, -, -, hopp, h0⟩ := torusCurve_double_point h hne'
    have cs : TorusCrossing s := ⟨t, h, hne'⟩
    have ct : TorusCrossing t :=
      ⟨s, h.symm, fun ⟨k, hk⟩ => hne' ⟨-k, by push_cast; linarith⟩⟩
    simp only [cs, ct, true_and, hopp]
    rcases lt_or_gt_of_ne h0 with h | h <;> simp [h, h.le]

/-- Example. The torus knot diagram of type `(3, 4)` has period four, and no period three. -/
theorem isRotationInvariant_torusDiagram :
    torusDiagram.IsRotationInvariant 4 ∧ ¬ torusDiagram.IsRotationInvariant 3 := by
  refine ⟨⟨by norm_num, fun i t h => ?_, fun i t =>
    ⟨i, t + 3 * π / 2, planeTurnBy_torusCurve t, ?_, 1, one_pos, ?_⟩⟩, ?_⟩
  · have a := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have b := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    have := neg_one_le_cos (4 * t)
    simp [torusDiagram, torusCurve] at a b
    rcases a with a | a <;> rcases b with b | b <;> nlinarith [sin_sq_add_cos_sq (3 * t)]
  · refine and_congr (torusCrossing_add t) ?_
    rw [show 4 * (t + 3 * π / 2) = 4 * t + (3 : ℕ) * (2 * π) by push_cast; ring,
      sin_add_nat_mul_two_pi]
  · rw [one_smul, show (fun u => planeTurnBy 4 (torusDiagram i u)) =
      fun u => torusDiagram i (u + 3 * π / 2) from funext fun u => planeTurnBy_torusCurve u]
    exact deriv_comp_add_const _ _ _
  · rintro ⟨-, -, h⟩
    obtain ⟨j, s, hs, -⟩ := h 0 0
    have a := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hs
    have b := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hs
    simp [planeTurnBy, torusDiagram, torusCurve] at a b
    have hc : cos (2 * π / 3) = -(1 / 2) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    have u := neg_one_le_cos (4 * s)
    have v := cos_le_one (4 * s)
    have hr : (2 + cos (4 * s)) ^ 2 = (3 : ℝ) ^ 2 := by
      linear_combination -(2 + cos (4 * s)) ^ 2 * sin_sq_add_cos_sq (3 * s) +
        (2 + 1) ^ 2 * sin_sq_add_cos_sq (2 * π / 3) -
        ((cos (2 * π / 3) * (2 + 1)) + (2 + cos (4 * s)) * cos (3 * s)) * a -
        ((sin (2 * π / 3) * (2 + 1)) + (2 + cos (4 * s)) * sin (3 * s)) * b
    have h4 : cos (4 * s) = 1 := by nlinarith
    rw [h4, hc] at a
    have h3 : cos (3 * s) = -(1 / 2) := by linarith
    have e1 : cos (12 * s) = 1 := by
      rw [show 12 * s = 3 * (4 * s) by ring, cos_three_mul, h4]; norm_num
    have e2 : cos (12 * s) = -(1 / 2) := by
      rw [show 12 * s = 2 * (2 * (3 * s)) by ring, cos_two_mul, cos_two_mul, h3]; norm_num
    linarith

end RotationSymmetrySanity

end Diagram

end
