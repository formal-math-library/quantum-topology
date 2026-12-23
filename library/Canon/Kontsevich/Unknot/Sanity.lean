/-
Tests for `Canon.Kontsevich.Unknot`: the Kontsevich integral of the unknot.
-/
import Canon.Kontsevich.Unknot
import Canon.Lemmas.Kontsevich.HumpUnique
import Canon.Lemmas.Kontsevich.TrefoilDegreeTwo
import Canon.Lemmas.Kontsevich.KnotInvariant

/-!
# Tests for the Kontsevich integral of the unknot

* The hump is a Morse knot, isotopic to the plane circle, with four critical points of the
  height, two more than the round circle in a vertical plane.
* `I(O)` is the two-sided inverse of `Z(H)`, and the only one.
* The curve that draws the hump does not matter: every Morse knot isotopic to the unknot with
  four critical points gives the same series.
* `I(O)` is the value of the final Kontsevich integral on every knot isotopic to the unknot,
  for instance on the hump, on the round circle and on the circle of the horizontal plane; the
  final integral of a Morse knot is `Z(K) · I(O) ^ (c / 2)`, and the normalised integral times
  `I(O)` is the final integral.
* Values: `I(O) = 1 - (1/24) X + ⋯` with `X` the diagram of two crossing chords. So `I(O)` is
  not one, it is neither `Z(H)` nor the Kontsevich integral of the round circle, and the final
  integral of the trefoil is different from it.
-/

namespace Kontsevich

namespace UnknotSanity

open scoped Manifold

open ChordDiagram

/-- The hump is a Morse knot isotopic to the plane circle, and the height has four critical
points on it, against two on the round circle of a vertical plane. -/
theorem hump_isMorse_isotopic_numCritical :
    hump.IsMorse ∧ Knot.unknot.IsotopicB hump ∧ numCritical hump 0 = 4 ∧
      numCritical roundUnknot 0 = 2 :=
  ⟨Invariance.isMorse_hump, Invariance.unknot_isotopic_hump, Invariance.numCritical_hump,
    numCritical_roundUnknot⟩

/-- `I(O) · Z(H) = 1`. -/
theorem unknotIntegral_mul_integral_hump : unknotIntegral * integral hump = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_integral hump)

/-- `Z(H) · I(O) = 1`. -/
theorem integral_hump_mul_unknotIntegral : integral hump * unknotIntegral = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_integral hump)

/-- `I(O)` is the only series whose product with `Z(H)` is one. -/
theorem mul_integral_hump_eq_one_iff (x : Completed ℂ 1) :
    x * integral hump = 1 ↔ x = unknotIntegral := by
  constructor
  · intro h
    rw [← mul_one x, ← integral_hump_mul_unknotIntegral, ← mul_assoc, h, one_mul]
  · rintro rfl
    exact unknotIntegral_mul_integral_hump

/-- The curve that draws the hump does not matter: `I(O)` is the inverse of the Kontsevich
integral of every Morse knot that is isotopic to the unknot and has four critical points of the
height. -/
theorem unknotIntegral_eq_inverse_integral
    {U : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hU : U.IsMorse)
    (h : Knot.unknot.IsotopicB U) (hc : numCritical U 0 = 4) :
    unknotIntegral = Ring.inverse (integral U) := by
  rw [integral_eq_integral_hump hU (h.symm.trans Invariance.unknot_isotopic_hump) hc]
  rfl

/-- The final Kontsevich integral of a knot is `Z(K) · I(O) ^ (c / 2)`, with `c` the number of
critical points of the height. -/
theorem finalIntegral_eq_integral_mul_pow
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    finalIntegral K = integral K * unknotIntegral ^ (numCritical K 0 / 2) :=
  Invariance.finalIntegral_knot hK

/-- The final Kontsevich integral of the hump is `I(O)`. -/
theorem finalIntegral_hump : finalIntegral hump = unknotIntegral := by
  rw [finalIntegral_eq_integral_mul_pow Invariance.isMorse_hump, Invariance.numCritical_hump]
  have h := integral_hump_mul_unknotIntegral
  have e : (4 / 2 : ℕ) = 1 + 1 := rfl
  rw [e, pow_succ, pow_one, ← mul_assoc, h, one_mul]

/-- `I(O)` is the value of the final Kontsevich integral on every knot isotopic to the unknot,
in Morse position or not. -/
theorem finalIntegral_eq_unknotIntegral
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Knot.unknot.IsotopicB K) : finalIntegral K = unknotIntegral := by
  rw [← finalIntegral_hump]
  exact finalIntegral_eq_of_isotopicB (h.symm.trans Invariance.unknot_isotopic_hump)

/-- The final Kontsevich integral of the circle of the horizontal plane, which is not in Morse
position, is `I(O)`. -/
theorem finalIntegral_unknot : finalIntegral Knot.unknot = unknotIntegral :=
  finalIntegral_eq_unknotIntegral (Knot.Link.IsotopicB.refl _)

/-- The final Kontsevich integral of the round circle of a vertical plane is `I(O)`, while its
Kontsevich integral is one. -/
theorem finalIntegral_roundUnknot :
    finalIntegral roundUnknot = unknotIntegral ∧ integral roundUnknot = 1 :=
  ⟨finalIntegral_eq_unknotIntegral Invariance.unknot_isotopic_roundUnknot,
    Invariance.integral_roundUnknot⟩

/-- The normalised integral of a knot, the one that is one on the unknot, times `I(O)` is its
final integral. -/
theorem normalizedIntegral_mul_unknotIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    normalizedIntegral K * unknotIntegral = finalIntegral K := by
  rw [normalizedIntegral_eq_integral_hump_mul, mul_comm (integral hump), mul_assoc,
    integral_hump_mul_unknotIntegral, mul_one]

/-- `I(O)` begins with the diagram without chords. -/
theorem unknotIntegral_apply_zero : (unknotIntegral 0 : ReducedSpace ℂ 1) = 1 :=
  (inverse_apply_of_low (integral_knot_apply_zero hump) (integral_knot_apply_one hump)).1

/-- `I(O)` has no term of degree one. -/
theorem unknotIntegral_apply_one : (unknotIntegral 1 : ReducedSpace ℂ 1) = 0 :=
  (inverse_apply_of_low (integral_knot_apply_zero hump) (integral_knot_apply_one hump)).2.1

/-- The term of degree two of `I(O)` is `-1/24` times the diagram of two crossing chords. -/
theorem unknotIntegral_apply_two :
    (unknotIntegral 2 : ReducedSpace ℂ 1) =
      (-1 / 24 : ℂ) • ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  have h := (inverse_apply_of_low (integral_knot_apply_zero hump)
    (integral_knot_apply_one hump)).2.2
  rw [integral_hump_apply_two, ← neg_smul] at h
  rw [show (-1 / 24 : ℂ) = -(1 / 24) by ring]
  exact h

/-- The term of degree two of `I(O)` is not zero. -/
theorem unknotIntegral_apply_two_ne_zero : (unknotIntegral 2 : ReducedSpace ℂ 1) ≠ 0 := by
  rw [unknotIntegral_apply_two]
  exact smul_ne_zero (by norm_num) (ReducedSpace.of_cross_ne_zero ℂ (by decide))

/-- `I(O)` is not the unit of the algebra. -/
theorem unknotIntegral_ne_one : unknotIntegral ≠ 1 := by
  intro h
  apply unknotIntegral_apply_two_ne_zero
  rw [h, Completed.one_apply, if_neg (by norm_num)]

/-- The Kontsevich integral of the round circle of a vertical plane, an unknot with two critical
points, is not `I(O)`. -/
theorem integral_roundUnknot_ne_unknotIntegral : integral roundUnknot ≠ unknotIntegral := by
  rw [Invariance.integral_roundUnknot]
  exact fun h => unknotIntegral_ne_one h.symm

/-- The Kontsevich integral of the hump itself is not `I(O)`: the terms of degree two are
opposite and not zero. -/
theorem integral_hump_ne_unknotIntegral : integral hump ≠ unknotIntegral := by
  intro h
  have h2 : (integral hump 2 : ReducedSpace ℂ 1) = (unknotIntegral 2 : ReducedSpace ℂ 1) := by
    rw [h]
  rw [unknotIntegral_apply_two, integral_hump_apply_two, ← sub_eq_zero, ← sub_smul] at h2
  exact (smul_ne_zero (by norm_num) (ReducedSpace.of_cross_ne_zero ℂ (by decide))) h2

/-- The final Kontsevich integral of the left trefoil is not `I(O)`: the trefoil is told from
the unknot. -/
theorem finalIntegral_leftTrefoil_ne_unknotIntegral :
    finalIntegral Knot.leftTrefoil ≠ unknotIntegral := by
  rw [← finalIntegral_hump]
  exact finalIntegral_leftTrefoil_ne_hump

end UnknotSanity

end Kontsevich
