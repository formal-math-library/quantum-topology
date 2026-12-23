/-
Tests for `Canon.Kontsevich.FinalFramedKnot`: the final framed Kontsevich integral of a framed
knot.
-/
import Canon.Kontsevich.FinalFramedKnot
import Canon.Kontsevich.Framed.Sanity
import Canon.Lemmas.Kontsevich.FramedHump
import Canon.Lemmas.Kontsevich.FramedKnotInvariant

/-!
# Tests for the final framed Kontsevich integral of a framed knot

* Link: on one component it is the final framed integral of links of the library.
* Quotient: multiplied by `Z^fr(H) ^ (c / 2)` it gives the framed integral back; for a Morse knot
  the exponent is the number of maxima of the height.
* Invariance: isotopic Morse knots with the same framing number have the same final framed
  integral, while their framed integrals differ in general: the hump and the round unknot.
* Values: the hump with framing zero gets the inverse of `Z^fr(H)`; the round unknot with framing
  `m` gets `exp (m Θ / 2) / Z^fr(H)`; the terms of degree zero and one of any framed knot, and
  the term of degree two of the unknot with framing zero.
* Framing: the framing number is determined by the final framed integral, and raising it by one
  multiplies by `exp (Θ / 2)`.
* Forgetting the diagrams with an isolated chord gives the final Kontsevich integral.
* It is not the framed integral; off Morse knots the stated default is taken.
-/

namespace Kontsevich

namespace FinalFramedKnotSanity

open scoped Manifold

open ChordDiagram

/-! ### Link with the final framed integral of links -/

/-- On a knot with framing number `w` the final framed integral is the final framed integral of
the library for links with one component. -/
theorem finalFramedKnotIntegral_eq_finalFramedIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (w : ℤ) :
    finalFramedKnotIntegral K w = finalFramedIntegral K fun _ => w :=
  (finalFramedIntegral_eq_mul K _).symm

/-! ### A true quotient -/

/-- Multiplied by `Z^fr(H) ^ (c / 2)`, the final framed integral gives the framed integral
back. -/
theorem finalFramedKnotIntegral_mul_pow
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (w : ℤ) :
    finalFramedKnotIntegral K w * framedIntegral hump 0 ^ (numCritical K 0 / 2)
      = framedIntegral K fun _ => w := by
  rw [finalFramedKnotIntegral_eq_finalFramedIntegral]
  exact FramedSanity.finalFramedIntegral_mul_pow K _

/-- On the source's domain nothing is rounded: for a framed Morse knot the exponent is the number
of the points of the knot at which the height has a local maximum. -/
theorem finalFramedKnotIntegral_mul_pow_of_isMorse
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) (w : ℤ) :
    finalFramedKnotIntegral K w
        * framedIntegral hump 0 ^ {p | ∃ t, K 0 t = p ∧ IsLocalMax (K.height 0) t}.ncard
      = framedIntegral K fun _ => w := by
  rw [finalFramedKnotIntegral_eq_finalFramedIntegral]
  exact FramedSanity.finalFramedIntegral_mul_pow_of_isMorse K hK _

/-! ### Invariance -/

/-- Isotopic Morse knots with the same framing number have the same final framed integral. -/
theorem finalFramedKnotIntegral_eq_of_isotopic
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsMorse) (hK' : K'.IsMorse) (h : K.IsotopicB K') (w : ℤ) :
    finalFramedKnotIntegral K w = finalFramedKnotIntegral K' w := by
  rw [finalFramedKnotIntegral_eq_finalFramedIntegral,
    finalFramedKnotIntegral_eq_finalFramedIntegral]
  exact finalFramedIntegral_eq_of_isotopic hK hK' h _

/-- The reason for the division: the hump and the round unknot are isotopic Morse knots, their
framed integrals for the framing zero are different, and their final framed integrals are the
same. -/
theorem finalFramedKnotIntegral_hump_eq_roundUnknot :
    hump.IsMorse ∧ roundUnknot.IsMorse ∧ hump.IsotopicB roundUnknot ∧
      framedIntegral hump 0 ≠ framedIntegral roundUnknot 0 ∧
      finalFramedKnotIntegral hump 0 = finalFramedKnotIntegral roundUnknot 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := FramedSanity.finalFramedIntegral_hump_eq_roundUnknot
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [finalFramedKnotIntegral_eq_finalFramedIntegral,
    finalFramedKnotIntegral_eq_finalFramedIntegral]
  exact h5

/-! ### Values -/

/-- The hump with framing zero, which has two maxima: its final framed integral is the inverse
of its framed integral. -/
theorem finalFramedKnotIntegral_hump :
    finalFramedKnotIntegral hump 0 = Ring.inverse (framedIntegral hump 0) := by
  rw [finalFramedKnotIntegral_eq_finalFramedIntegral]
  exact FramedSanity.finalFramedIntegral_hump

/-- The unknot with framing `m`, as the round unknot with one maximum: its final framed integral
is `exp (m Θ / 2)` divided by the framed integral of the hump. -/
theorem finalFramedKnotIntegral_roundUnknot (m : ℤ) :
    finalFramedKnotIntegral roundUnknot m * framedIntegral hump 0
      = framedIntegral.expTheta ((m : ℂ) / 2) := by
  rw [finalFramedKnotIntegral_eq_finalFramedIntegral,
    FramedSanity.finalFramedIntegral_roundUnknot, FramedSanity.framedIntegral_roundUnknot]

/-- The final framed integral of a framed knot begins with the diagram without chords. -/
theorem finalFramedKnotIntegral_apply_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (w : ℤ) :
    (finalFramedKnotIntegral K w 0 : Space ℂ 1) = 1 := by
  rw [finalFramedKnotIntegral_eq_finalFramedIntegral]
  exact finalFramedIntegral_apply_zero K _

/-- The coefficient of the diagram `Θ` with one chord is half the framing number: the term of
degree one of the final framed integral of a knot with framing number `w` is `w / 2` times
`Θ`. -/
theorem finalFramedKnotIntegral_apply_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (w : ℤ) :
    (finalFramedKnotIntegral K w 1 : Space ℂ 1)
      = ((w : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) := by
  rw [finalFramedKnotIntegral_eq_finalFramedIntegral]
  exact finalFramedIntegral_apply_one K _

/-- The term of degree two of the final framed integral of the unknot with framing zero: `1/24`
times the difference of the diagram of two chords side by side and the diagram of two crossing
chords. -/
theorem finalFramedKnotIntegral_roundUnknot_apply_two :
    (finalFramedKnotIntegral roundUnknot 0 2 : Space ℂ 1)
      = (1 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))
          - Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) := by
  rw [finalFramedKnotIntegral_eq_finalFramedIntegral]
  exact FramedSanity.finalFramedIntegral_roundUnknot_apply_two

/-! ### The framing -/

/-- The final framed integral of a knot determines its framing number. -/
theorem finalFramedKnotIntegral_injective
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Function.Injective (finalFramedKnotIntegral K) := by
  intro w w' h
  rw [finalFramedKnotIntegral_eq_finalFramedIntegral,
    finalFramedKnotIntegral_eq_finalFramedIntegral] at h
  exact congrFun (FramedSanity.finalFramedIntegral_knot_injective K h) 0

/-- Raising the framing number by one multiplies the final framed integral by `exp (Θ / 2)`. -/
theorem finalFramedKnotIntegral_add_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (w : ℤ) :
    finalFramedKnotIntegral K (w + 1)
      = finalFramedKnotIntegral K w * framedIntegral.expTheta (1 / 2) := by
  have h := FramedSanity.finalFramedIntegral_update K (fun _ => w) 0
  have hu : Function.update (fun _ : Fin 1 => w) 0 (w + 1) = fun _ => w + 1 := by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  rw [hu, ← Space.Completed.mul_eq_connectedSum] at h
  rw [finalFramedKnotIntegral_eq_finalFramedIntegral,
    finalFramedKnotIntegral_eq_finalFramedIntegral, h, mul_comm]

/-! ### The unframed integral -/

/-- Forgetting the diagrams with an isolated chord turns the final framed integral of a framed
Morse knot into its final Kontsevich integral, whatever the framing. -/
theorem toReduced_finalFramedKnotIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) (w : ℤ) :
    Space.Completed.toReduced ℂ 1 (finalFramedKnotIntegral K w) = finalIntegral K := by
  rw [finalFramedKnotIntegral_eq_finalFramedIntegral]
  exact FramedSanity.toReduced_finalFramedIntegral K hK _

/-! ### What it is not -/

/-- The final framed integral is not the framed integral: on the hump with framing zero the two
differ. -/
theorem finalFramedKnotIntegral_hump_ne_framedIntegral :
    finalFramedKnotIntegral hump 0 ≠ framedIntegral hump 0 := by
  rw [finalFramedKnotIntegral_hump]
  intro h
  apply framedIntegral_hump_pow_ne_one (n := 2) two_ne_zero
  rw [pow_two]
  nth_rewrite 1 [← h]
  exact Ring.inverse_mul_cancel _ isUnit_framedIntegral_hump

/-- The stated default off the source's domain: the circle of the horizontal plane is not a Morse
knot, the number of its critical points is read as zero, and the formula divides by nothing. -/
theorem finalFramedKnotIntegral_unknot (w : ℤ) :
    ¬ Knot.unknot.IsMorse ∧
      finalFramedKnotIntegral Knot.unknot w = framedIntegral Knot.unknot fun _ => w := by
  obtain ⟨h1, h2⟩ := FramedSanity.finalFramedIntegral_unknot fun _ => w
  exact ⟨h1, by rw [finalFramedKnotIntegral_eq_finalFramedIntegral, h2]⟩

end FinalFramedKnotSanity

end Kontsevich
