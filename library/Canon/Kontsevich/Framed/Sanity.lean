/-
Tests for `Canon.Kontsevich.Framed`: the series `exp (z Θ)`, the framed integral and its terms of
low degree, the framing formula, the final framed integral.
-/
import Canon.Kontsevich.Framed
import Canon.Kontsevich.Integral.Sanity
import Canon.ChordDiagram.Deframing.Sanity
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.MorseExtension
import Canon.Lemmas.ChordDiagram.OrderCount
import Canon.Lemmas.ChordDiagram.PrimitiveInclusion
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Kontsevich.FinalFramedKnot
import Canon.Kontsevich.FramedLink
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Lemmas.Kontsevich.Wheels.Unknot
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.ConnectedSumUnique

/-!
# Tests for the framed Kontsevich integral

* The series `exp (z Θ)`: its first terms, the exponential law, its description by the
  exponential of the graded completion, and its image among unframed diagrams, which is one.
* The framed integral: it lifts the Kontsevich integral, for framing zero it is the lift given by
  the deframing operator, for a knot it is `Z(K) · exp (w Θ / 2)`, where `Z(K)` is lifted by the
  only homomorphism of algebras that is the identity on primitive elements, and the deframing
  operator multiplies it by `exp (- w Θ / 2)`, raising the framing of a
  component by one multiplies by `exp (Θ / 2)` along its circle, and the terms of degree at most
  two of a knot and the term of degree one of a Hopf link are computed; the round unknot with
  framing `m` has the value `exp (m Θ / 2)`.
* The final framed integral: the framed integral of the hump is invertible, for a knot the final
  integral is a true quotient, it lifts the final Kontsevich integral, it obeys the same framing
  formula, its terms of degree at most one are those of the framed integral, and on the hump with
  framing zero it is the inverse of the framed integral. For a Morse knot the power of the hump
  is the number of maxima; on the horizontal circle, which is not Morse, the default is taken.
  The hump and the round unknot, isotopic knots with different framed integrals, have the same
  final framed integral, whose term of degree two is computed. On the empty link the final
  framed integral is the diagram without chords.
* Isotopy: the final framed integrals of isotopic Morse links with the same framing numbers are
  equal, so every framed link, in any position, has exactly one value, taken by all the Morse
  links isotopic to it; it is the integral of framed links of the library. The value of every
  Morse unknot with every framing.
* It is the lift of the final Kontsevich integral with `exp (w i Θ / 2)` on each circle, and it is
  not multiplicative for the connected sum of knots.
-/

namespace Kontsevich

namespace FramedSanity

open scoped Manifold

open ChordDiagram

variable {n : ℕ}

/-! ### The series `exp (z Θ)` -/

/-- The terms of the series `exp (z Θ)`. -/
theorem expTheta_apply (z : ℂ) (d : ℕ) :
    (framedIntegral.expTheta z d : Space ℂ 1)
      = (z ^ d / (d.factorial : ℂ)) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d :=
  rfl

/-- The series `exp (z Θ)` begins with the diagram without chords. -/
theorem expTheta_apply_zero (z : ℂ) : (framedIntegral.expTheta z 0 : Space ℂ 1) = 1 := by
  rw [expTheta_apply, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]

/-- The term of degree one of `exp (z Θ)` is `z Θ`. -/
theorem expTheta_apply_one (z : ℂ) :
    (framedIntegral.expTheta z 1 : Space ℂ 1)
      = z • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) := by
  rw [expTheta_apply, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]

/-- The term of degree two of `exp (z Θ)` is `z² / 2 Θ²`. -/
theorem expTheta_apply_two (z : ℂ) :
    (framedIntegral.expTheta z 2 : Space ℂ 1)
      = (z ^ 2 / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ 2 := by
  rw [expTheta_apply, Nat.factorial_two, Nat.cast_ofNat]

/-- The series `exp (0 Θ)` is the unit. -/
theorem expTheta_zero : framedIntegral.expTheta 0 = 1 := by
  funext d
  apply Subtype.ext
  rw [expTheta_apply, Space.Completed.one_apply]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [if_pos rfl, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  · rw [if_neg hd.ne', zero_pow hd.ne', zero_div, zero_smul]

/-- The series `exp (z Θ)` is the exponential, in the graded completion of the algebra of chord
diagrams, of the element `z Θ` of degree one. -/
theorem equivGradedCompletion_expTheta (z : ℂ) :
    Space.Completed.equivGradedCompletion (framedIntegral.expTheta z)
      = GradedCompletion.exp (GradedCompletion.ofHomogeneous (Space.degree ℂ 1) 1
          ⟨z • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)),
            Submodule.smul_mem _ _ (by simpa using Space.theta_pow_mem_degree ℂ 1)⟩) := by
  refine GradedCompletion.ext fun d => ?_
  rw [Space.Completed.component_equivGradedCompletion,
    GradedCompletion.component_exp_ofHomogeneous_one, expTheta_apply, smul_pow, smul_smul]
  congr 1
  rw [eq_ratCast, Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul]

/-- The exponential law: `exp ((z + z') Θ) = exp (z Θ) · exp (z' Θ)`. -/
theorem expTheta_add (z z' : ℂ) :
    framedIntegral.expTheta (z + z') = framedIntegral.expTheta z * framedIntegral.expTheta z' := by
  apply (Space.Completed.equivGradedCompletion (R := ℂ)).injective
  rw [map_mul, equivGradedCompletion_expTheta, equivGradedCompletion_expTheta,
    equivGradedCompletion_expTheta, ← GradedCompletion.exp_add]
  · rw [← map_add]
    congr 2
    exact Subtype.ext (add_smul z z' _)
  · rw [GradedCompletion.component_ofHomogeneous, if_neg zero_ne_one]
  · rw [GradedCompletion.component_ofHomogeneous, if_neg zero_ne_one]
  · exact Commute.all _ _

/-- Among unframed chord diagrams the series `exp (z Θ)` becomes the unit: all the positive
powers of `Θ` have an isolated chord. -/
theorem toReduced_expTheta (z : ℂ) :
    Space.Completed.toReduced ℂ 1 (framedIntegral.expTheta z) = 1 := by
  funext d
  apply Subtype.ext
  rw [Space.Completed.toReduced_apply, expTheta_apply, map_smul, Completed.one_apply]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [if_pos rfl, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
      Space.toReduced_one]
  · rw [if_neg hd.ne', Space.toReduced_theta_pow ℂ hd.ne', smul_zero]

/-! ### The lift of a series of unframed diagrams -/

/-- The terms of the lift are the images of the terms under the section induced by the deframing
operator. -/
theorem toFramed_apply (x : Completed ℂ n) (d : ℕ) :
    (framedIntegral.toFramed x d : Space ℂ n) = unframedSection ℂ n (x d) :=
  rfl

/-- The lift is a section of the projection onto the series of unframed diagrams. -/
theorem toReduced_toFramed (x : Completed ℂ n) :
    Space.Completed.toReduced ℂ n (framedIntegral.toFramed x) = x := by
  funext d
  apply Subtype.ext
  rw [Space.Completed.toReduced_apply, toFramed_apply, toReduced_unframedSection]

/-! ### The framed integral -/

/-- A Hopf link of two round circles in perpendicular vertical planes: `s ↦ (cos s, 0, sin s)`
and `s ↦ (0, cos s, 1 + sin s)`. -/
noncomputable def roundHopf :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff
    (fun i => ![fun s => !₂[Real.cos s, 0, Real.sin s],
      fun s => !₂[0, Real.cos s, 1 + Real.sin s]] i)
    morseHopf.contDiff morseHopf.periodic morseHopf.deriv_ne_zero morseHopf.injective'

/-- Taking connected sums with the unit along the circles of a list changes nothing. -/
theorem foldr_connectedSum_one (l : List (Fin n)) (x : Space.Completed ℂ n) :
    l.foldr (fun i y => Space.Completed.connectedSum i 1 y) x = x := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, Space.Completed.connectedSum_one]

/-- For framing zero the framed integral is the Kontsevich integral, lifted to the series of
chord diagrams by the section that the deframing operator induces. -/
theorem framedIntegral_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    framedIntegral L 0 = framedIntegral.toFramed (integral L) := by
  unfold framedIntegral
  simp only [Pi.zero_apply, Int.cast_zero, zero_div, expTheta_zero]
  exact foldr_connectedSum_one _ _

/-- The framed integral lifts the Kontsevich integral: forgetting the diagrams with an isolated
chord gives the Kontsevich integral back, for every framing. -/
theorem toReduced_framedIntegral
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : Fin n → ℤ) :
    Space.Completed.toReduced ℂ n (framedIntegral L w) = integral L := by
  unfold framedIntegral
  rw [Space.Completed.toReduced_foldr_connectedSum]
  simp only [toReduced_expTheta, Completed.connectedSum_one, toReduced_toFramed]
  induction List.finRange n with
  | nil => rfl
  | cons a l ih => exact ih

/-- For a knot `K` with framing number `w` the framed integral is `Z(K) · exp (w Θ / 2)`, where
`Z(K)` is lifted by the section that the deframing operator induces. -/
theorem framedIntegral_knot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    framedIntegral K w
      = framedIntegral.toFramed (integral K) * framedIntegral.expTheta ((w 0 : ℂ) / 2) := by
  rw [mul_comm]
  rfl

/-- Exactly one homomorphism of algebras `ι` from the unframed chord diagrams on a circle to the
chord diagrams modulo the four-term relations is the identity on primitive elements, that is, sends
the class of every primitive element `x` of degree at least two back to `x`. In degree one the only
primitive elements are the multiples of `Θ`, whose classes vanish. -/
theorem existsUnique_inclusion :
    ∃! ι : ReducedSpace ℂ 1 →ₐ[ℂ] Space ℂ 1, ∀ n, 2 ≤ n → ∀ x ∈ Space.degree ℂ 1 n,
      Bialgebra.IsPrimitiveElem ℂ x → ι (Space.toReduced ℂ 1 x) = x :=
  ComparisonTheorems.PrimitiveInclusion.existsUnique_algHom ℂ

/-- The framed integral of a knot as Chmutov and Duzhin define it. Let `ι` be the homomorphism of
algebras from unframed chord diagrams to chord diagrams modulo the four-term relations that is the
identity on primitive elements. For a knot `K` with framing number `w` the framed integral is
`exp (w Θ / 2) · Z(K)`, where the Kontsevich integral `Z(K)` is read among the series of chord
diagrams modulo the four-term relations by applying `ι` to each of its terms. -/
theorem framedIntegral_knot_eq_expTheta_mul_inclusion {ι : ReducedSpace ℂ 1 →ₐ[ℂ] Space ℂ 1}
    (hι : ∀ n, 2 ≤ n → ∀ x ∈ Space.degree ℂ 1 n,
      Bialgebra.IsPrimitiveElem ℂ x → ι (Space.toReduced ℂ 1 x) = x)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    ∃ Z : Space.Completed ℂ 1, (∀ d, (Z d : Space ℂ 1) = ι (integral K d)) ∧
      framedIntegral K w = framedIntegral.expTheta ((w 0 : ℂ) / 2) * Z :=
  ⟨framedIntegral.toFramed (integral K),
    fun d => (ComparisonTheorems.PrimitiveInclusion.eq_unframedSection hι (integral K d)).symm, rfl⟩

/-- The source's formula for the deframing operator on the framed integral of a knot: the
projection onto unframed diagrams followed by the section that the operator induces sends the
framed integral of a knot with framing number `w` to itself times `exp (- w Θ / 2)`. -/
theorem toFramed_toReduced_framedIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    framedIntegral.toFramed (Space.Completed.toReduced ℂ 1 (framedIntegral K w))
      = framedIntegral K w * framedIntegral.expTheta (-((w 0 : ℂ) / 2)) := by
  rw [toReduced_framedIntegral, framedIntegral_knot, mul_assoc, ← expTheta_add, add_neg_cancel,
    expTheta_zero, mul_one]

/-- The same formula, term by term, for the deframing operator `p` itself: `p` sends every term
of the framed integral of a knot with framing number `w` to the term of the same degree of the
framed integral times `exp (- w Θ / 2)`. -/
theorem deframe_framedIntegral_knot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) (d : ℕ) :
    deframe ℂ 1 (framedIntegral K w d : Space ℂ 1)
      = ((framedIntegral K w * framedIntegral.expTheta (-((w 0 : ℂ) / 2))) d : Space ℂ 1) := by
  rw [← toFramed_toReduced_framedIntegral, toFramed_apply, Space.Completed.toReduced_apply,
    unframedSection_toReduced]

/-- The circles of a link may be treated in any order. -/
theorem foldr_connectedSum_eq_framedIntegral
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : Fin n → ℤ) {l : List (Fin n)} (h : l.Perm (List.finRange n)) :
    l.foldr
        (fun i x => Space.Completed.connectedSum i (framedIntegral.expTheta ((w i : ℂ) / 2)) x)
        (framedIntegral.toFramed (integral L))
      = framedIntegral L w :=
  Space.Completed.foldr_connectedSum_perm (fun i => framedIntegral.expTheta ((w i : ℂ) / 2)) h _

/-- The framing formula: raising the framing number of the `i`-th component by one multiplies the
framed integral by `exp (Θ / 2)` along the `i`-th circle. -/
theorem framedIntegral_update
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : Fin n → ℤ) (i : Fin n) :
    framedIntegral L (Function.update w i (w i + 1))
      = Space.Completed.connectedSum i (framedIntegral.expTheta (1 / 2)) (framedIntegral L w) := by
  unfold framedIntegral
  have h : ∀ j, framedIntegral.expTheta (((Function.update w i (w i + 1) j : ℤ) : ℂ) / 2)
      = framedIntegral.expTheta ((w j : ℂ) / 2)
        * (if j = i then framedIntegral.expTheta (1 / 2) else 1) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, if_pos rfl, ← expTheta_add]
      congr 1
      push_cast
      ring
    · rw [Function.update_of_ne hj, if_neg hj, mul_one]
  simp only [h]
  rw [Space.Completed.foldr_connectedSum_mul (fun j => framedIntegral.expTheta ((w j : ℂ) / 2))
      (fun j => if j = i then framedIntegral.expTheta (1 / 2) else 1),
    Space.Completed.foldr_connectedSum_ite, Space.Completed.foldr_connectedSum_comm]

/-- The framed integral of a knot begins with the diagram without chords. -/
theorem framedIntegral_knot_apply_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) : (framedIntegral K w 0 : Space ℂ 1) = 1 := by
  rw [framedIntegral_knot, Space.Completed.mul_apply_zero, toFramed_apply,
    integral_knot_apply_zero, unframedSection_one, expTheta_apply_zero, one_mul]

/-- The term of degree one of the framed integral of a knot with framing number `w` is
`w / 2` times the diagram `Θ` with one chord. -/
theorem framedIntegral_knot_apply_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    (framedIntegral K w 1 : Space ℂ 1)
      = ((w 0 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) := by
  rw [framedIntegral_knot, Space.Completed.mul_apply_one, toFramed_apply, toFramed_apply,
    integral_knot_apply_zero, integral_knot_apply_one, unframedSection_one, map_zero,
    expTheta_apply_zero, expTheta_apply_one, one_mul, zero_mul, add_zero]

/-- The term of degree two of the framed integral of a knot with framing number `w` is the lift
of the term of degree two of its Kontsevich integral plus `w² / 8` times `Θ²`. -/
theorem framedIntegral_knot_apply_two
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    (framedIntegral K w 2 : Space ℂ 1)
      = unframedSection ℂ 1 (integral K 2)
        + ((w 0 : ℂ) ^ 2 / 8) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ 2 := by
  rw [framedIntegral_knot, Space.Completed.mul_apply_two, toFramed_apply, toFramed_apply,
    toFramed_apply, integral_knot_apply_zero, integral_knot_apply_one, unframedSection_one,
    map_zero, expTheta_apply_zero, expTheta_apply_two, one_mul, zero_mul, add_zero, mul_one,
    add_comm]
  congr 2
  ring

/-- The framed integral of a knot determines the framing number. -/
theorem framedIntegral_knot_injective
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {w w' : Fin 1 → ℤ} (h : framedIntegral K w = framedIntegral K w') : w = w' := by
  have h1 := congrArg (fun x : Space.Completed ℂ 1 => Space.orderCount ℂ 1 1 (x 1 : Space ℂ 1)) h
  simp only [framedIntegral_knot_apply_one, map_smul, Space.orderCount_of,
    OnCircles.order_theta, if_pos, smul_eq_mul, mul_one] at h1
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have h2 : (w 0 : ℂ) = (w' 0 : ℂ) := by linear_combination 2 * h1
  exact_mod_cast h2

/-- For a knot with framing number different from zero the framed integral is not the lift of
the Kontsevich integral. -/
theorem framedIntegral_ne_toFramed
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {w : Fin 1 → ℤ} (hw : w 0 ≠ 0) :
    framedIntegral K w ≠ framedIntegral.toFramed (integral K) := by
  rw [← framedIntegral_zero]
  intro h
  exact hw (congrFun (framedIntegral_knot_injective K h) 0)

/-- The term of degree one of the framed integral of the Hopf link of two vertical circles, with
framing numbers `w 0` and `w 1`: minus the chord joining the two circles, which comes from the
Kontsevich integral, plus `w i / 2` times the chord with both feet on the `i`-th circle. Each
component carries its own framing on its own circle. -/
theorem framedIntegral_roundHopf_apply_one (w : Fin 2 → ℤ) :
    (framedIntegral roundHopf w 1 : Space ℂ 2)
      = -Space.of ℂ (OnCircles.mk ![[0], [0]] (by decide))
        + ((w 0 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0], []] (by decide))
        + ((w 1 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[], [0, 0]] (by decide)) := by
  have hZ0 : (framedIntegral.toFramed (integral roundHopf) 0 : Space ℂ 2)
      = Space.of ℂ (OnCircles.mk (fun _ => []) isCode_empty) := by
    rw [toFramed_apply, integral_apply_zero, unframedSection_of_empty]
  have hZ1 : (framedIntegral.toFramed (integral roundHopf) 1 : Space ℂ 2)
      = -Space.of ℂ (OnCircles.mk ![[0], [0]] (by decide)) := by
    rw [toFramed_apply]
    have h := IntegralSanity.integral_roundHopf_apply_one
    have h' : (integral roundHopf 1 : ReducedSpace ℂ 2)
        = -ReducedSpace.of ℂ (OnCircles.mk ![[0], [0]] (by decide)) := h
    rw [h', map_neg, unframedSection_of,
      OnCircles.isolateSum_mk_of_selfLetters_eq_empty ℂ _ (by decide)]
  have h0 : Space.connectedSum (0 : Fin 2)
      (Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)))
      (Space.of ℂ (OnCircles.mk (fun _ => []) isCode_empty))
      = Space.of ℂ (OnCircles.mk ![[0, 0], []] (by decide)) := by
    rw [Space.connectedSum_of_mk_eq_of]
    congr 1
    decide
  have h1 : Space.connectedSum (1 : Fin 2)
      (Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)))
      (Space.of ℂ (OnCircles.mk (fun _ => []) isCode_empty))
      = Space.of ℂ (OnCircles.mk ![[], [0, 0]] (by decide)) := by
    rw [Space.connectedSum_of_mk_eq_of]
    congr 1
    decide
  have hl : List.finRange 2 = [0, 1] := rfl
  unfold framedIntegral
  rw [hl, List.foldr_cons, List.foldr_cons, List.foldr_nil,
    Space.Completed.connectedSum_apply_one, Space.Completed.connectedSum_apply_one,
    Space.Completed.connectedSum_apply_zero, hZ0, hZ1, expTheta_apply_zero, expTheta_apply_zero,
    expTheta_apply_one, expTheta_apply_one, Space.one_eq_of, Space.connectedSum_of_empty,
    Space.connectedSum_of_empty, Space.connectedSum_of_empty, LinearMap.map_smul₂,
    LinearMap.map_smul₂, h0, h1]
  abel

/-! ### The final framed integral -/

/-- The framed integral of the hump with framing zero is invertible, so that dividing by it makes
sense. -/
theorem isUnit_framedIntegral_hump : IsUnit (framedIntegral hump 0) :=
  Space.Completed.isUnit_of_apply_zero _ (framedIntegral_knot_apply_zero hump 0)

/-- The hump has two maxima. -/
theorem numMaxima_hump : finalIntegral.numMaxima hump 0 = 2 := by
  unfold finalIntegral.numMaxima
  rw [numCritical_of_height_eq_humpHeight hump rfl]

/-- The round unknot has one maximum. -/
theorem numMaxima_roundUnknot : finalIntegral.numMaxima roundUnknot 0 = 1 := by
  unfold finalIntegral.numMaxima
  rw [numCritical_roundUnknot]

/-- For a knot the final framed integral is `Z^fr(K) / Z^fr(H) ^ (c / 2)` in the completed
algebra of chord diagrams, where `c` is the number of critical points of the knot. -/
theorem finalFramedIntegral_knot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    finalFramedIntegral K w
      = framedIntegral K w * Ring.inverse (framedIntegral hump 0) ^ (numCritical K 0 / 2) := by
  rw [mul_comm]
  rfl

/-- The final framed integral of a knot is a true quotient: multiplied by `Z^fr(H) ^ (c / 2)` it
gives the framed integral back. -/
theorem finalFramedIntegral_mul_pow
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    finalFramedIntegral K w * framedIntegral hump 0 ^ (numCritical K 0 / 2)
      = framedIntegral K w := by
  rw [finalFramedIntegral_knot, mul_assoc, ← mul_pow,
    Ring.inverse_mul_cancel _ isUnit_framedIntegral_hump, one_pow, mul_one]

/-- On the source's domain nothing is rounded: for a framed Morse knot `K` the final framed
integral is the framed integral divided by the framed integral of the hump to the power the
number of the points of `K` at which the height has a local maximum. -/
theorem finalFramedIntegral_mul_pow_of_isMorse
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) (w : Fin 1 → ℤ) :
    finalFramedIntegral K w
        * framedIntegral hump 0 ^ {p | ∃ t, K 0 t = p ∧ IsLocalMax (K.height 0) t}.ncard
      = framedIntegral K w := by
  have h := finalFramedIntegral_mul_pow K w
  rwa [IntegralSanity.numCritical_eq_two_mul_ncard_isLocalMax K hK 0,
    Nat.mul_div_cancel_left _ two_pos] at h

/-- The stated default outside the source's domain: the circle of the horizontal plane is not a
Morse knot, every point of it is critical, the number of critical points is read as zero, and
the formula divides by nothing: it returns the framed integral. -/
theorem finalFramedIntegral_unknot (w : Fin 1 → ℤ) :
    ¬ Knot.unknot.IsMorse ∧ finalFramedIntegral Knot.unknot w = framedIntegral Knot.unknot w := by
  refine ⟨IntegralSanity.numCritical_unknot.2, ?_⟩
  rw [finalFramedIntegral_knot, IntegralSanity.numCritical_unknot.1, Nat.zero_div, pow_zero,
    mul_one]

/-- The final framed integral of a Morse link lifts its final Kontsevich integral: forgetting the
diagrams with an isolated chord gives the final integral, for every framing. -/
theorem toReduced_finalFramedIntegral
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) (w : Fin n → ℤ) :
    Space.Completed.toReduced ℂ n (finalFramedIntegral L w) = finalIntegral L := by
  rw [finalIntegral_of_isMorse hL]
  unfold finalFramedIntegral finalIntegral.ofMorse
  rw [Space.Completed.toReduced_foldr_connectedSum]
  simp only [Space.Completed.toReduced_pow,
    Space.Completed.toReduced_ringInverse isUnit_framedIntegral_hump, toReduced_framedIntegral]

/-- The circles of a link may be corrected in any order. -/
theorem foldr_connectedSum_eq_finalFramedIntegral
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : Fin n → ℤ) {l : List (Fin n)} (h : l.Perm (List.finRange n)) :
    l.foldr
        (fun i x => Space.Completed.connectedSum i
          (Ring.inverse (framedIntegral hump 0) ^ finalIntegral.numMaxima L i) x)
        (framedIntegral L w)
      = finalFramedIntegral L w :=
  Space.Completed.foldr_connectedSum_perm
    (fun i => Ring.inverse (framedIntegral hump 0) ^ finalIntegral.numMaxima L i) h _

/-- The framing formula for the final framed integral: raising the framing number of the `i`-th
component by one multiplies it by `exp (Θ / 2)` along the `i`-th circle. -/
theorem finalFramedIntegral_update
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : Fin n → ℤ) (i : Fin n) :
    finalFramedIntegral L (Function.update w i (w i + 1))
      = Space.Completed.connectedSum i (framedIntegral.expTheta (1 / 2))
          (finalFramedIntegral L w) := by
  unfold finalFramedIntegral
  rw [framedIntegral_update, Space.Completed.foldr_connectedSum_comm]

/-- The final framed integral of a knot begins with the diagram without chords. -/
theorem finalFramedIntegral_knot_apply_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) : (finalFramedIntegral K w 0 : Space ℂ 1) = 1 := by
  rw [finalFramedIntegral_knot, Space.Completed.mul_apply_zero, framedIntegral_knot_apply_zero,
    Space.Completed.pow_apply_zero
      (Space.Completed.ringInverse_apply_zero (framedIntegral_knot_apply_zero hump 0)),
    one_mul]

/-- The term of degree one of the final framed integral of a knot with framing number `w` is
`w / 2` times the diagram `Θ` with one chord: the division by the hump does not change it. -/
theorem finalFramedIntegral_knot_apply_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    (finalFramedIntegral K w 1 : Space ℂ 1)
      = ((w 0 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) := by
  have h0 := Space.Completed.ringInverse_apply_zero (framedIntegral_knot_apply_zero hump 0)
  have h1 : (Ring.inverse (framedIntegral hump 0) 1 : Space ℂ 1) = 0 := by
    rw [Space.Completed.ringInverse_apply_one (framedIntegral_knot_apply_zero hump 0),
      framedIntegral_knot_apply_one]
    simp
  rw [finalFramedIntegral_knot, Space.Completed.mul_apply_one, framedIntegral_knot_apply_zero,
    framedIntegral_knot_apply_one, Space.Completed.pow_apply_zero h0,
    Space.Completed.pow_apply_one h0, h1, smul_zero, mul_zero, zero_add, mul_one]

/-- The final framed integral of a knot determines the framing number. -/
theorem finalFramedIntegral_knot_injective
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {w w' : Fin 1 → ℤ} (h : finalFramedIntegral K w = finalFramedIntegral K w') : w = w' := by
  have h1 := congrArg (fun x : Space.Completed ℂ 1 => Space.orderCount ℂ 1 1 (x 1 : Space ℂ 1)) h
  simp only [finalFramedIntegral_knot_apply_one, map_smul, Space.orderCount_of,
    OnCircles.order_theta, if_pos, smul_eq_mul, mul_one] at h1
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have h2 : (w 0 : ℂ) = (w' 0 : ℂ) := by linear_combination 2 * h1
  exact_mod_cast h2

/-- The final framed integral of the hump with framing zero is the inverse of its framed
integral: the hump has two maxima. -/
theorem finalFramedIntegral_hump :
    finalFramedIntegral hump 0 = Ring.inverse (framedIntegral hump 0) := by
  rw [finalFramedIntegral_knot, numCritical_of_height_eq_humpHeight hump rfl]
  change framedIntegral hump 0 * Ring.inverse (framedIntegral hump 0) ^ 2 = _
  rw [pow_two, ← mul_assoc, Ring.mul_inverse_cancel _ isUnit_framedIntegral_hump, one_mul]

/-- The final framed integral of the round unknot is its framed integral divided by the framed
integral of the hump: the round unknot has one maximum. -/
theorem finalFramedIntegral_roundUnknot (w : Fin 1 → ℤ) :
    finalFramedIntegral roundUnknot w * framedIntegral hump 0 = framedIntegral roundUnknot w := by
  have h := finalFramedIntegral_mul_pow roundUnknot w
  rwa [numCritical_roundUnknot, pow_one] at h

/-- The term of degree two of the framed integral of the hump with framing zero is `1/24` times
the difference of the diagram of two crossing chords and the diagram `Θ²` of two chords side by
side: the lift of the term `1/24` times two crossing chords of its Kontsevich integral. -/
theorem framedIntegral_hump_apply_two :
    (framedIntegral hump 0 2 : Space ℂ 1)
      = (1 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
          - Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) := by
  have hh : (integral hump 2 : ReducedSpace ℂ 1)
      = (1 / 24 : ℂ) • ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) :=
    IntegralSanity.integral_hump_apply_two
  rw [framedIntegral_knot_apply_two, hh, map_smul,
    (DeframingSanity.unframedSection_values (R := ℂ)).2]
  simp

/-- The term of degree two of the final framed integral of the hump with framing zero, an unknot
with framing zero: `1/24` times the difference of the diagram `Θ²` of two chords side by side and
the diagram of two crossing chords. -/
theorem finalFramedIntegral_hump_apply_two :
    (finalFramedIntegral hump 0 2 : Space ℂ 1)
      = (1 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))
          - Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) := by
  have h1 : (framedIntegral hump 0 1 : Space ℂ 1) = 0 := by
    rw [framedIntegral_knot_apply_one]
    simp
  rw [finalFramedIntegral_hump,
    Space.Completed.ringInverse_apply_two (framedIntegral_knot_apply_zero hump 0) h1,
    framedIntegral_hump_apply_two, ← smul_neg, neg_sub]

/-- The lift of the unit series of unframed chord diagrams on a circle is the unit. -/
theorem toFramed_one : framedIntegral.toFramed (1 : Completed ℂ 1) = 1 := by
  funext d
  apply Subtype.ext
  rw [toFramed_apply, Completed.one_apply, Space.Completed.one_apply]
  split_ifs
  · exact unframedSection_one ℂ
  · exact map_zero _

/-- The framed integral of the round unknot with framing zero is the unit, as its Kontsevich
integral is. -/
theorem framedIntegral_roundUnknot_zero : framedIntegral roundUnknot 0 = 1 := by
  rw [framedIntegral_zero, ← IntegralSanity.roundUnknot_eq, IntegralSanity.integral_roundUnknot,
    toFramed_one]

/-- Value. The framed integral of the round unknot with framing `m` is `exp (m Θ / 2)`: the
unknot `O^{+m}` of the source. -/
theorem framedIntegral_roundUnknot (w : Fin 1 → ℤ) :
    framedIntegral roundUnknot w = framedIntegral.expTheta ((w 0 : ℂ) / 2) := by
  rw [framedIntegral_knot, ← IntegralSanity.roundUnknot_eq, IntegralSanity.integral_roundUnknot,
    toFramed_one, one_mul]

/-- An instance of the invariance of the final framed integral, and the reason for dividing by
the hump: the hump and the round unknot are isotopic Morse knots, with two maxima and with one,
their framed integrals for the framing zero are different, that of the round unknot being the
unit, and their final framed integrals are the same. -/
theorem finalFramedIntegral_hump_eq_roundUnknot :
    hump.IsMorse ∧ roundUnknot.IsMorse ∧ hump.IsotopicB roundUnknot ∧
      framedIntegral hump 0 ≠ framedIntegral roundUnknot 0 ∧
      finalFramedIntegral hump 0 = finalFramedIntegral roundUnknot 0 := by
  refine ⟨IntegralSanity.isMorse_hump, IntegralSanity.isMorse_roundUnknot,
    IntegralSanity.unknot_isotopic_hump.symm.trans IntegralSanity.unknot_isotopic_roundUnknot,
    fun h => IntegralSanity.integral_hump_ne_integral_roundUnknot ?_, ?_⟩
  · have h' := congrArg (Space.Completed.toReduced ℂ 1) h
    rwa [toReduced_framedIntegral, toReduced_framedIntegral] at h'
  · have h := finalFramedIntegral_roundUnknot 0
    rw [framedIntegral_roundUnknot_zero] at h
    rw [finalFramedIntegral_hump]
    refine (isUnit_framedIntegral_hump.mul_left_inj).1 ?_
    rw [h, Ring.inverse_mul_cancel _ isUnit_framedIntegral_hump]

/-- The term of degree two of the final framed integral of the round unknot with framing zero:
`1/24` times the difference of the diagram `Θ²` of two chords side by side and the diagram of two
crossing chords, as for the hump. -/
theorem finalFramedIntegral_roundUnknot_apply_two :
    (finalFramedIntegral roundUnknot 0 2 : Space ℂ 1)
      = (1 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))
          - Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) := by
  rw [← finalFramedIntegral_hump_eq_roundUnknot.2.2.2.2, finalFramedIntegral_hump_apply_two]

/-- On no circle at all every chord diagram has no chords. -/
theorem order_eq_zero_of_isEmpty (D : OnCircles 0) : D.order = 0 := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [OnCircles.order_mk]
  simp

/-- The empty link: the final framed integral and the framed integral agree, the term of degree
zero is the diagram without chords, and all the other terms vanish. This is the normalisation in
which the invariant of the empty link is one. -/
theorem finalFramedIntegral_empty
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0)
    (w : Fin 0 → ℤ) :
    finalFramedIntegral L w = framedIntegral L w
      ∧ (finalFramedIntegral L w 0 : Space ℂ 0)
          = Space.of ℂ (OnCircles.mk (fun _ => []) isCode_empty)
      ∧ ∀ d, d ≠ 0 → (finalFramedIntegral L w d : Space ℂ 0) = 0 := by
  have h : finalFramedIntegral L w = framedIntegral.toFramed (integral L) := rfl
  refine ⟨rfl, ?_, fun d hd => ?_⟩
  · rw [h, toFramed_apply, integral_apply_zero, unframedSection_of_empty]
  · have hbot : Space.degree ℂ 0 d = ⊥ := by
      unfold Space.degree
      rw [Submodule.span_eq_bot]
      rintro x ⟨D, hD, rfl⟩
      exact absurd ((order_eq_zero_of_isEmpty D).symm.trans hD) (Ne.symm hd)
    exact (Submodule.mem_bot ℂ).mp (hbot ▸ (finalFramedIntegral L w d).2)

/-! ### Links with any number of components -/

/-- On the source's domain nothing is rounded, on any component: for a framed Morse link the
final framed integral is a true quotient. Joining to the `i`-th circle, for every component `i`,
the framed integral of the hump to the power the number of the points of that component at which
the height has a local maximum gives the framed integral back. -/
theorem foldr_connectedSum_pow_finalFramedIntegral_of_isMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) (w : Fin n → ℤ) :
    (List.finRange n).foldr
        (fun i x => Space.Completed.connectedSum i
          (framedIntegral hump 0 ^ {p | ∃ t, L i t = p ∧ IsLocalMax (L.height i) t}.ncard) x)
        (finalFramedIntegral L w)
      = framedIntegral L w := by
  have h : ∀ i : Fin n,
      framedIntegral hump 0 ^ {p | ∃ t, L i t = p ∧ IsLocalMax (L.height i) t}.ncard
        * Ring.inverse (framedIntegral hump 0) ^ finalIntegral.numMaxima L i = 1 := by
    intro i
    unfold finalIntegral.numMaxima
    rw [IntegralSanity.numCritical_eq_two_mul_ncard_isLocalMax L hL i,
      Nat.mul_div_cancel_left _ two_pos, ← mul_pow,
      Ring.mul_inverse_cancel _ isUnit_framedIntegral_hump, one_pow]
  unfold finalFramedIntegral
  rw [← Space.Completed.foldr_connectedSum_mul]
  simp only [h]
  exact foldr_connectedSum_one _ _

/-- For a link with any number of components the division by the hump changes neither the term
of degree zero nor the term of degree one of the framed integral: the framed integral of the
hump with framing zero begins with the diagram without chords and has no term of degree one. -/
theorem finalFramedIntegral_apply_zero_one
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : Fin n → ℤ) :
    (finalFramedIntegral L w 0 : Space ℂ n) = framedIntegral L w 0
      ∧ (finalFramedIntegral L w 1 : Space ℂ n) = framedIntegral L w 1 := by
  have h0 := Space.Completed.ringInverse_apply_zero (framedIntegral_knot_apply_zero hump 0)
  have h1 : (Ring.inverse (framedIntegral hump 0) 1 : Space ℂ 1) = 0 := by
    rw [Space.Completed.ringInverse_apply_one (framedIntegral_knot_apply_zero hump 0),
      framedIntegral_knot_apply_one]
    simp
  have key : ∀ (l : List (Fin n)) (x : Space.Completed ℂ n),
      ((l.foldr (fun i y => Space.Completed.connectedSum i
          (Ring.inverse (framedIntegral hump 0) ^ finalIntegral.numMaxima L i) y) x) 0
          : Space ℂ n) = x 0
        ∧ ((l.foldr (fun i y => Space.Completed.connectedSum i
          (Ring.inverse (framedIntegral hump 0) ^ finalIntegral.numMaxima L i) y) x) 1
          : Space ℂ n) = x 1 := by
    intro l x
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons i l ih =>
      rw [List.foldr_cons, Space.Completed.connectedSum_apply_zero,
        Space.Completed.connectedSum_apply_one, Space.Completed.pow_apply_zero h0,
        Space.Completed.pow_apply_one h0, h1, smul_zero, LinearMap.map_zero₂, add_zero, ih.1,
        ih.2, Space.one_eq_of, Space.connectedSum_of_empty, Space.connectedSum_of_empty]
      exact ⟨rfl, rfl⟩
  exact key _ _

/-- A link with two components: the term of degree one of the final framed integral of the Hopf
link of two vertical circles, with framing numbers `w 0` and `w 1`, is minus the chord joining
the two circles plus `w i / 2` times the chord with both feet on the `i`-th circle. -/
theorem finalFramedIntegral_roundHopf_apply_one (w : Fin 2 → ℤ) :
    (finalFramedIntegral roundHopf w 1 : Space ℂ 2)
      = -Space.of ℂ (OnCircles.mk ![[0], [0]] (by decide))
        + ((w 0 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0], []] (by decide))
        + ((w 1 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[], [0, 0]] (by decide)) := by
  rw [(finalFramedIntegral_apply_zero_one roundHopf w).2, framedIntegral_roundHopf_apply_one]

/-! ### Invariance, and the value of a framed link in any position -/

/-- The final framed integral is an invariant: isotopic Morse links with the same framing numbers
have the same final framed integral, whatever the numbers of their maxima. -/
theorem finalFramedIntegral_eq_of_isotopic_isMorse
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) (hL' : L'.IsMorse) (h : L.IsotopicB L') (w : Fin n → ℤ) :
    finalFramedIntegral L w = finalFramedIntegral L' w :=
  finalFramedIntegral_eq_of_isotopic_of_isMorse hL hL' h w

/-- Every framed link, in Morse position or not, has exactly one value: there is exactly one series
that is the final framed integral, with the framing numbers of the link, of every Morse link
isotopic to it. -/
theorem existsUnique_forall_isotopic_isMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : Fin n → ℤ) :
    ∃! x : Space.Completed ℂ n,
      ∀ D : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        L.IsotopicB D → D.IsMorse → finalFramedIntegral D w = x := by
  obtain ⟨D₀, h₀, hD₀⟩ := L.exists_isotopic_isMorse
  exact ⟨finalFramedIntegral D₀ w,
    fun D h hD => finalFramedIntegral_eq_of_isotopic_of_isMorse hD hD₀ (h.symm.trans h₀) w,
    fun x hx => (hx D₀ h₀ hD₀).symm⟩

/-- The invariant of a framed link in any position, the integral of framed links of the library,
is the final framed integral of every Morse link isotopic to it, with the same framing numbers. -/
theorem finalFramedIntegral_eq_framedLinkIntegral
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (D : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : L.toLink.IsotopicB D) (hD : D.IsMorse) :
    finalFramedIntegral D L.framing = framedLinkIntegral L :=
  finalFramedIntegral_eq_of_isotopic_of_isMorse hD (framedLinkIntegral.morsePosition L).2.2
    (h.symm.trans (framedLinkIntegral.morsePosition L).2.1) L.framing

/-- On one component it is the final framed integral of framed knots of the library. -/
theorem finalFramedIntegral_eq_finalFramedKnotIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (w : ℤ) :
    finalFramedIntegral K (fun _ => w) = finalFramedKnotIntegral K w :=
  finalFramedIntegral_eq_mul K _

/-- Every position of the unknot: a Morse knot isotopic to the circle of the horizontal plane,
with any number of maxima and with framing number `w`, has the final framed integral
`exp (w Θ / 2) / Z^fr(H)`. -/
theorem finalFramedIntegral_of_isotopic_unknot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) (hO : K.IsotopicB Knot.unknot) (w : Fin 1 → ℤ) :
    finalFramedIntegral K w
      = framedIntegral.expTheta ((w 0 : ℂ) / 2) * Ring.inverse (framedIntegral hump 0) := by
  rw [finalFramedIntegral_eq_toFramed_mul, ← finalIntegral_of_isMorse hK,
    finalIntegral_of_isotopicB_unknot hO,
    framedIntegral.toFramed_ringInverse (isUnit_integral hump),
    framedIntegral_hump_zero_eq_toFramed, mul_comm]

/-- The horizontal circle is not a Morse knot, Morse knots are isotopic to it, and every one of
them has, with framing number `w`, the value `exp (w Θ / 2) / Z^fr(H)`: this is the value of the
`w`-framed unknot in any position. -/
theorem exists_isMorse_isotopic_unknot_and_forall (w : Fin 1 → ℤ) :
    ¬ Knot.unknot.IsMorse ∧
      (∃ D : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        Knot.unknot.IsotopicB D ∧ D.IsMorse) ∧
      ∀ D : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        Knot.unknot.IsotopicB D → D.IsMorse → finalFramedIntegral D w
          = framedIntegral.expTheta ((w 0 : ℂ) / 2) * Ring.inverse (framedIntegral hump 0) :=
  ⟨IntegralSanity.numCritical_unknot.2,
    ⟨hump, IntegralSanity.unknot_isotopic_hump, IntegralSanity.isMorse_hump⟩,
    fun D h hD => finalFramedIntegral_of_isotopic_unknot D hD h.symm w⟩

/-! ### The framing formula -/

/-- The framing formula, which is the case `p = 1` of the cabling formula: changing the framing
numbers from `w` to `w + q` joins `exp (q i Θ / 2)` to the `i`-th circle of the final framed
integral, for every component `i`, for negative `q i` too. -/
theorem finalFramedIntegral_add
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w q : Fin n → ℤ) :
    finalFramedIntegral L (w + q)
      = (List.finRange n).foldr
          (fun i x => Space.Completed.connectedSum i (framedIntegral.expTheta ((q i : ℂ) / 2)) x)
          (finalFramedIntegral L w) := by
  rw [finalFramedIntegral_eq_foldr_toFramed, finalFramedIntegral_eq_foldr_toFramed,
    ← Space.Completed.foldr_connectedSum_mul]
  congr 1
  funext i x
  rw [← expTheta_add, Pi.add_apply, Int.cast_add, add_div, add_comm]

/-! ### The unframed invariant, and connected sums -/

/-- For a framed link in any position and every Morse link `D` isotopic to it, the value is the
final Kontsevich integral of the link, an isotopy invariant of all links, lifted by the section of
the deframing operator, with `exp (w i Θ / 2)` joined to the `i`-th circle. -/
theorem finalFramedIntegral_eq_foldr_finalIntegral
    (L D : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : L.IsotopicB D) (hD : D.IsMorse) (w : Fin n → ℤ) :
    finalFramedIntegral D w
      = (List.finRange n).foldr
          (fun i x => Space.Completed.connectedSum i (framedIntegral.expTheta ((w i : ℂ) / 2)) x)
          (framedIntegral.toFramed (finalIntegral L)) := by
  rw [finalFramedIntegral_eq_foldr_toFramed, ← finalIntegral_of_isMorse hD,
    ← LinkInvariance.finalIntegral_eq_of_isotopic h]

/-- The final framed integral is not multiplicative for the connected sum of knots: the round
unknot is a connected sum of itself and itself, and with framing zero its final framed integral
is not its own square. -/
theorem finalFramedIntegral_not_multiplicative :
    Knot.IsConnectedSum roundUnknot roundUnknot roundUnknot ∧
      finalFramedIntegral roundUnknot 0
        ≠ finalFramedIntegral roundUnknot 0 * finalFramedIntegral roundUnknot 0 := by
  have e := IntegralSanity.unknot_isotopic_roundUnknot
  refine ⟨(Knot.isConnectedSum_unknot_right Knot.unknot).congr e e e, fun h => ?_⟩
  have h1 := finalFramedIntegral_roundUnknot 0
  rw [framedIntegral_roundUnknot_zero] at h1
  have h2 : framedIntegral hump 0 = 1 := by
    calc framedIntegral hump 0
        = finalFramedIntegral roundUnknot 0 * framedIntegral hump 0 * framedIntegral hump 0 := by
          rw [h1, one_mul]
      _ = (finalFramedIntegral roundUnknot 0 * finalFramedIntegral roundUnknot 0)
            * framedIntegral hump 0 * framedIntegral hump 0 := by rw [← h]
      _ = (finalFramedIntegral roundUnknot 0 * framedIntegral hump 0)
            * (finalFramedIntegral roundUnknot 0 * framedIntegral hump 0) := by ring
      _ = 1 := by rw [h1, one_mul]
  exact finalFramedIntegral_hump_eq_roundUnknot.2.2.2.1
    (h2.trans framedIntegral_roundUnknot_zero.symm)

end FramedSanity

end Kontsevich
