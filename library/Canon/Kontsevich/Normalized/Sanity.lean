/-
Tests for `Canon.Kontsevich.Normalized`: the hump, the exponents, the two normalisations on Morse
links and on all knots.
-/
import Canon.Kontsevich.Normalized
import Canon.Kontsevich.Integral.Sanity
import Canon.Lemmas.ChordDiagram.Product
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.FigureEightMirror
import Canon.Lemmas.Kontsevich.Amphicheiral
import Canon.Lemmas.Kontsevich.HumpBesideCircle
import Canon.Lemmas.Kontsevich.HumpUnique
import Canon.Lemmas.Kontsevich.KnotInvariant
import Canon.Lemmas.Kontsevich.KnotSum
import Canon.Lemmas.Kontsevich.Link.Normalized
import Canon.Lemmas.Kontsevich.TrefoilDegreeTwo
import Canon.Lemmas.Kontsevich.UnknotPositions

/-!
# Tests for the normalised Kontsevich integrals

* The hump is a Morse knot of the vertical plane `Im z = 0`, isotopic to the plane circle, with
  four critical points of the height: two maxima and two minima. Its Kontsevich integral is
  invertible, begins `1 + (1/24) X` with `X` the diagram of two crossing chords, and is the
  Kontsevich integral of every Morse unknot with four critical points; the round unknot, with two
  critical points, has another one.
* The exponent `c / 2` is the number of maxima of a component of a Morse link; it is `2` for the
  hump and `1` for a round circle in a vertical plane.
* For a Morse knot the two normalisations are `Z(K) / Z(H) ^ (c / 2)` and
  `Z(K) / Z(H) ^ (c / 2 - 1)` in the completed algebra of chord diagrams.
* For every knot, Morse or not, the two normalisations are these quotients formed on any Morse
  knot isotopic to it; they are isotopy invariants, and the second is `Z(H)` times the first. The
  value picked for a link that is not Morse is the only possible one, and for a knot there is one.
* Values: on the hump, on the round unknot, on the circle of the horizontal plane, which is not a
  Morse knot, and on a Hopf link of two vertical circles. The normalised integral of the three
  unknots is one; their final integral is the inverse of `Z(H)`, which begins `1 - (1/24) X` with
  `X` the diagram of two crossing chords, and is not one. The two Morse unknots have different
  Kontsevich integrals and the same normalisations, and the Kontsevich integral itself, read on
  the Morse knots isotopic to the horizontal circle, has no value there.
* The trefoil: the normalised integral of the left-handed trefoil begins `1 + X`, its final
  integral `1 + (23/24) X`; both tell the trefoil from the unknot.
* Connected sums: on a connected sum of two knots, Morse or not, the normalised integral is the
  product of the normalised integrals of the two knots, and the final integral is this product
  times `Z(H)`; any two knots have a connected sum.
* The order in which the circles of a link are corrected does not matter. On the Hopf link the
  term of degree one of both normalisations is minus the diagram whose chord joins the two
  circles, the linking number.
* Each circle of a link is divided by the power of `Z(H)` that belongs to it: on the link of the
  hump and of a round circle beside it, exchanging the powers gives another series.
-/

namespace Kontsevich

namespace NormalizedSanity

open scoped Manifold

open ChordDiagram

variable {n : ℕ}

/-- The round unknot: the unit circle `s ↦ (cos s, 0, sin s)` of the vertical plane `y = 0`. -/
noncomputable def roundUnknot :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ s => !₂[Real.cos s, 0, Real.sin s]) (fun _ => contDiff_roundCurve)
    (fun _ => periodic_roundCurve) (fun _ => deriv_roundCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, roundCurve_injective h⟩)

/-- A Hopf link of two round circles in perpendicular vertical planes: `s ↦ (cos s, 0, sin s)`
and `s ↦ (0, cos s, 1 + sin s)`. -/
noncomputable def roundHopf :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff
    (fun i => ![fun s => !₂[Real.cos s, 0, Real.sin s],
      fun s => !₂[0, Real.cos s, 1 + Real.sin s]] i)
    morseHopf.contDiff morseHopf.periodic morseHopf.deriv_ne_zero morseHopf.injective'

/-- The diagram of two crossing chords on a circle. -/
def crossedChords : OnCircles 1 := OnCircles.mk ![[0, 1, 0, 1]] (by decide)

/-- The diagram on two circles whose single chord joins the two circles. -/
def mixedChord : OnCircles 2 := OnCircles.mk ![[0], [0]] (by decide)

theorem roundUnknot_eq : roundUnknot = IntegralSanity.roundUnknot := rfl

theorem roundHopf_eq : roundHopf = IntegralSanity.roundHopf := rfl

theorem hump_eq : hump = IntegralSanity.hump := rfl

/-! ### The hump -/

/-- The hump is the curve `s ↦ (cos s, 0, sin s + cos² s - 1/2)`. -/
theorem hump_apply (s : ℝ) :
    hump 0 s = !₂[Real.cos s, 0, Real.sin s + Real.cos s ^ 2 - 1 / 2] :=
  rfl

/-- The hump lies in the vertical plane `Im z = 0`. -/
theorem hump_apply_one (s : ℝ) : hump 0 s 1 = 0 :=
  rfl

/-- The hump is a Morse knot. -/
theorem isMorse_hump : hump.IsMorse :=
  IntegralSanity.isMorse_hump

/-- The hump is an unknot: it is isotopic to the circle of the horizontal plane. -/
theorem unknot_isotopic_hump : Knot.unknot.IsotopicB hump :=
  IntegralSanity.unknot_isotopic_hump

/-- The critical points of the height on the hump, for parameters in `[0, 2π)`. -/
theorem critical_hump :
    {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (hump.height 0) s = 0} =
      {Real.pi / 6, Real.pi / 2, 5 * Real.pi / 6, 3 * Real.pi / 2} :=
  critical_humpHeight_Ico

/-- The hump has two maxima, both at the height `3/4`. -/
theorem isLocalMax_hump :
    (IsLocalMax (hump.height 0) (Real.pi / 6) ∧ hump.height 0 (Real.pi / 6) = 3 / 4) ∧
      IsLocalMax (hump.height 0) (5 * Real.pi / 6) ∧ hump.height 0 (5 * Real.pi / 6) = 3 / 4 :=
  ⟨⟨isLocalMax_humpHeight_pi_div_six, humpHeight_pi_div_six⟩,
    isLocalMax_humpHeight_five_pi_div_six, humpHeight_five_pi_div_six⟩

/-- The hump has two minima, at the heights `1/2` and `-3/2`, and they are not maxima. -/
theorem isLocalMin_hump :
    (IsLocalMin (hump.height 0) (Real.pi / 2) ∧ ¬ IsLocalMax (hump.height 0) (Real.pi / 2) ∧
        hump.height 0 (Real.pi / 2) = 1 / 2) ∧
      IsLocalMin (hump.height 0) (3 * Real.pi / 2) ∧
        ¬ IsLocalMax (hump.height 0) (3 * Real.pi / 2) ∧
        hump.height 0 (3 * Real.pi / 2) = -3 / 2 :=
  ⟨⟨isLocalMin_humpHeight_pi_div_two, not_isLocalMax_humpHeight_pi_div_two,
      humpHeight_pi_div_two⟩,
    isLocalMin_humpHeight_three_pi_div_two, not_isLocalMax_humpHeight_three_pi_div_two,
    humpHeight_three_pi_div_two⟩

/-- The height has four critical points on the hump. -/
theorem numCritical_hump : numCritical hump 0 = 4 :=
  IntegralSanity.numCritical_hump

/-- The Kontsevich integral of the hump is invertible, so that dividing by it makes sense. -/
theorem isUnit_integral_hump : IsUnit (integral hump) :=
  IntegralSanity.isUnit_integral hump

/-- The term of degree two of the Kontsevich integral of the hump is `1/24` times the diagram of
two crossing chords. -/
theorem integral_hump_apply_two :
    (integral hump 2 : ReducedSpace ℂ 1) = (1 / 24 : ℂ) • ReducedSpace.of ℂ crossedChords :=
  IntegralSanity.integral_hump_apply_two

/-- The curve chosen for the hump does not matter: a Morse knot isotopic to the hump with four
critical points of the height has the Kontsevich integral of the hump. -/
theorem integral_eq_integral_hump
    {U : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hU : U.IsMorse) (h : U.IsotopicB hump) (hc : numCritical U 0 = 4) :
    integral U = integral hump :=
  Kontsevich.integral_eq_integral_hump hU h hc

/-- The round unknot is not a hump: it is a Morse knot isotopic to the hump, with two critical
points of the height instead of four, and its Kontsevich integral is not that of the hump. -/
theorem roundUnknot_ne_hump :
    roundUnknot.IsMorse ∧ roundUnknot.IsotopicB hump ∧ numCritical roundUnknot 0 = 2 ∧
      integral roundUnknot ≠ integral hump :=
  ⟨IntegralSanity.isMorse_roundUnknot,
    IntegralSanity.unknot_isotopic_roundUnknot.symm.trans IntegralSanity.unknot_isotopic_hump,
    IntegralSanity.numCritical_roundUnknot,
    fun h => IntegralSanity.integral_hump_ne_integral_roundUnknot h.symm⟩

/-! ### The exponent -/

/-- The hump has two maxima. -/
theorem numMaxima_hump : finalIntegral.numMaxima hump 0 = 2 := by
  unfold finalIntegral.numMaxima
  rw [numCritical_hump]

/-- The round unknot has one maximum. -/
theorem numMaxima_roundUnknot : finalIntegral.numMaxima roundUnknot 0 = 1 := by
  unfold finalIntegral.numMaxima
  rw [roundUnknot_eq, IntegralSanity.numCritical_roundUnknot]

/-- Each circle of the Hopf link of two vertical circles has one maximum. -/
theorem numMaxima_roundHopf (i : Fin 2) : finalIntegral.numMaxima roundHopf i = 1 := by
  unfold finalIntegral.numMaxima
  rw [roundHopf_eq, IntegralSanity.numCritical_roundHopf]

/-- On a Morse link the exponent `c / 2` of the normalisations is the number of maxima of the
height on the component: nothing is lost by the rounding. -/
theorem numMaxima_eq_ncard_isLocalMax
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) (i : Fin n) :
    finalIntegral.numMaxima L i = {p | ∃ t, L i t = p ∧ IsLocalMax (L.height i) t}.ncard := by
  unfold finalIntegral.numMaxima
  rw [IntegralSanity.numCritical_eq_two_mul_ncard_isLocalMax L hL i]
  exact Nat.mul_div_cancel_left _ two_pos

/-! ### Morse links -/

/-- On a Morse link the final integral is the Kontsevich integral divided, circle by circle, by
`Z(H) ^ (c / 2)`. -/
theorem finalIntegral_of_isMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) :
    finalIntegral L = (List.finRange n).foldr
      (fun i x =>
        Completed.connectedSum i (Ring.inverse (integral hump) ^ (numCritical L i / 2)) x)
      (integral L) :=
  Kontsevich.finalIntegral_of_isMorse hL

/-- On a Morse link the normalised integral is the Kontsevich integral divided, circle by circle,
by `Z(H) ^ (c / 2 - 1)`. -/
theorem normalizedIntegral_of_isMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) :
    normalizedIntegral L = (List.finRange n).foldr
      (fun i x =>
        Completed.connectedSum i (Ring.inverse (integral hump) ^ (numCritical L i / 2 - 1)) x)
      (integral L) :=
  Kontsevich.normalizedIntegral_of_isMorse hL

/-- For a Morse knot the final integral is `Z(K) / Z(H) ^ (c / 2)` in the completed algebra of
chord diagrams. -/
theorem finalIntegral_knot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) :
    finalIntegral K = integral K * Ring.inverse (integral hump) ^ (numCritical K 0 / 2) := by
  rw [finalIntegral_of_isMorse K hK, mul_comm]
  rfl

/-- For a Morse knot the normalised integral is `Z(K) / Z(H) ^ (c / 2 - 1)` in the completed
algebra of chord diagrams. -/
theorem normalizedIntegral_knot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) :
    normalizedIntegral K
      = integral K * Ring.inverse (integral hump) ^ (numCritical K 0 / 2 - 1) := by
  rw [normalizedIntegral_of_isMorse K hK, mul_comm]
  rfl

/-- The final integral of a Morse knot is a true quotient: multiplied by `Z(H) ^ (c / 2)` it gives
the Kontsevich integral back. -/
theorem finalIntegral_mul_pow
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) :
    finalIntegral K * integral hump ^ (numCritical K 0 / 2) = integral K := by
  rw [finalIntegral_knot K hK, mul_assoc, ← mul_pow,
    Ring.inverse_mul_cancel _ isUnit_integral_hump, one_pow, mul_one]

/-- The normalised integral of a Morse knot is a true quotient: multiplied by
`Z(H) ^ (c / 2 - 1)` it gives the Kontsevich integral back. -/
theorem normalizedIntegral_mul_pow
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) :
    normalizedIntegral K * integral hump ^ (numCritical K 0 / 2 - 1) = integral K := by
  rw [normalizedIntegral_knot K hK, mul_assoc, ← mul_pow,
    Ring.inverse_mul_cancel _ isUnit_integral_hump, one_pow, mul_one]

/-! ### Links that are not Morse links -/

/-- Every link, with any number of components, is isotopic to a Morse link, so the condition
that fixes the value of a link that is not a Morse link is never empty. -/
theorem exists_isotopic_isMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ L'.IsMorse :=
  L.exists_isotopic_isMorse

/-- The value given to a link that is not a Morse link is the only possible one: two series that
are both the value of a function on every Morse link isotopic to a given link are equal, because
some Morse link is isotopic to it. This holds for links with any number of components. -/
theorem eq_of_forall_isotopic_isMorse
    (f : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → Completed ℂ n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {x y : Completed ℂ n}
    (hx : ∀ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' → L'.IsMorse → f L' = x)
    (hy : ∀ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' → L'.IsMorse → f L' = y) : x = y := by
  obtain ⟨L', h, hL'⟩ := L.exists_isotopic_isMorse
  exact (hx L' h hL').symm.trans (hy L' h hL')

/-- A function with one value on all the Morse links isotopic to a link is given this value at
the link, whether the link is a Morse link or not. -/
theorem extend_eq_of_forall
    (f : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → Completed ℂ n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {x : Completed ℂ n}
    (hx : ∀ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' → L'.IsMorse → f L' = x) :
    finalIntegral.extend f L = x :=
  finalIntegral.extend_eq_of_forall hx

/-- For a knot the quotient `Z(K') / Z(H) ^ (c / 2)` is the same on all the Morse knots `K'`
isotopic to it, so the default value zero is never used for a knot. -/
theorem exists_forall_ofMorse_eq
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ x : Completed ℂ 1,
      ∀ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' → K'.IsMorse →
          integral K' * Ring.inverse (integral hump) ^ (numCritical K' 0 / 2) = x := by
  refine ⟨finalIntegral K, fun K' h hK' => ?_⟩
  rw [finalIntegral_eq_of_isotopicB h, finalIntegral_knot K' hK']

/-- The final integral of a knot, Morse or not, is `Z(K') / Z(H) ^ (c / 2)` for every Morse knot
`K'` isotopic to it, with `c` the number of critical points of `K'`. -/
theorem finalIntegral_eq_of_isotopic_isMorse
    (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K.IsotopicB K') (hK' : K'.IsMorse) :
    finalIntegral K = integral K' * Ring.inverse (integral hump) ^ (numCritical K' 0 / 2) := by
  rw [finalIntegral_eq_of_isotopicB h, finalIntegral_knot K' hK']

/-- The normalised integral of a knot, Morse or not, is `Z(K') / Z(H) ^ (c / 2 - 1)` for every
Morse knot `K'` isotopic to it, with `c` the number of critical points of `K'`. -/
theorem normalizedIntegral_eq_of_isotopic_isMorse
    (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K.IsotopicB K') (hK' : K'.IsMorse) :
    normalizedIntegral K
      = integral K' * Ring.inverse (integral hump) ^ (numCritical K' 0 / 2 - 1) := by
  rw [normalizedIntegral_eq_of_isotopicB h, normalizedIntegral_knot K' hK']

/-- The final integral is an isotopy invariant of knots: isotopic knots, Morse or not, have the
same final integral. -/
theorem finalIntegral_eq_of_isotopic
    (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K.IsotopicB K') : finalIntegral K = finalIntegral K' :=
  finalIntegral_eq_of_isotopicB h

/-- The normalised integral is an isotopy invariant of knots: isotopic knots, Morse or not, have
the same normalised integral. -/
theorem normalizedIntegral_eq_of_isotopic
    (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K.IsotopicB K') : normalizedIntegral K = normalizedIntegral K' :=
  normalizedIntegral_eq_of_isotopicB h

/-- For every knot, Morse or not, the two normalisations differ by the factor `Z(H)`. -/
theorem normalizedIntegral_eq_mul_finalIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    normalizedIntegral K = integral hump * finalIntegral K :=
  normalizedIntegral_eq_integral_hump_mul K

/-! ### Values -/

/-- The hump is a Morse knot isotopic to the circle of the horizontal plane, and its normalised
integral is one: the normalised integral takes the value one on an unknot. -/
theorem normalizedIntegral_hump :
    hump.IsMorse ∧ Knot.unknot.IsotopicB hump ∧ normalizedIntegral hump = 1 := by
  refine ⟨isMorse_hump, unknot_isotopic_hump, ?_⟩
  rw [normalizedIntegral_knot hump isMorse_hump, numCritical_hump]
  change integral hump * Ring.inverse (integral hump) ^ 1 = 1
  rw [pow_one, Ring.mul_inverse_cancel _ isUnit_integral_hump]

/-- The final integral of the hump is the inverse of its Kontsevich integral. -/
theorem finalIntegral_hump : finalIntegral hump = Ring.inverse (integral hump) := by
  rw [finalIntegral_knot hump isMorse_hump, numCritical_hump]
  change integral hump * Ring.inverse (integral hump) ^ 2 = _
  rw [pow_two, ← mul_assoc, Ring.mul_inverse_cancel _ isUnit_integral_hump, one_mul]

/-- The final integral of the hump is a two-sided inverse of its Kontsevich integral. -/
theorem finalIntegral_hump_mul_integral : finalIntegral hump * integral hump = 1 := by
  rw [finalIntegral_hump, Ring.inverse_mul_cancel _ isUnit_integral_hump]

/-- The term of degree two of the final integral of the hump is `-1/24` times the diagram of two
crossing chords: the final integral of the unknot begins `1 - (1/24) X`. -/
theorem finalIntegral_hump_apply_two :
    (finalIntegral hump 2 : ReducedSpace ℂ 1)
      = -((1 / 24 : ℂ) • ReducedSpace.of ℂ crossedChords) := by
  have h := finalIntegral_hump_mul_integral
  have x0 : (integral hump 0 : ReducedSpace ℂ 1) = 1 := IntegralSanity.integral_knot_apply_zero hump
  have x1 : (integral hump 1 : ReducedSpace ℂ 1) = 0 := IntegralSanity.integral_knot_apply_one hump
  have x2 : (integral hump 2 : ReducedSpace ℂ 1)
      = (1 / 24 : ℂ) • ReducedSpace.of ℂ crossedChords := IntegralSanity.integral_hump_apply_two
  have h0 : (finalIntegral hump 0 : ReducedSpace ℂ 1) = 1 := by
    have h' := congrArg (fun x : Completed ℂ 1 => (x 0 : ReducedSpace ℂ 1)) h
    simp only [Completed.mul_apply, Completed.one_apply, if_true] at h'
    have e0 : Finset.HasAntidiagonal.antidiagonal 0 = {((0 : ℕ), (0 : ℕ))} := rfl
    rwa [e0, Finset.sum_singleton, x0, mul_one] at h'
  have h2 := congrArg (fun x : Completed ℂ 1 => (x 2 : ReducedSpace ℂ 1)) h
  simp only [Completed.mul_apply, Completed.one_apply, OfNat.ofNat_ne_zero, if_false] at h2
  have e2 : Finset.HasAntidiagonal.antidiagonal 2 = {((0 : ℕ), (2 : ℕ)), (1, 1), (2, 0)} := by
    decide
  rw [e2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    at h2
  dsimp only at h2
  rw [x0, x1, x2, h0, mul_zero, zero_add, mul_one, one_mul] at h2
  exact eq_neg_of_add_eq_zero_right h2

/-- The round unknot is a Morse knot. -/
theorem isMorse_roundUnknot : roundUnknot.IsMorse :=
  IntegralSanity.isMorse_roundUnknot

/-- The round unknot has one maximum and trivial Kontsevich integral, so its normalised integral
is one. -/
theorem normalizedIntegral_roundUnknot : normalizedIntegral roundUnknot = 1 := by
  rw [normalizedIntegral_knot roundUnknot isMorse_roundUnknot, roundUnknot_eq,
    IntegralSanity.numCritical_roundUnknot, IntegralSanity.integral_roundUnknot]
  change 1 * Ring.inverse (integral hump) ^ 0 = 1
  rw [pow_zero, mul_one]

/-- The final integral of the round unknot is the inverse of `Z(H)`. -/
theorem finalIntegral_roundUnknot : finalIntegral roundUnknot = Ring.inverse (integral hump) := by
  rw [finalIntegral_knot roundUnknot isMorse_roundUnknot, roundUnknot_eq,
    IntegralSanity.numCritical_roundUnknot, IntegralSanity.integral_roundUnknot]
  change 1 * Ring.inverse (integral hump) ^ 1 = _
  rw [pow_one, one_mul]

/-- An instance of the invariance of the two normalisations: the hump and the round unknot are
isotopic Morse knots with different Kontsevich integrals, and they have the same final integral
and the same normalised integral. -/
theorem normalized_hump_eq_roundUnknot :
    hump.IsMorse ∧ roundUnknot.IsMorse ∧ hump.IsotopicB roundUnknot ∧
      integral hump ≠ integral roundUnknot ∧ finalIntegral hump = finalIntegral roundUnknot ∧
      normalizedIntegral hump = normalizedIntegral roundUnknot :=
  ⟨isMorse_hump, IntegralSanity.isMorse_roundUnknot,
    IntegralSanity.unknot_isotopic_hump.symm.trans IntegralSanity.unknot_isotopic_roundUnknot,
    IntegralSanity.integral_hump_ne_integral_roundUnknot,
    finalIntegral_hump.trans finalIntegral_roundUnknot.symm,
    normalizedIntegral_hump.2.2.trans normalizedIntegral_roundUnknot.symm⟩

/-- The two normalisations are different: on the round unknot the normalised integral is one and
the final integral is not, its term of degree two being `-1/24` times the diagram of two crossing
chords. -/
theorem finalIntegral_roundUnknot_ne_normalizedIntegral :
    finalIntegral roundUnknot ≠ normalizedIntegral roundUnknot := by
  rw [finalIntegral_roundUnknot, ← finalIntegral_hump, normalizedIntegral_roundUnknot]
  intro h
  have h2 := congrArg (fun x : Completed ℂ 1 => (x 2 : ReducedSpace ℂ 1)) h
  simp only [Completed.one_apply, OfNat.ofNat_ne_zero, if_false] at h2
  rw [finalIntegral_hump_apply_two, neg_eq_zero] at h2
  exact smul_ne_zero (by norm_num) IntegralSanity.of_crossedChords_ne_zero h2

/-! ### The circle of the horizontal plane, which is not a Morse knot -/

/-- The circle of the horizontal plane is not a Morse knot: the height is constant on it. -/
theorem not_isMorse_unknot : ¬ Knot.unknot.IsMorse :=
  IntegralSanity.numCritical_unknot.2

/-- The final integral of the circle of the horizontal plane, the unknot in a position that is not
a Morse position, is the inverse of `Z(H)`: the value on the Morse unknots. The quotient formed on
the circle itself would be its Kontsevich integral, since the number of its critical points is
read as zero. -/
theorem finalIntegral_unknot : finalIntegral Knot.unknot = Ring.inverse (integral hump) := by
  rw [finalIntegral_eq_of_isotopicB unknot_isotopic_hump, finalIntegral_hump]

/-- The final integral of the circle of the horizontal plane begins `1 - (1/24) X`. -/
theorem finalIntegral_unknot_apply_two :
    (finalIntegral Knot.unknot 2 : ReducedSpace ℂ 1)
      = -((1 / 24 : ℂ) • ReducedSpace.of ℂ crossedChords) := by
  rw [finalIntegral_eq_of_isotopicB unknot_isotopic_hump, finalIntegral_hump_apply_two]

/-- The normalised integral of the circle of the horizontal plane is one. -/
theorem normalizedIntegral_unknot : normalizedIntegral Knot.unknot = 1 := by
  rw [normalizedIntegral_eq_of_isotopicB unknot_isotopic_hump, normalizedIntegral_hump.2.2]

/-- The final integral of the circle of the horizontal plane is not one. -/
theorem finalIntegral_unknot_ne_one : finalIntegral Knot.unknot ≠ 1 := by
  intro h
  have h2 := congrArg (fun x : Completed ℂ 1 => (x 2 : ReducedSpace ℂ 1)) h
  simp only [Completed.one_apply, OfNat.ofNat_ne_zero, if_false] at h2
  rw [finalIntegral_unknot_apply_two, neg_eq_zero] at h2
  exact smul_ne_zero (by norm_num) IntegralSanity.of_crossedChords_ne_zero h2

/-- The passage through Morse position matters. The circle of the horizontal plane has no regular
level and its Kontsevich integral is one; the number of its critical points is read as zero; so
the quotient `Z(K) / Z(H) ^ (c / 2)` formed on the circle itself is one, which is not its final
integral. -/
theorem ofMorse_unknot :
    integral Knot.unknot = 1 ∧ numCritical Knot.unknot 0 = 0 ∧
      finalIntegral.ofMorse Knot.unknot = 1 ∧
      finalIntegral Knot.unknot ≠ finalIntegral.ofMorse Knot.unknot := by
  have h1 : finalIntegral.ofMorse Knot.unknot = 1 := by
    have e : finalIntegral.ofMorse Knot.unknot
        = integral Knot.unknot
          * Ring.inverse (integral hump) ^ (numCritical Knot.unknot 0 / 2) := by
      rw [mul_comm]
      rfl
    rw [e, IntegralSanity.numCritical_unknot.1, Nat.zero_div, pow_zero, mul_one, integral_unknot]
  exact ⟨integral_unknot, IntegralSanity.numCritical_unknot.1, h1,
    h1.symm ▸ finalIntegral_unknot_ne_one⟩

/-- The Kontsevich integral itself has no value on the circle of the horizontal plane: the hump
and the round unknot are Morse knots isotopic to the circle with different Kontsevich integrals,
and the reading on the Morse knots of the isotopy class returns the default value zero. -/
theorem extend_integral_unknot : finalIntegral.extend integral Knot.unknot = 0 :=
  finalIntegral.extend_eq_zero_of_ne not_isMorse_unknot unknot_isotopic_hump isMorse_hump
    (roundUnknot_eq ▸ IntegralSanity.unknot_isotopic_roundUnknot) isMorse_roundUnknot
    IntegralSanity.integral_hump_ne_integral_roundUnknot

/-- On a Morse knot the reading on the Morse knots of the isotopy class changes nothing, even for
a function that is not an isotopy invariant: the Kontsevich integral of the hump is kept. -/
theorem extend_integral_hump : finalIntegral.extend integral hump = integral hump :=
  finalIntegral.extend_of_isMorse integral isMorse_hump

/-! ### The trefoil and connected sums -/

/-- The left-handed trefoil is a Morse knot with six critical points of the height, so with three
maxima. -/
theorem numMaxima_leftTrefoil :
    Knot.leftTrefoil.IsMorse ∧ finalIntegral.numMaxima Knot.leftTrefoil 0 = 3 := by
  refine ⟨Knot.isMorse_leftTrefoil, ?_⟩
  unfold finalIntegral.numMaxima
  rw [numCritical_leftTrefoil]

/-- The term of degree two of the normalised integral of the left-handed trefoil is the diagram of
two crossing chords: the normalised integral of the trefoil begins `1 + X`. -/
theorem normalizedIntegral_leftTrefoil_apply_two :
    (normalizedIntegral Knot.leftTrefoil 2 : ReducedSpace ℂ 1)
      = ReducedSpace.of ℂ crossedChords :=
  Kontsevich.normalizedIntegral_leftTrefoil_apply_two

/-- The term of degree two of the final integral of the left-handed trefoil is `23/24` times the
diagram of two crossing chords, against `-1/24` times this diagram for the unknot. -/
theorem finalIntegral_leftTrefoil_apply_two :
    (finalIntegral Knot.leftTrefoil 2 : ReducedSpace ℂ 1)
      = (23 / 24 : ℂ) • ReducedSpace.of ℂ crossedChords :=
  Kontsevich.finalIntegral_leftTrefoil_apply_two

/-- The normalised integral tells the left-handed trefoil from the unknot. -/
theorem normalizedIntegral_leftTrefoil_ne_unknot :
    normalizedIntegral Knot.leftTrefoil ≠ normalizedIntegral Knot.unknot := by
  rw [normalizedIntegral_unknot]
  exact Kontsevich.normalizedIntegral_leftTrefoil_ne_one

/-- The final integral tells the left-handed trefoil from the unknot. -/
theorem finalIntegral_leftTrefoil_ne_unknot :
    finalIntegral Knot.leftTrefoil ≠ finalIntegral Knot.unknot := by
  rw [finalIntegral_unknot, ← finalIntegral_hump]
  exact Kontsevich.finalIntegral_leftTrefoil_ne_hump

/-- The normalised integral is multiplicative: on a connected sum of two knots, Morse or not, it
is the product of the normalised integrals of the two knots. -/
theorem normalizedIntegral_eq_mul_of_isConnectedSum
    {K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Knot.IsConnectedSum K₁ K₂ K) :
    normalizedIntegral K = normalizedIntegral K₁ * normalizedIntegral K₂ :=
  h.normalizedIntegral_eq_mul

/-- The final integral is not multiplicative: on a connected sum of two knots, Morse or not, it is
the product of the final integrals of the two knots and of `Z(H)`. -/
theorem finalIntegral_eq_of_isConnectedSum
    {K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Knot.IsConnectedSum K₁ K₂ K) :
    finalIntegral K = integral hump * (finalIntegral K₁ * finalIntegral K₂) :=
  h.finalIntegral_eq

/-- Any two knots have a connected sum, and the normalised integral of the sum is the product of
their normalised integrals. -/
theorem exists_isConnectedSum_normalizedIntegral_eq_mul
    (K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Knot.IsConnectedSum K₁ K₂ K ∧
        normalizedIntegral K = normalizedIntegral K₁ * normalizedIntegral K₂ := by
  obtain ⟨K, hK⟩ := Knot.exists_isConnectedSum K₁ K₂
  exact ⟨K, hK, hK.normalizedIntegral_eq_mul⟩

/-! ### Links -/

/-- The connected sum with a series that begins `1 + 0 + ⋯` does not change the terms of degree
zero and one. -/
theorem connectedSum_apply_low (i : Fin n) {a : Completed ℂ 1}
    (ha0 : (a 0 : ReducedSpace ℂ 1) = 1) (ha1 : (a 1 : ReducedSpace ℂ 1) = 0)
    (x : Completed ℂ n) :
    (Completed.connectedSum i a x 0 : ReducedSpace ℂ n) = x 0 ∧
      (Completed.connectedSum i a x 1 : ReducedSpace ℂ n) = x 1 := by
  have e0 : Finset.HasAntidiagonal.antidiagonal 0 = {((0 : ℕ), (0 : ℕ))} := rfl
  have e1 : Finset.HasAntidiagonal.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
  constructor
  · rw [Completed.connectedSum_apply, e0, Finset.sum_singleton]
    dsimp only
    rw [ha0, ReducedSpace.one_eq_of, ReducedSpace.connectedSum_of_empty]
  · rw [Completed.connectedSum_apply, e1, Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only
    rw [ha0, ha1, ReducedSpace.one_eq_of, ReducedSpace.connectedSum_of_empty, map_zero,
      LinearMap.zero_apply, add_zero]

/-- The series `1 / Z(H)` begins `1 + 0 + ⋯`. -/
theorem inverse_integral_hump_apply_low :
    (Ring.inverse (integral hump) 0 : ReducedSpace ℂ 1) = 1 ∧
      (Ring.inverse (integral hump) 1 : ReducedSpace ℂ 1) = 0 := by
  have h := Ring.inverse_mul_cancel _ isUnit_integral_hump
  have x0 : (integral hump 0 : ReducedSpace ℂ 1) = 1 := IntegralSanity.integral_knot_apply_zero hump
  have x1 : (integral hump 1 : ReducedSpace ℂ 1) = 0 := IntegralSanity.integral_knot_apply_one hump
  have e0 : Finset.HasAntidiagonal.antidiagonal 0 = {((0 : ℕ), (0 : ℕ))} := rfl
  have e1 : Finset.HasAntidiagonal.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
  have h0 := congrArg (fun x : Completed ℂ 1 => (x 0 : ReducedSpace ℂ 1)) h
  simp only [Completed.mul_apply, Completed.one_apply, if_true] at h0
  rw [e0, Finset.sum_singleton] at h0
  dsimp only at h0
  rw [x0, mul_one] at h0
  have h1 := congrArg (fun x : Completed ℂ 1 => (x 1 : ReducedSpace ℂ 1)) h
  simp only [Completed.mul_apply, Completed.one_apply, one_ne_zero, if_false] at h1
  rw [e1, Finset.sum_insert (by decide), Finset.sum_singleton] at h1
  dsimp only at h1
  rw [x0, x1, mul_zero, zero_add, mul_one] at h1
  exact ⟨h0, h1⟩

/-- The circles of a Morse link may be corrected in any order: the final integral. -/
theorem foldr_connectedSum_eq_finalIntegral
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) {l : List (Fin n)} (h : l.Perm (List.finRange n)) :
    l.foldr
      (fun i x =>
        Completed.connectedSum i (Ring.inverse (integral hump) ^ finalIntegral.numMaxima L i) x)
      (integral L) = finalIntegral L :=
  (Completed.foldr_connectedSum_perm
    (fun i => Ring.inverse (integral hump) ^ finalIntegral.numMaxima L i) h _).trans
    (Kontsevich.finalIntegral_of_isMorse hL).symm

/-- The circles of a Morse link may be corrected in any order: the normalised integral. -/
theorem foldr_connectedSum_eq_normalizedIntegral
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) {l : List (Fin n)} (h : l.Perm (List.finRange n)) :
    l.foldr
      (fun i x =>
        Completed.connectedSum i
          (Ring.inverse (integral hump) ^ (finalIntegral.numMaxima L i - 1)) x)
      (integral L) = normalizedIntegral L :=
  (Completed.foldr_connectedSum_perm
    (fun i => Ring.inverse (integral hump) ^ (finalIntegral.numMaxima L i - 1)) h _).trans
    (Kontsevich.normalizedIntegral_of_isMorse hL).symm

/-- The Hopf link of two vertical circles is a Morse link. -/
theorem isMorse_roundHopf : roundHopf.IsMorse := by
  intro i s h
  rw [roundHopf_eq, IntegralSanity.roundHopf_eq] at h ⊢
  rw [deriv_height_morseHopf] at h
  rw [deriv_height_morseHopf, Real.deriv_cos]
  intro h'
  have h1 := Real.sin_sq_add_cos_sq s
  have h2 : Real.sin s = 0 := by linarith
  rw [h, h2] at h1
  norm_num at h1

/-- On the Hopf link of two vertical circles each circle has one maximum, so the normalised
integral is the Kontsevich integral. -/
theorem normalizedIntegral_roundHopf : normalizedIntegral roundHopf = integral roundHopf := by
  rw [normalizedIntegral_of_isMorse roundHopf isMorse_roundHopf]
  have h : ∀ i : Fin 2, numCritical roundHopf i / 2 - 1 = 0 := fun i => by
    have := numMaxima_roundHopf i
    unfold finalIntegral.numMaxima at this
    omega
  simp only [h, pow_zero, Completed.connectedSum_one]
  induction List.finRange 2 with
  | nil => rfl
  | cons a l ih => exact ih

/-- On the Hopf link of two vertical circles the final integral is the Kontsevich integral
divided by `Z(H)` along each of the two circles. -/
theorem finalIntegral_roundHopf :
    finalIntegral roundHopf = Completed.connectedSum 0 (Ring.inverse (integral hump))
      (Completed.connectedSum 1 (Ring.inverse (integral hump)) (integral roundHopf)) := by
  rw [finalIntegral_of_isMorse roundHopf isMorse_roundHopf]
  have h : ∀ i : Fin 2, numCritical roundHopf i / 2 = 1 := numMaxima_roundHopf
  simp only [h, pow_one]
  rfl

/-- The term of degree one of the final integral of the Hopf link of two vertical circles is that
of its Kontsevich integral, minus the diagram whose chord joins the two circles: the coefficient
is the linking number of the link. -/
theorem finalIntegral_roundHopf_apply_one :
    (finalIntegral roundHopf 1 : ReducedSpace ℂ 2) = -ReducedSpace.of ℂ mixedChord := by
  obtain ⟨a0, a1⟩ := inverse_integral_hump_apply_low
  rw [finalIntegral_roundHopf, (connectedSum_apply_low 0 a0 a1 _).2,
    (connectedSum_apply_low 1 a0 a1 _).2]
  exact IntegralSanity.integral_roundHopf_apply_one

/-- The term of degree one of the normalised integral of the Hopf link of two vertical circles is
minus the diagram whose chord joins the two circles. -/
theorem normalizedIntegral_roundHopf_apply_one :
    (normalizedIntegral roundHopf 1 : ReducedSpace ℂ 2) = -ReducedSpace.of ℂ mixedChord := by
  rw [normalizedIntegral_roundHopf]
  exact IntegralSanity.integral_roundHopf_apply_one

/-- In the link of the hump and of a round circle beside it the hump has two maxima and the round
circle one. -/
theorem numMaxima_humpBesideCircle : humpBesideCircle.IsMorse ∧
    finalIntegral.numMaxima humpBesideCircle 0 = 2 ∧
      finalIntegral.numMaxima humpBesideCircle 1 = 1 := by
  refine ⟨isMorse_humpBesideCircle, ?_, ?_⟩ <;> unfold finalIntegral.numMaxima
  · rw [numCritical_humpBesideCircle.1]
  · rw [numCritical_humpBesideCircle.2]

/-- **Each circle is divided by its own power of `Z(H)`: the final integral.** For the hump beside a
round circle the Kontsevich integral is divided by `Z(H) ^ 2` along the hump and by `Z(H)` along the
round circle, and with the two powers exchanged it is another series. -/
theorem finalIntegral_humpBesideCircle :
    finalIntegral humpBesideCircle = Completed.connectedSum 0 (Ring.inverse (integral hump) ^ 2)
        (Completed.connectedSum 1 (Ring.inverse (integral hump)) (integral humpBesideCircle)) ∧
      finalIntegral humpBesideCircle ≠ Completed.connectedSum 0 (Ring.inverse (integral hump))
        (Completed.connectedSum 1 (Ring.inverse (integral hump) ^ 2)
          (integral humpBesideCircle)) :=
  ⟨Kontsevich.finalIntegral_humpBesideCircle, finalIntegral_humpBesideCircle_ne⟩

/-- **Each circle is divided by its own power of `Z(H)`: the normalised integral.** For the hump
beside a round circle the Kontsevich integral is divided by `Z(H)` along the hump and not changed
along the round circle, and divided along the round circle instead it is another series. -/
theorem normalizedIntegral_humpBesideCircle :
    normalizedIntegral humpBesideCircle =
        Completed.connectedSum 0 (Ring.inverse (integral hump)) (integral humpBesideCircle) ∧
      normalizedIntegral humpBesideCircle ≠
        Completed.connectedSum 1 (Ring.inverse (integral hump)) (integral humpBesideCircle) :=
  ⟨Kontsevich.normalizedIntegral_humpBesideCircle, normalizedIntegral_humpBesideCircle_ne⟩

end NormalizedSanity

end Kontsevich

namespace Kontsevich

namespace NormalizedSanity

open scoped Manifold

open ChordDiagram

variable {n : ℕ}

/-! ### Links with any number of components, Morse or not

On the Morse links isotopic to a given link each of the two quotients is one and the same series,
and the integral of the link is this series. Both integrals are isotopy invariants of links, and
the normalised integral is the final integral with `Z(H)` joined to every circle. -/

/-- For a link with any number of components the quotient of the Kontsevich integral by the
powers `c / 2` of `Z(H)` is the same series on all the Morse links isotopic to it. -/
theorem exists_forall_finalIntegral_ofMorse_eq
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ x : Completed ℂ n,
      ∀ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        L.IsotopicB L' → L'.IsMorse → finalIntegral.ofMorse L' = x :=
  ⟨finalIntegral L, fun _ h hL' => (LinkInvariance.finalIntegral_eq_ofMorse h hL').symm⟩

/-- For a link with any number of components the quotient of the Kontsevich integral by the
powers `c / 2 - 1` of `Z(H)` is the same series on all the Morse links isotopic to it. -/
theorem exists_forall_normalizedIntegral_ofMorse_eq
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ x : Completed ℂ n,
      ∀ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        L.IsotopicB L' → L'.IsMorse → normalizedIntegral.ofMorse L' = x :=
  ⟨normalizedIntegral L, fun _ h hL' => (LinkInvariance.normalizedIntegral_eq_ofMorse h hL').symm⟩

/-- The final integral of a link with any number of components, Morse or not, is the quotient of
the Kontsevich integral by the powers `c / 2` of `Z(H)` formed on any Morse link isotopic to
it. -/
theorem finalIntegral_link_eq_ofMorse
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : L.IsotopicB L') (hL' : L'.IsMorse) : finalIntegral L = finalIntegral.ofMorse L' :=
  LinkInvariance.finalIntegral_eq_ofMorse h hL'

/-- The normalised integral of a link with any number of components, Morse or not, is the
quotient of the Kontsevich integral by the powers `c / 2 - 1` of `Z(H)` formed on any Morse link
isotopic to it. -/
theorem normalizedIntegral_link_eq_ofMorse
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : L.IsotopicB L') (hL' : L'.IsMorse) :
    normalizedIntegral L = normalizedIntegral.ofMorse L' :=
  LinkInvariance.normalizedIntegral_eq_ofMorse h hL'

/-- The final integral is an isotopy invariant of links with any number of components: isotopic
links, Morse or not, have the same final integral. -/
theorem finalIntegral_link_eq_of_isotopic
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : L.IsotopicB L') : finalIntegral L = finalIntegral L' :=
  LinkInvariance.finalIntegral_eq_of_isotopic h

/-- The normalised integral is an isotopy invariant of links with any number of components:
isotopic links, Morse or not, have the same normalised integral. -/
theorem normalizedIntegral_link_eq_of_isotopic
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : L.IsotopicB L') : normalizedIntegral L = normalizedIntegral L' :=
  LinkInvariance.normalizedIntegral_eq_of_isotopic h

/-- For every link, Morse or not, the normalised integral is the final integral with `Z(H)`
joined to each of its circles. -/
theorem normalizedIntegral_link_eq_foldr_finalIntegral
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    normalizedIntegral L = (List.finRange n).foldr
      (fun i x => Completed.connectedSum i (integral hump) x) (finalIntegral L) :=
  LinkInvariance.normalizedIntegral_eq_foldr_finalIntegral L

/-- Every link with any number of components is isotopic to a Morse link, and its final integral
is the quotient formed on that Morse link. -/
theorem exists_isMorse_finalIntegral_eq_ofMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ L'.IsMorse ∧ finalIntegral L = finalIntegral.ofMorse L' := by
  obtain ⟨L', h, hL'⟩ := L.exists_isotopic_isMorse
  exact ⟨L', h, hL', LinkInvariance.finalIntegral_eq_ofMorse h hL'⟩

/-- Every link with any number of components is isotopic to a Morse link, and its normalised
integral is the quotient formed on that Morse link. -/
theorem exists_isMorse_normalizedIntegral_eq_ofMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ L'.IsMorse ∧ normalizedIntegral L = normalizedIntegral.ofMorse L' := by
  obtain ⟨L', h, hL'⟩ := L.exists_isotopic_isMorse
  exact ⟨L', h, hL', LinkInvariance.normalizedIntegral_eq_ofMorse h hL'⟩

end NormalizedSanity

end Kontsevich

namespace Kontsevich

namespace NormalizedSanity

open scoped Manifold

open ChordDiagram

/-! ### The mirror image, amphicheiral knots and the orders of the terms

The Kontsevich integral commutes with the mirror image: the term of degree `m` of the final and
of the normalised integral of the mirror image of a knot is `(-1) ^ m` times that of the knot.
Hence the integrals of an amphicheiral knot, a knot isotopic to its mirror image, consist only of
terms of even degree; the figure-eight knot is such a knot. The term of degree `m` of the final
integral is a Vassiliev invariant of order at most `m`. -/

/-- The term of degree `m` of the final integral of the mirror image of a knot, Morse or not, is
`(-1) ^ m` times the term of degree `m` of the final integral of the knot. -/
theorem finalIntegral_mirror_apply
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (m : ℕ) :
    (finalIntegral K.mirror m : ReducedSpace ℂ 1) =
      (-1 : ℂ) ^ m • (finalIntegral K m : ReducedSpace ℂ 1) :=
  Kontsevich.finalIntegral_mirror_apply K m

/-- The term of degree `m` of the normalised integral of the mirror image of a knot, Morse or
not, is `(-1) ^ m` times the term of degree `m` of the normalised integral of the knot. -/
theorem normalizedIntegral_mirror_apply
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (m : ℕ) :
    (normalizedIntegral K.mirror m : ReducedSpace ℂ 1) =
      (-1 : ℂ) ^ m • (normalizedIntegral K m : ReducedSpace ℂ 1) :=
  Kontsevich.normalizedIntegral_mirror_apply K m

/-- The final integral of an amphicheiral knot consists only of terms of even degree: if a knot
is isotopic to its mirror image, the terms of odd degree of its final integral vanish. -/
theorem finalIntegral_apply_eq_zero_of_isotopic_mirror
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K.IsotopicB K.mirror) (m : ℕ) (hm : Odd m) :
    (finalIntegral K m : ReducedSpace ℂ 1) = 0 :=
  Kontsevich.finalIntegral_apply_eq_zero_of_isotopic_mirror h hm

/-- The normalised integral of an amphicheiral knot consists only of terms of even degree. -/
theorem normalizedIntegral_apply_eq_zero_of_isotopic_mirror
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K.IsotopicB K.mirror) (m : ℕ) (hm : Odd m) :
    (normalizedIntegral K m : ReducedSpace ℂ 1) = 0 :=
  Kontsevich.normalizedIntegral_apply_eq_zero_of_isotopic_mirror h hm

/-- The Kontsevich integral `Z(K)` and the final integral `I(K)` of an amphicheiral Morse knot
consist only of terms of even degree. -/
theorem integral_apply_eq_zero_of_isotopic_mirror
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) (h : K.IsotopicB K.mirror) (m : ℕ) (hm : Odd m) :
    (integral K m : ReducedSpace ℂ 1) = 0 ∧ (finalIntegral K m : ReducedSpace ℂ 1) = 0 :=
  ⟨Kontsevich.integral_apply_eq_zero_of_isotopic_mirror hK h hm,
    Kontsevich.finalIntegral_apply_eq_zero_of_isotopic_mirror h hm⟩

/-- The figure-eight knot is isotopic to its mirror image, and the terms of odd degree of its
final and of its normalised integral vanish. -/
theorem finalIntegral_figureEight_apply_of_odd :
    Knot.figureEight.IsotopicB Knot.figureEight.mirror ∧
      ∀ m : ℕ, Odd m →
        (finalIntegral Knot.figureEight m : ReducedSpace ℂ 1) = 0 ∧
          (normalizedIntegral Knot.figureEight m : ReducedSpace ℂ 1) = 0 :=
  ⟨Knot.figureEight_isotopic_mirror, fun _ hm =>
    ⟨Kontsevich.finalIntegral_apply_eq_zero_of_isotopic_mirror Knot.figureEight_isotopic_mirror hm,
      Kontsevich.normalizedIntegral_apply_eq_zero_of_isotopic_mirror
        Knot.figureEight_isotopic_mirror hm⟩⟩

/-- The hump is isotopic to its mirror image, and its Kontsevich integral `Z(H)` consists only
of terms of even degree. -/
theorem integral_hump_apply_of_odd :
    hump.mirror.IsotopicB hump ∧
      ∀ m : ℕ, Odd m → (integral hump m : ReducedSpace ℂ 1) = 0 :=
  ⟨mirror_hump_isotopic_hump, fun _ hm => Kontsevich.integral_hump_apply_of_odd hm⟩

/-- The final integral of the right-handed trefoil, the mirror image of the left-handed one,
has the same term of degree two: `23/24` times the diagram of two crossing chords. -/
theorem finalIntegral_rightTrefoil_apply_two :
    (finalIntegral Knot.rightTrefoil 2 : ReducedSpace ℂ 1) =
      (23 / 24 : ℂ) • ReducedSpace.of ℂ crossedChords := by
  change (finalIntegral Knot.leftTrefoil.mirror 2 : ReducedSpace ℂ 1) = _
  rw [Kontsevich.finalIntegral_mirror_apply, finalIntegral_leftTrefoil_apply_two]
  norm_num

/-- The term of degree `m` of the final integral is a Vassiliev invariant of order at most `m`
of all knots, and its symbol sends every chord diagram with `m` chords to its class. -/
theorem isVassilievOfOrderLE_finalIntegral_apply (m : ℕ) :
    Knot.Link.IsVassilievOfOrderLE m
        (fun K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
          finalIntegral K m) ∧
      Vassiliev.IsSymbol m
        (fun K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
          finalIntegral K m) (unframedClass ℂ m) := by
  obtain ⟨v, hM, hV, hS, -⟩ := exists_finalIntegral_degree_isSymbol_of
    (fun _ _ hK hK' h => Invariance.finalIntegral_eq_of_isotopic hK hK' h) m
  have hv : v = fun K => finalIntegral K m := by
    funext K
    obtain ⟨K', h, hK'⟩ := K.exists_isotopic_isMorse
    rw [hV.1 K K' h, hM K' hK', finalIntegral_eq_of_isotopicB h]
  rw [← hv]
  exact ⟨hV, hS⟩

end NormalizedSanity

end Kontsevich
