/-
Tests for `Canon.Kontsevich.AlternateNormalization`: the alternately normalised final Kontsevich
integral of a knot.
-/
import Canon.Kontsevich.AlternateNormalization
import Canon.Kontsevich.Normalized.Sanity

/-!
# Tests for the alternately normalised final Kontsevich integral

* The Kontsevich integral `Z(H)` of the hump begins with the diagram without chords and is
  invertible, and it is not one.
* `I'(K)` is the normalised Kontsevich integral of the knot `K`, the normalisation that is one on
  the unknot. For a Morse knot with `c` critical points it is `Z(K) / Z(H) ^ (c / 2 - 1)`, a true
  quotient: times `Z(H) ^ (c / 2 - 1)` it gives `Z(K)` back.
* It is an isotopy invariant of knots.
* Values: `1` on the circle of the horizontal plane, on the hump and on the round unknot, where
  the final integral `I` is the inverse of `Z(H)` and not one; on the left-handed trefoil its
  term of degree two is the diagram of two crossing chords, against `23/24` times this diagram
  for `I`, and it tells the trefoil from the unknot.
* It turns connected sums of knots into products, any two knots have a connected sum, and the
  final integral `I` of a connected sum is not the product of the final integrals of the two
  knots: it is this product times `Z(H)`.
-/

namespace Kontsevich

namespace AlternateNormalizationSanity

open scoped Manifold

open ChordDiagram

/-! ### The factor `Z(H)` -/

/-- The Kontsevich integral of the hump begins with the diagram without chords, it is invertible
in the completed algebra of chord diagrams, and it is not one: its term of degree two is `1/24`
times the diagram of two crossing chords. -/
theorem integral_hump :
    (integral hump 0 : ReducedSpace ℂ 1) = 1 ∧ IsUnit (integral hump) ∧
      (integral hump 2 : ReducedSpace ℂ 1)
        = (1 / 24 : ℂ) • ReducedSpace.of ℂ NormalizedSanity.crossedChords ∧
      integral hump ≠ 1 :=
  ⟨IntegralSanity.integral_knot_apply_zero hump, NormalizedSanity.isUnit_integral_hump,
    NormalizedSanity.integral_hump_apply_two,
    integral_ne_one_of_eq_hump hump (fun _ => rfl) (fun _ _ => rfl)⟩

/-! ### The other descriptions -/

/-- `I'` is the normalised Kontsevich integral, for every knot, Morse or not. -/
theorem alternateFinalIntegral_eq_normalizedIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    alternateFinalIntegral K = normalizedIntegral K :=
  (NormalizedSanity.normalizedIntegral_eq_mul_finalIntegral K).symm

/-- For a Morse knot, `I'(K) = Z(K) / Z(H) ^ (c / 2 - 1)` in the completed algebra of chord
diagrams, where `c` is the number of critical points of the height on the knot. -/
theorem alternateFinalIntegral_of_isMorse
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) :
    alternateFinalIntegral K
      = integral K * Ring.inverse (integral hump) ^ (numCritical K 0 / 2 - 1) := by
  rw [alternateFinalIntegral_eq_normalizedIntegral, NormalizedSanity.normalizedIntegral_knot K hK]

/-- For a Morse knot `I'(K)` is a true quotient: multiplied by `Z(H) ^ (c / 2 - 1)` it gives the
Kontsevich integral of the knot back. -/
theorem alternateFinalIntegral_mul_pow
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) :
    alternateFinalIntegral K * integral hump ^ (numCritical K 0 / 2 - 1) = integral K := by
  rw [alternateFinalIntegral_eq_normalizedIntegral,
    NormalizedSanity.normalizedIntegral_mul_pow K hK]

/-- `I'` is an isotopy invariant of knots: isotopic knots, Morse or not, have the same value. -/
theorem alternateFinalIntegral_eq_of_isotopic
    (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K.IsotopicB K') : alternateFinalIntegral K = alternateFinalIntegral K' := by
  rw [alternateFinalIntegral_eq_normalizedIntegral, alternateFinalIntegral_eq_normalizedIntegral,
    NormalizedSanity.normalizedIntegral_eq_of_isotopic K K' h]

/-! ### Values -/

/-- `I'` is one on the circle of the horizontal plane, which is not a Morse knot. -/
theorem alternateFinalIntegral_unknot : alternateFinalIntegral Knot.unknot = 1 := by
  rw [alternateFinalIntegral_eq_normalizedIntegral, NormalizedSanity.normalizedIntegral_unknot]

/-- `I'` is one on the hump, a Morse unknot with four critical points. -/
theorem alternateFinalIntegral_hump : alternateFinalIntegral hump = 1 := by
  rw [alternateFinalIntegral_eq_normalizedIntegral, NormalizedSanity.normalizedIntegral_hump.2.2]

/-- On the round unknot, a Morse unknot with two critical points, `I'` is one, while the final
integral `I` is the inverse of `Z(H)` and is not one. -/
theorem alternateFinalIntegral_roundUnknot :
    alternateFinalIntegral NormalizedSanity.roundUnknot = 1 ∧
      finalIntegral NormalizedSanity.roundUnknot = Ring.inverse (integral hump) ∧
      finalIntegral NormalizedSanity.roundUnknot ≠ 1 := by
  refine ⟨?_, NormalizedSanity.finalIntegral_roundUnknot, ?_⟩
  · rw [alternateFinalIntegral_eq_normalizedIntegral,
      NormalizedSanity.normalizedIntegral_roundUnknot]
  · have h := NormalizedSanity.finalIntegral_roundUnknot_ne_normalizedIntegral
    rwa [NormalizedSanity.normalizedIntegral_roundUnknot] at h

/-- On the left-handed trefoil the term of degree two of `I'` is the diagram of two crossing
chords, against `23/24` times this diagram for the final integral `I`; so `I'` begins `1 + X` and
tells the trefoil from the unknot. -/
theorem alternateFinalIntegral_leftTrefoil :
    (alternateFinalIntegral Knot.leftTrefoil 2 : ReducedSpace ℂ 1)
        = ReducedSpace.of ℂ NormalizedSanity.crossedChords ∧
      (finalIntegral Knot.leftTrefoil 2 : ReducedSpace ℂ 1)
        = (23 / 24 : ℂ) • ReducedSpace.of ℂ NormalizedSanity.crossedChords ∧
      alternateFinalIntegral Knot.leftTrefoil ≠ alternateFinalIntegral Knot.unknot := by
  refine ⟨?_, NormalizedSanity.finalIntegral_leftTrefoil_apply_two, ?_⟩
  · rw [alternateFinalIntegral_eq_normalizedIntegral]
    exact NormalizedSanity.normalizedIntegral_leftTrefoil_apply_two
  · rw [alternateFinalIntegral_eq_normalizedIntegral, alternateFinalIntegral_eq_normalizedIntegral]
    exact NormalizedSanity.normalizedIntegral_leftTrefoil_ne_unknot

/-! ### Connected sums -/

/-- `I'` turns connected sums into products: on a connected sum of two knots, Morse or not, it is
the product of its values on the two knots. -/
theorem alternateFinalIntegral_eq_mul_of_isConnectedSum
    {K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Knot.IsConnectedSum K₁ K₂ K) :
    alternateFinalIntegral K = alternateFinalIntegral K₁ * alternateFinalIntegral K₂ := by
  rw [alternateFinalIntegral_eq_normalizedIntegral, alternateFinalIntegral_eq_normalizedIntegral,
    alternateFinalIntegral_eq_normalizedIntegral,
    NormalizedSanity.normalizedIntegral_eq_mul_of_isConnectedSum h]

/-- Any two knots have a connected sum, on which `I'` is the product of its values on the two
knots. -/
theorem exists_isConnectedSum_alternateFinalIntegral_eq_mul
    (K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Knot.IsConnectedSum K₁ K₂ K ∧
        alternateFinalIntegral K = alternateFinalIntegral K₁ * alternateFinalIntegral K₂ := by
  obtain ⟨K, hK⟩ := Knot.exists_isConnectedSum K₁ K₂
  exact ⟨K, hK, alternateFinalIntegral_eq_mul_of_isConnectedSum hK⟩

/-- The final integral `I` is not multiplicative, which is what the factor `Z(H)` repairs: on a
connected sum of two knots it is the product of the final integrals of the two knots times
`Z(H)`. -/
theorem finalIntegral_eq_of_isConnectedSum
    {K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Knot.IsConnectedSum K₁ K₂ K) :
    finalIntegral K = integral hump * (finalIntegral K₁ * finalIntegral K₂) :=
  NormalizedSanity.finalIntegral_eq_of_isConnectedSum h

end AlternateNormalizationSanity

end Kontsevich
