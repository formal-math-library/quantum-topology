/-
Tests for `Canon.Kontsevich.WeightIntegral`: the integration of a weight system.
-/
import Canon.Kontsevich.WeightIntegral
import Canon.Lemmas.Kontsevich.RealTerms

/-!
# Tests for the integration of a weight system

* The real part of a class of diagrams with complex coefficients: it is taken coefficient by
  coefficient, it keeps the classes of the diagrams and kills their imaginary multiples, and the
  space of diagrams with real coefficients embeds in the complex one with the real part as a
  retraction.
* Every term of the normalised Kontsevich integral of a knot is the image of its real part, so
  that taking the real part loses nothing, and `V(W)(K)` is the sum of the values of `W` at the
  diagrams weighted by the coefficients of the term of degree `m` of `Z̃(K)`; these coefficients
  can be taken rational.
* `V(W)` is an invariant of knots, and it is linear in `W`.
* Values: zero on the trivial knot in every positive degree, so also on the hump; the value of
  `W` at the diagram of two crossing chords on the left trefoil in degree two. So the
  integration of the weight system dual to that diagram tells the trefoil from the trivial knot.
* The Kontsevich integral without normalisation, or with the final normalisation, in the place
  of `Z̃` gives other values: `1/24` on the hump and `-1/24` on the trivial knot for the weight
  system dual to the diagram of two crossing chords.
-/

namespace Kontsevich

namespace WeightIntegralSanity

open scoped Manifold

open ChordDiagram Knot

/-- The diagram of two crossing chords on the circle. -/
noncomputable def crossedChords : OnCircles 1 :=
  OnCircles.mk ![[0, 1, 0, 1]] (by decide)

/-! ### The real part -/

/-- The real part is taken coefficient by coefficient: the multiple of the class of a diagram
by a complex number goes to its multiple by the real part of the number. -/
theorem realPart_smul_of {k : ℕ} (c : ℂ) (D : OnCircles k) :
    ReducedSpace.realPart k (c • ReducedSpace.of ℂ D) = c.re • ReducedSpace.of ℝ D :=
  ReducedSpace.realPart_smul_of c D

/-- The real part keeps the class of a diagram, and kills its multiple by `i`. -/
theorem realPart_of {k : ℕ} (D : OnCircles k) :
    ReducedSpace.realPart k (ReducedSpace.of ℂ D) = ReducedSpace.of ℝ D ∧
      ReducedSpace.realPart k (Complex.I • ReducedSpace.of ℂ D) = 0 := by
  refine ⟨ReducedSpace.realPart_of D, ?_⟩
  rw [ReducedSpace.realPart_smul_of, Complex.I_re, zero_smul]

/-- The real part is not zero: it sends the diagram of two crossing chords to its class in the
space with real coefficients, which is not zero. -/
theorem realPart_of_crossedChords_ne_zero :
    ReducedSpace.realPart 1 (ReducedSpace.of ℂ crossedChords) ≠ 0 := by
  rw [ReducedSpace.realPart_of]
  exact ReducedSpace.of_cross_ne_zero ℝ _

/-- The space of diagrams with real coefficients lies in the space with complex coefficients,
the class of each diagram going to its class, and the real part is a retraction onto it. -/
theorem exists_linearMap_realPart_eq (k : ℕ) :
    ∃ ι : ReducedSpace ℝ k →ₗ[ℝ] ReducedSpace ℂ k,
      (∀ D, ι (ReducedSpace.of ℝ D) = ReducedSpace.of ℂ D) ∧
        ∀ x, ReducedSpace.realPart k (ι x) = x :=
  ReducedSpace.exists_linearMap_realPart_eq k

/-- The real part of a class of degree `m`, as an element of the part of degree `m`, is its
real part. -/
theorem coe_degreeRealPart {k m : ℕ} (x : ReducedSpace.degree ℂ k m) :
    (ReducedSpace.degreeRealPart k m x : ReducedSpace ℝ k) =
      ReducedSpace.realPart k (x : ReducedSpace ℂ k) :=
  rfl

/-! ### The normalised integral is real -/

/-- **Taking the real part loses nothing.** There is a real linear embedding of the space of
diagrams with real coefficients in the space with complex coefficients, sending the class of
each diagram to its class, under which every term of the normalised Kontsevich integral of every
knot is the image of its real part. -/
theorem exists_linearMap_realPart_normalizedIntegral :
    ∃ ι : ReducedSpace ℝ 1 →ₗ[ℝ] ReducedSpace ℂ 1,
      (∀ D, ι (ReducedSpace.of ℝ D) = ReducedSpace.of ℂ D) ∧
        ∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (m : ℕ),
          ι (ReducedSpace.realPart 1 (normalizedIntegral K m : ReducedSpace ℂ 1)) =
            normalizedIntegral K m := by
  obtain ⟨ι, hι, -⟩ := ReducedSpace.exists_linearMap_realPart_eq 1
  refine ⟨ι, hι, fun K m => ?_⟩
  obtain ⟨c, -, h1, h2⟩ := exists_rat_normalizedIntegral_eq K m
  rw [h2, h1, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [map_smul, hι, ← Complex.coe_smul, Complex.ofReal_ratCast]

/-- **`V(W)(K) = W(Z̃(K))`.** If the term of degree `m` of the normalised Kontsevich integral of
the knot `K` is the combination of diagrams with the real coefficients `c`, then the value at
`K` of the integration of a weight system `W` of degree `m` is the sum of the values of `W` at
the diagrams, weighted by `c`. The weight system is given as the restriction to the degree `m`
of a functional on all diagrams. -/
theorem weightIntegral_eq_sum (m : ℕ) (W : ReducedSpace ℝ 1 →ₗ[ℝ] ℝ)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (c : OnCircles 1 →₀ ℝ)
    (h : (normalizedIntegral K m : ReducedSpace ℂ 1) =
      c.sum fun D r => (r : ℂ) • ReducedSpace.of ℂ D) :
    weightIntegral m (W.domRestrict (ReducedSpace.degree ℝ 1 m)) K =
      c.sum fun D r => r * W (ReducedSpace.of ℝ D) := by
  show W (ReducedSpace.realPart 1 (normalizedIntegral K m : ReducedSpace ℂ 1)) = _
  rw [h, ReducedSpace.realPart_sum_ofReal, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [map_smul, smul_eq_mul]

/-- The hypothesis of `weightIntegral_eq_sum` can always be met, and with rational coefficients:
for every knot `K` and every degree `m` there are rational coefficients `c`, on diagrams with
`m` chords, such that the term of degree `m` of the normalised integral of `K` is the
combination of the diagrams with the coefficients `c`, and the integration of every weight
system `W` of degree `m` takes at `K` the value `∑ c D * W(D)`. -/
theorem exists_rat_weightIntegral_eq_sum
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (m : ℕ) :
    ∃ c : OnCircles 1 →₀ ℚ, (∀ D ∈ c.support, D.order = m) ∧
      (normalizedIntegral K m : ReducedSpace ℂ 1) =
        (c.sum fun D q => (q : ℂ) • ReducedSpace.of ℂ D) ∧
      ∀ W : ReducedSpace ℝ 1 →ₗ[ℝ] ℝ,
        weightIntegral m (W.domRestrict (ReducedSpace.degree ℝ 1 m)) K =
          c.sum fun D q => (q : ℝ) * W (ReducedSpace.of ℝ D) := by
  obtain ⟨c, hc, h1, h2⟩ := exists_rat_normalizedIntegral_eq K m
  refine ⟨c, hc, h1, fun W => ?_⟩
  show W (ReducedSpace.realPart 1 (normalizedIntegral K m : ReducedSpace ℂ 1)) = _
  rw [h2, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [map_smul, smul_eq_mul]

/-! ### An invariant of knots, linear in the weight system -/

/-- The integration of a weight system is an invariant of knots: it takes the same value on
isotopic knots. -/
theorem weightIntegral_eq_of_isotopic (m : ℕ) (W : ReducedSpace.degree ℝ 1 m →ₗ[ℝ] ℝ)
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : weightIntegral m W K = weightIntegral m W K' := by
  unfold weightIntegral
  rw [normalizedIntegral_eq_of_isotopicB h]

/-- The integration is additive in the weight system. -/
theorem weightIntegral_add (m : ℕ) (W₁ W₂ : ReducedSpace.degree ℝ 1 m →ₗ[ℝ] ℝ)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    weightIntegral m (W₁ + W₂) K = weightIntegral m W₁ K + weightIntegral m W₂ K :=
  rfl

/-- The integration commutes with the multiplication of the weight system by a real number. -/
theorem weightIntegral_smul (m : ℕ) (a : ℝ) (W : ReducedSpace.degree ℝ 1 m →ₗ[ℝ] ℝ)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    weightIntegral m (a • W) K = a * weightIntegral m W K :=
  rfl

/-! ### Values -/

/-- On the trivial knot the integration of a weight system of positive degree vanishes: the
normalised integral of the trivial knot is one. -/
theorem weightIntegral_unknot {m : ℕ} (hm : m ≠ 0) (W : ReducedSpace.degree ℝ 1 m →ₗ[ℝ] ℝ) :
    weightIntegral m W Knot.unknot = 0 := by
  have h : ReducedSpace.degreeRealPart 1 m (normalizedIntegral Knot.unknot m) = 0 := by
    apply Subtype.ext
    rw [ReducedSpace.coe_degreeRealPart, realPart_normalizedIntegral_unknot, if_neg hm]
    rfl
  unfold weightIntegral
  rw [h, map_zero]

/-- In degree zero the integration of a weight system takes on the trivial knot the value of the
weight system at the diagram without chords. -/
theorem weightIntegral_zero_unknot (W : ReducedSpace ℝ 1 →ₗ[ℝ] ℝ) :
    weightIntegral 0 (W.domRestrict (ReducedSpace.degree ℝ 1 0)) Knot.unknot = W 1 := by
  show W (ReducedSpace.realPart 1 (normalizedIntegral Knot.unknot 0 : ReducedSpace ℂ 1)) = _
  rw [realPart_normalizedIntegral_unknot, if_pos rfl]

/-- On the hump, a trivial knot with four critical points, the integration of a weight system
of positive degree vanishes as well. -/
theorem weightIntegral_hump {m : ℕ} (hm : m ≠ 0) (W : ReducedSpace.degree ℝ 1 m →ₗ[ℝ] ℝ) :
    weightIntegral m W hump = 0 := by
  rw [← weightIntegral_eq_of_isotopic m W Invariance.unknot_isotopic_hump,
    weightIntegral_unknot hm]

/-- On the left trefoil the integration of a weight system of degree two takes the value of the
weight system at the diagram of two crossing chords. -/
theorem weightIntegral_leftTrefoil (W : ReducedSpace ℝ 1 →ₗ[ℝ] ℝ) :
    weightIntegral 2 (W.domRestrict (ReducedSpace.degree ℝ 1 2)) leftTrefoil =
      W (ReducedSpace.of ℝ crossedChords) := by
  show W (ReducedSpace.realPart 1 (normalizedIntegral leftTrefoil 2 : ReducedSpace ℂ 1)) = _
  rw [realPart_normalizedIntegral_leftTrefoil_two]
  rfl

/-- The integration of a weight system of degree two tells the left trefoil from the trivial
knot: for the weight system dual to the diagram of two crossing chords it is one on the trefoil
and zero on the trivial knot. -/
theorem exists_weightIntegral_leftTrefoil_ne_unknot :
    ∃ W : ReducedSpace.degree ℝ 1 2 →ₗ[ℝ] ℝ,
      weightIntegral 2 W leftTrefoil = 1 ∧ weightIntegral 2 W Knot.unknot = 0 := by
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_cross ℝ (0 : Fin 1)
  refine ⟨ε.domRestrict (ReducedSpace.degree ℝ 1 2), ?_, weightIntegral_unknot (by norm_num) _⟩
  rw [weightIntegral_leftTrefoil]
  show ε (ReducedSpace.of ℝ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = 1
  rw [hε, if_pos (by decide)]

/-! ### The normalisation matters -/

/-- The Kontsevich integral without normalisation in the place of `Z̃` does not give the
integration: for the weight system dual to the diagram of two crossing chords it gives `1/24` on
the hump, where the integration vanishes. -/
theorem exists_apply_realPart_integral_hump_ne :
    ∃ W : ReducedSpace ℝ 1 →ₗ[ℝ] ℝ,
      W (ReducedSpace.realPart 1 (integral hump 2 : ReducedSpace ℂ 1)) = 1 / 24 ∧
        weightIntegral 2 (W.domRestrict (ReducedSpace.degree ℝ 1 2)) hump = 0 := by
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_cross ℝ (0 : Fin 1)
  refine ⟨ε, ?_, weightIntegral_hump (by norm_num) _⟩
  rw [realPart_integral_hump_two, map_smul, hε, if_pos (by decide), smul_eq_mul, mul_one]

/-- The final Kontsevich integral in the place of `Z̃` does not give the integration: for the
weight system dual to the diagram of two crossing chords it gives `-1/24` on the trivial knot,
where the integration vanishes. -/
theorem exists_apply_realPart_finalIntegral_unknot_ne :
    ∃ W : ReducedSpace ℝ 1 →ₗ[ℝ] ℝ,
      W (ReducedSpace.realPart 1 (finalIntegral Knot.unknot 2 : ReducedSpace ℂ 1)) = -1 / 24 ∧
        weightIntegral 2 (W.domRestrict (ReducedSpace.degree ℝ 1 2)) Knot.unknot = 0 := by
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_cross ℝ (0 : Fin 1)
  refine ⟨ε, ?_, weightIntegral_unknot (by norm_num) _⟩
  rw [realPart_finalIntegral_unknot_two, map_smul, hε, if_pos (by decide), smul_eq_mul, mul_one]

end WeightIntegralSanity

end Kontsevich
