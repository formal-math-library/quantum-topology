/-
Tests for `Canon.Kontsevich.KnotIntegral`: the Kontsevich integral of a Morse knot in a slab.
-/
import Canon.Kontsevich.KnotIntegral
import Canon.Kontsevich.Integral.Sanity
import Canon.Kontsevich.Normalized
import Canon.Lemmas.Kontsevich.SlabTerms
import Canon.Lemmas.Kontsevich.RoundSlab
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts

/-!
# Tests for the Kontsevich integral of a knot in a slab

* Link: for a knot inside the slab it is the Kontsevich integral of the library for links with one
  component, which integrates over the decreasing sequences of regular levels; in particular it
  does not depend on the slab.
* Small degrees: the term of degree zero is the unit and the term of degree one vanishes, for
  every knot and every slab; so the integral is invertible.
* Values: the round unknot gets the unit; the term of degree two of the hump is `1/24` times the
  diagram of two crossing chords, which is not zero.
* It is not an isotopy invariant: the hump and the round unknot are isotopic Morse knots.
* The slab matters: a slab above or below the knot gives the unit, for the hump a wrong value.
* One chord: over a slab `a < t < b` between the centre and the top of the round unknot, which
  has there a rising and a falling strand, the coefficient of the diagram with one chord is
  `(2πi)⁻¹` times the logarithm of the ratio of the lengths of the chords at the heights `a` and
  `b`. It is `(2πi)⁻¹ log (4/3) / 2` from the height `0` to the height `1/2`, it does not vanish,
  and it adds up when slabs are stacked. The sign `(-1)^↓` and the form `d log (z - z')` of the
  integrand are seen here on a single chord.
-/

namespace Kontsevich

namespace KnotIntegralSanity

open scoped Manifold

open ChordDiagram MeasureTheory

/-! ### Link with the Kontsevich integral of links -/

/-- For a knot inside the slab `a < t < b`, the coefficient of a chord diagram is its coefficient
in the Kontsevich integral of the library: the increasing sequences of non-critical heights of
the slab and the decreasing sequences of regular levels give the same integral. -/
theorem coefficient_eq_integral_coefficient
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {a b : ℝ}
    (hK : ∀ s : ℝ, a < K.height 0 s ∧ K.height 0 s < b) (m : ℕ) (D : OnCircles 1) :
    knotIntegral.coefficient K a b m D = integral.coefficient K m D := by
  rw [integral.coefficient_eq]
  unfold knotIntegral.coefficient knotIntegral.levels
  rw [integral.setIntegral_slab_eq_setIntegral_levels K hK m D]

/-- For a knot inside the slab `a < t < b`, the Kontsevich integral of the knot in the slab is
the Kontsevich integral of the library for links with one component. -/
theorem knotIntegral_eq_integral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {a b : ℝ}
    (hK : ∀ s : ℝ, a < K.height 0 s ∧ K.height 0 s < b) :
    knotIntegral K a b = integral K := by
  funext m
  apply Subtype.ext
  change knotIntegral.term K a b m = integral.term K m
  unfold knotIntegral.term integral.term
  simp only [coefficient_eq_integral_coefficient K hK]

/-- The Kontsevich integral of a knot does not depend on the slab that contains the knot. -/
theorem knotIntegral_eq_of_slab
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {a b a' b' : ℝ}
    (hK : ∀ s : ℝ, a < K.height 0 s ∧ K.height 0 s < b)
    (hK' : ∀ s : ℝ, a' < K.height 0 s ∧ K.height 0 s < b') :
    knotIntegral K a b = knotIntegral K a' b' := by
  rw [knotIntegral_eq_integral K hK, knotIntegral_eq_integral K hK']

/-! ### Small degrees -/

/-- The Kontsevich integral of a knot in a slab begins with the unit of the algebra of chord
diagrams, the diagram without chords, whatever the knot and the slab are. -/
theorem knotIntegral_apply_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (a b : ℝ) :
    (knotIntegral K a b 0 : ReducedSpace ℂ 1) = 1 := by
  change knotIntegral.term K a b 0 = 1
  unfold knotIntegral.term
  rw [ReducedSpace.finsum_order_zero]
  have h : knotIntegral.coefficient K a b 0 (OnCircles.mk (fun _ => []) isCode_empty) = 1 := by
    unfold knotIntegral.coefficient
    have hne : (knotIntegral.levels K a b 0).Nonempty :=
      ⟨fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
    rw [pow_zero, one_mul, integral.setIntegral_integrand_zero K _ hne, if_pos rfl]
  rw [h, one_smul]

/-- The Kontsevich integral of a knot in a slab has no term of degree one: the chord diagram with
one chord has an isolated chord. -/
theorem knotIntegral_apply_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (a b : ℝ) :
    (knotIntegral K a b 1 : ReducedSpace ℂ 1) = 0 :=
  ReducedSpace.finsum_order_one _

/-- The Kontsevich integral of a knot in a slab is invertible in the completed algebra of chord
diagrams on a circle. -/
theorem isUnit_knotIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (a b : ℝ) :
    IsUnit (knotIntegral K a b) :=
  Completed.isUnit_of_apply_zero _ (knotIntegral_apply_zero K a b)

/-! ### Values -/

/-- The hump lies in the slab `-2 < t < 1`. -/
theorem hump_mem_slab (s : ℝ) : -2 < hump.height 0 s ∧ hump.height 0 s < 1 := by
  have h : hump.height 0 = humpHeight := rfl
  rw [h]
  exact ⟨by linarith [le_humpHeight s], by linarith [humpHeight_le s]⟩

/-- The round unknot lies in the slab `-2 < t < 2`. -/
theorem roundUnknot_mem_slab (s : ℝ) :
    -2 < roundUnknot.height 0 s ∧ roundUnknot.height 0 s < 2 := by
  rw [height_roundUnknot]
  exact ⟨by linarith [Real.neg_one_le_sin s], by linarith [Real.sin_le_one s]⟩

/-- Example. The Kontsevich integral of the round unknot, the unit circle of a vertical plane, is
the unit: all its chords are isolated. -/
theorem knotIntegral_roundUnknot : knotIntegral roundUnknot (-2) 2 = 1 := by
  rw [knotIntegral_eq_integral roundUnknot roundUnknot_mem_slab,
    Invariance.integral_roundUnknot]

/-- Example. The term of degree two of the Kontsevich integral of the hump is `1/24` times the
class of the diagram of two crossing chords. -/
theorem knotIntegral_hump_apply_two :
    (knotIntegral hump (-2) 1 2 : ReducedSpace ℂ 1)
      = (1 / 24 : ℂ) • ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [knotIntegral_eq_integral hump hump_mem_slab]
  exact integral_apply_two_of_eq_hump hump (fun _ => rfl) (fun _ _ => rfl)

/-- The term of degree two of the Kontsevich integral of the hump does not vanish. -/
theorem knotIntegral_hump_apply_two_ne_zero :
    (knotIntegral hump (-2) 1 2 : ReducedSpace ℂ 1) ≠ 0 := by
  rw [knotIntegral_hump_apply_two]
  exact smul_ne_zero (by norm_num) (ReducedSpace.of_cross_ne_zero ℂ _)

/-- The Kontsevich integral is not an isotopy invariant of Morse knots: the hump and the round
unknot are isotopic Morse knots of the slab `-2 < t < 2` with different integrals. -/
theorem exists_isotopic_knotIntegral_ne :
    ∃ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse ∧ K'.IsMorse ∧ (∀ s : ℝ, -2 < K.height 0 s ∧ K.height 0 s < 2) ∧
        (∀ s : ℝ, -2 < K'.height 0 s ∧ K'.height 0 s < 2) ∧ K.IsotopicB K' ∧
          knotIntegral K (-2) 2 ≠ knotIntegral K' (-2) 2 := by
  have hH : ∀ s : ℝ, -2 < hump.height 0 s ∧ hump.height 0 s < 2 := fun s =>
    ⟨(hump_mem_slab s).1, by linarith [(hump_mem_slab s).2]⟩
  refine ⟨hump, roundUnknot, IntegralSanity.isMorse_hump, isMorse_roundUnknot, hH,
    roundUnknot_mem_slab,
    IntegralSanity.unknot_isotopic_hump.symm.trans IntegralSanity.unknot_isotopic_roundUnknot,
    ?_⟩
  rw [knotIntegral_eq_of_slab hump hH hump_mem_slab, knotIntegral_roundUnknot]
  intro h
  apply knotIntegral_hump_apply_two_ne_zero
  rw [h, Completed.one_apply, if_neg (by norm_num)]

/-! ### The slab matters -/

/-- If no height of the slab `a < t < b` lies strictly between two heights of the knot, the
coefficients of positive degree vanish: the knot has no chord at a non-critical height of the
slab. -/
theorem coefficient_eq_zero_of_not_between
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {a b : ℝ}
    (h : ∀ t : ℝ, a < t → t < b →
      ¬ ∃ p q : Fin 1 × ℝ, K.height p.1 p.2 < t ∧ t < K.height q.1 q.2)
    {m : ℕ} (hm : m ≠ 0) (D : OnCircles 1) : knotIntegral.coefficient K a b m D = 0 := by
  unfold knotIntegral.coefficient
  rw [integral.setIntegral_eq_zero_of_not_between K D, mul_zero]
  intro τ hτ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  refine ⟨0, fun i s hs => ?_, h _ (hτ.2 0).1.1 (hτ.2 0).1.2⟩
  rw [Subsingleton.elim i 0] at hs ⊢
  exact (hτ.2 0).2 s hs

/-- If no height of the slab `a < t < b` lies strictly between two heights of the knot, for
instance if the slab is above or below the knot, the value is the unit: outside the source's
case, in which the knot lies in the slab, the formula is still read, and it sees the part of the
knot in the slab only. -/
theorem knotIntegral_eq_one_of_not_between
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {a b : ℝ}
    (h : ∀ t : ℝ, a < t → t < b →
      ¬ ∃ p q : Fin 1 × ℝ, K.height p.1 p.2 < t ∧ t < K.height q.1 q.2) :
    knotIntegral K a b = 1 := by
  funext m
  apply Subtype.ext
  rw [Completed.one_apply]
  split_ifs with hm
  · subst hm
    exact knotIntegral_apply_zero K a b
  · change knotIntegral.term K a b m = 0
    unfold knotIntegral.term
    simp only [coefficient_eq_zero_of_not_between K h hm, zero_smul, finsum_zero]

/-- Non-example. In a slab above the hump the formula gives the unit. -/
theorem knotIntegral_hump_above : knotIntegral hump 1 2 = 1 := by
  refine knotIntegral_eq_one_of_not_between hump ?_
  rintro t h1 - ⟨p, q, -, hq⟩
  have h : hump.height q.1 = humpHeight := rfl
  rw [h] at hq
  linarith [humpHeight_le q.2]

/-- In a slab above the hump the term of degree two vanishes, while the Kontsevich integral of
the hump has a term of degree two. -/
theorem knotIntegral_hump_above_apply_two :
    (knotIntegral hump 1 2 2 : ReducedSpace ℂ 1) = 0 := by
  rw [knotIntegral_hump_above, Completed.one_apply, if_neg (by norm_num)]

/-- Non-example. In a slab below the hump the formula gives the unit. -/
theorem knotIntegral_hump_below : knotIntegral hump (-4) (-3) = 1 := by
  refine knotIntegral_eq_one_of_not_between hump ?_
  rintro t - h2 ⟨p, q, hp, -⟩
  have h : hump.height p.1 = humpHeight := rfl
  rw [h] at hp
  linarith [le_humpHeight p.2]

/-- In a slab below the hump the term of degree two vanishes, while the Kontsevich integral of
the hump has a term of degree two. -/
theorem knotIntegral_hump_below_apply_two :
    (knotIntegral hump (-4) (-3) 2 : ReducedSpace ℂ 1) = 0 := by
  rw [knotIntegral_hump_below, Completed.one_apply, if_neg (by norm_num)]

/-- A slab that misses the knot gives a wrong value: the standing assumption that the knot lies
in the slab cannot be dropped. -/
theorem knotIntegral_hump_below_ne : knotIntegral hump (-4) (-3) ≠ knotIntegral hump (-2) 1 := by
  intro h
  apply knotIntegral_hump_apply_two_ne_zero
  rw [← h]
  exact knotIntegral_hump_below_apply_two

/-! ### One chord over a slab -/

/-- Value. Between two heights `0 ≤ a ≤ b < 1` the round unknot has a rising and a falling
strand, joined at the height `t` by one horizontal chord, of length `2 √(1 - t²)`. Over the slab
`a < t < b` the coefficient of the chord diagram with one chord is
`(2πi)⁻¹ (log (1 - a²) - log (1 - b²)) / 2`, which is `(2πi)⁻¹` times the logarithm of the ratio
of the lengths of the chords at the bottom and at the top of the slab: the formula gives
`(2πi)⁻¹ ∫ (-1)^↓ d log (z - z')` with `↓ = 1`, one foot of the chord being on the falling
strand. -/
theorem coefficient_roundUnknot_oneChord {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    knotIntegral.coefficient roundUnknot a b 1 (OnCircles.mk ![[0, 0]] (by decide))
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (((Real.log (1 - a ^ 2) - Real.log (1 - b ^ 2)) / 2 : ℝ) : ℂ) := by
  have h := integral.setIntegral_roundUnknot_oneChord 1 ha hab hb
    (fun q => integral.sign roundUnknot q.1 * integral.sign roundUnknot q.2 *
      integral.chordForm roundUnknot q)
    (fun t h0 h1 => by
      simp only
      rw [integral.sign_roundUnknot_upFoot (by linarith) h1,
        integral.sign_roundUnknot_downFoot (by linarith) h1,
        integral.chordForm_roundUnknot (by linarith) h1]
      push_cast
      ring)
  rw [one_mul] at h
  unfold knotIntegral.coefficient knotIntegral.levels integral.integrand integral.weight
  rw [pow_one]
  exact congrArg _ h

/-- Example. From the height `0` to the height `1/2` the chord of the round unknot shrinks from
the length `2` to the length `√3`, and the coefficient of the chord diagram with one chord over
this slab is `(2πi)⁻¹ log (4/3) / 2`. -/
theorem coefficient_roundUnknot_oneChord_half :
    knotIntegral.coefficient roundUnknot 0 (1 / 2) 1 (OnCircles.mk ![[0, 0]] (by decide))
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((Real.log (4 / 3) / 2 : ℝ) : ℂ) := by
  rw [coefficient_roundUnknot_oneChord le_rfl (by norm_num) (by norm_num), log_one_sub_sq_half]

/-- Over the slab from the height `0` to the height `1/2` the coefficient of the chord diagram
with one chord of the round unknot does not vanish, although the class of that diagram does: the
part of degree one of the integral over a slab is not zero before the diagrams with an isolated
chord are set to zero. -/
theorem coefficient_roundUnknot_oneChord_half_ne_zero :
    knotIntegral.coefficient roundUnknot 0 (1 / 2) 1 (OnCircles.mk ![[0, 0]] (by decide)) ≠ 0 := by
  rw [coefficient_roundUnknot_oneChord_half]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hlog : Real.log (4 / 3) / 2 ≠ 0 := (div_pos (Real.log_pos (by norm_num)) two_pos).ne'
  exact mul_ne_zero (inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero))
    (Complex.ofReal_ne_zero.2 hlog)

/-- The coefficient of the chord diagram with one chord adds up when slabs are stacked: for the
round unknot and heights `0 ≤ a ≤ b ≤ c < 1`, the coefficient over the slab `a < t < c` is the
sum of the coefficients over the slabs `a < t < b` and `b < t < c`. -/
theorem coefficient_roundUnknot_oneChord_add {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c < 1) :
    knotIntegral.coefficient roundUnknot a c 1 (OnCircles.mk ![[0, 0]] (by decide))
      = knotIntegral.coefficient roundUnknot a b 1 (OnCircles.mk ![[0, 0]] (by decide))
        + knotIntegral.coefficient roundUnknot b c 1 (OnCircles.mk ![[0, 0]] (by decide)) := by
  rw [coefficient_roundUnknot_oneChord ha (hab.trans hbc) hc,
    coefficient_roundUnknot_oneChord ha hab (lt_of_le_of_lt hbc hc),
    coefficient_roundUnknot_oneChord (ha.trans hab) hbc hc]
  push_cast
  ring

end KnotIntegralSanity

end Kontsevich
