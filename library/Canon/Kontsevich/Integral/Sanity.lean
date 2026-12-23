/-
Tests for `Canon.Kontsevich.Integral`: the degree zero part, isolated chords, the round unknot, the
Hopf link, the hump, the failure of isotopy invariance, the mirror image and the reversed link,
the number of critical points and the points of a regular level.
-/
import Canon.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.MorseLinks
import Canon.Lemmas.Kontsevich.HopfPairing
import Canon.Lemmas.Kontsevich.HumpCount
import Canon.Lemmas.Kontsevich.HumpCross
import Canon.Lemmas.Kontsevich.MirrorImage
import Canon.Lemmas.Kontsevich.Reversal
import Canon.Lemmas.Kontsevich.RoundPairing
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.Knot.Height
import Canon.Lemmas.Analysis.RegularLevel
import Canon.Knot.Standard
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the Kontsevich integral

* Degree zero: the coefficient of the empty diagram is one, and the part of degree zero of the
  integral is the class of the empty diagram, so that the integral of a knot is invertible. A knot
  has no term of degree one, and a link whose pairings at `m` levels all have an isolated chord
  has no term of degree `m`.
* The round unknot `s ↦ (cos s, 0, sin s)`: its regular levels, its horizontal chords, the signs
  and the form `d log (z - z')` along them, and its integral, which is the unit.
* The Hopf link of two vertical circles: its regular levels, the chords between the two circles,
  and the coefficient of the diagram with one chord joining the two circles, which is the linking
  number `-1`.
* The hump `s ↦ (cos s, 0, sin s + cos² s - 1/2)`: the term of degree two of its integral is
  `1/24` times the diagram of two crossing chords, and it is not zero. Its regular levels; a
  level has six horizontal chords above the local minimum and one below it, so that the part of
  degree two has `36`, `6` or `1` summands on the components of its domain of integration. The
  hump and the round unknot are isotopic Morse knots with different integrals.
* Symmetries, for every link: the part of degree `m` of the integral of the mirror image is
  `(-1) ^ m` times that of the link, and the coefficient of a diagram in the integral of the
  reversed link is the coefficient of the diagram read backwards; the mirror image of the Hopf
  link has the coefficient `1`, the reversed Hopf link `-1` again, and the mirror image and the
  reverse of the hump have the same `1/24`.
* The number of critical points: `2` on the round unknot and on each circle of the Hopf link, `4`
  on the hump, twice the number of maxima on a Morse link, and the default `0` on the circle of
  the horizontal plane, where every point is critical. A regular level meets a component in
  finitely many points, in even number and, on a Morse link, in at most as many points as the
  component has critical points; on the hump in `4` or `2` points.
-/

namespace Kontsevich

namespace IntegralSanity

open scoped Manifold

open ChordDiagram MeasureTheory

variable {n : ℕ}

/-! ### The examples -/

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

/-- The hump: the closed curve `s ↦ (cos s, 0, sin s + cos² s - 1/2)` of the vertical plane
`y = 0`, an unknot with two maxima and two minima of the height. -/
noncomputable def hump :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ s => !₂[Real.cos s, 0, Real.sin s + Real.cos s ^ 2 - 1 / 2])
    (fun _ => contDiff_humpCurve) (fun _ => periodic_humpCurve)
    (fun _ => deriv_humpCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, humpCurve_injective h⟩)

/-- The parameter in `[0, 2π)` of the point of height `t` on the half of the unit circle where
the sine increases. -/
noncomputable def upFoot (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.arcsin t else 2 * Real.pi + Real.arcsin t

/-- The parameter in `[0, 2π)` of the point of height `t` on the half of the unit circle where
the sine decreases. -/
noncomputable def downFoot (t : ℝ) : ℝ := Real.pi - Real.arcsin t

/-- The chord diagram on two circles with a single chord, which joins the two circles. -/
def mixedChord : OnCircles 2 := OnCircles.mk ![[0], [0]] (by decide)

/-- The chord diagram on one circle with two chords that cross. -/
def crossedChords : OnCircles 1 := OnCircles.mk ![[0, 1, 0, 1]] (by decide)

theorem roundUnknot_eq : roundUnknot = Kontsevich.roundUnknot := rfl

theorem roundHopf_eq : roundHopf = morseHopf := rfl

theorem upFoot_eq : upFoot = Kontsevich.upFoot := rfl

theorem downFoot_eq : downFoot = Kontsevich.downFoot := rfl

theorem mixedChord_eq : mixedChord = Kontsevich.mixedChord := rfl

/-! ### Degree zero -/

theorem ofEndpoints_zero (e : Fin 0 → Bool → Fin n × ℝ) :
    ofEndpoints e = OnCircles.mk (fun _ => []) isCode_empty := by
  unfold ofEndpoints
  congr 1

/-- In degree zero the only diagram with a non-zero coefficient is the empty one, and its
coefficient is one. -/
theorem coefficient_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D : OnCircles n) :
    integral.coefficient L 0 D = if D = OnCircles.mk (fun _ => []) isCode_empty then 1 else 0 := by
  unfold integral.coefficient
  rw [pow_zero, one_mul]
  have hset :
      {τ : Fin 0 → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel L (τ j)} = Set.univ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun i => i.elim0, fun j => j.elim0⟩
  rw [hset, Measure.restrict_univ]
  have hint : ∀ τ : Fin 0 → ℝ,
      (∑ᶠ P ∈ {P : Fin 0 → (Fin n × ℝ) × (Fin n × ℝ) |
          (∀ j, integral.IsChord L (τ j) (P j)) ∧
            ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D},
        ∏ j, (integral.sign L (P j).1 * integral.sign L (P j).2 * integral.chordForm L (P j)))
      = if D = OnCircles.mk (fun _ => []) isCode_empty then 1 else 0 := by
    intro τ
    by_cases hD : D = OnCircles.mk (fun _ => []) isCode_empty
    · rw [if_pos hD]
      have : {P : Fin 0 → (Fin n × ℝ) × (Fin n × ℝ) | (∀ j, integral.IsChord L (τ j) (P j)) ∧
          ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D} = Set.univ := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨fun j => j.elim0, by rw [ofEndpoints_zero, hD]⟩
      rw [this, finsum_mem_univ,
        finsum_eq_single _ (default : Fin 0 → (Fin n × ℝ) × (Fin n × ℝ))]
      · simp
      · intro P hP
        exact absurd (Subsingleton.elim P default) hP
    · rw [if_neg hD]
      have : {P : Fin 0 → (Fin n × ℝ) × (Fin n × ℝ) | (∀ j, integral.IsChord L (τ j) (P j)) ∧
          ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D} = ∅ := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ h
        exact hD (by rw [← h, ofEndpoints_zero])
      rw [this, finsum_mem_empty]
  simp only [hint]
  have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) := by
    rw [volume_pi]
    exact Measure.pi_of_empty _ _
  rw [integral_const, hv]
  simp

/-- The part of degree zero of the Kontsevich integral of any link is the class of the diagram
without chords. -/
theorem term_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    integral.term L 0 = ReducedSpace.of ℂ (OnCircles.mk (fun _ => []) isCode_empty) := by
  unfold integral.term
  have h0 : (OnCircles.mk (fun _ : Fin n => ([] : List ℕ)) isCode_empty).order = 0 := by
    rw [OnCircles.order_mk]
    simp
  rw [finsum_eq_single _ (OnCircles.mk (fun _ => []) isCode_empty)]
  · rw [finsum_eq_if, if_pos h0, coefficient_zero, if_pos rfl, one_smul]
  · intro D hD
    rw [coefficient_zero, if_neg hD, zero_smul, finsum_zero]

/-- The Kontsevich integral of any link begins with the diagram without chords, with
coefficient one. -/
theorem integral_apply_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (integral L 0 : ReducedSpace ℂ n)
      = ReducedSpace.of ℂ (OnCircles.mk (fun _ => []) isCode_empty) :=
  term_zero L

/-- The Kontsevich integral of a knot begins with the unit of the algebra of chord diagrams. -/
theorem integral_knot_apply_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (integral K 0 : ReducedSpace ℂ 1) = 1 := by
  rw [integral_apply_zero, ReducedSpace.one_eq_of]

/-- The Kontsevich integral of a knot is invertible in the completed algebra of chord diagrams on
a circle. -/
theorem isUnit_integral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsUnit (integral K) :=
  Completed.isUnit_of_apply_zero _ (integral_knot_apply_zero K)

/-- The Kontsevich integral of a knot has no term of degree one: the only chord diagram with one
chord on a circle has an isolated chord. -/
theorem integral_knot_apply_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (integral K 1 : ReducedSpace ℂ 1) = 0 := by
  change integral.term K 1 = 0
  unfold integral.term
  apply finsum_eq_zero_of_forall_eq_zero
  intro D
  rw [finsum_eq_if]
  split_ifs with h
  · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (hasIsolatedChord_of_order_eq_one h),
      smul_zero]
  · rfl

/-! ### Isolated chords -/

/-- If every pairing of a link at `m` regular levels has an isolated chord, the Kontsevich
integral of the link has no term of degree `m`. -/
theorem integral_apply_eq_zero_of_hasIsolatedChord
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ)
    (h : ∀ (τ : Fin m → ℝ) (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)), StrictAnti τ →
      (∀ j, integral.IsRegularLevel L (τ j)) → (∀ j, integral.IsChord L (τ j) (P j)) →
      (ofEndpoints (fun j b => bif b then (P j).2 else (P j).1)).HasIsolatedChord) :
    (integral L m : ReducedSpace ℂ n) = 0 := by
  change integral.term L m = 0
  unfold integral.term
  apply finsum_eq_zero_of_forall_eq_zero
  intro D
  by_cases hD : D.HasIsolatedChord
  · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, smul_zero, finsum_zero]
  · have hc : integral.coefficient L m D = 0 := by
      unfold integral.coefficient
      rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
      rintro τ ⟨hτ, hreg⟩
      have hempty : {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ) |
          (∀ j, integral.IsChord L (τ j) (P j)) ∧
            ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D} = ∅ := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hP hPD
        exact hD (hPD ▸ h τ P hτ hreg hP)
      rw [hempty, finsum_mem_empty]
    rw [hc, zero_smul, finsum_zero]

/-! ### The round unknot -/

theorem planar_roundUnknot (i : Fin 1) :
    integral.planar roundUnknot i = fun s => ((Real.cos s : ℝ) : ℂ) :=
  rfl

theorem deriv_planar_roundUnknot (i : Fin 1) (s : ℝ) :
    deriv (integral.planar roundUnknot i) s = -(Real.sin s : ℂ) := by
  rw [planar_roundUnknot, ((Real.hasDerivAt_cos s).ofReal_comp).deriv]
  push_cast
  rfl

/-- The regular levels of the round unknot are the heights strictly between `-1` and `1`. -/
theorem isRegularLevel_roundUnknot_iff (t : ℝ) :
    integral.IsRegularLevel roundUnknot t ↔ -1 < t ∧ t < 1 := by
  rw [roundUnknot_eq]
  constructor
  · rintro ⟨⟨p, q, hp, hq⟩, -⟩
    have hp' : Real.sin p.2 < t := hp
    have hq' : t < Real.sin q.2 := hq
    exact ⟨lt_of_le_of_lt (Real.neg_one_le_sin _) hp', lt_of_lt_of_le hq' (Real.sin_le_one _)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(0, -(Real.pi / 2)), (0, Real.pi / 2), ?_, ?_⟩, ?_⟩
    · change Real.sin (-(Real.pi / 2)) < t
      rw [Real.sin_neg, Real.sin_pi_div_two]
      exact h1
    · change t < Real.sin (Real.pi / 2)
      rw [Real.sin_pi_div_two]
      exact h2
    · intro i s hs
      rw [deriv_height_roundUnknot]
      have hs' : Real.sin s = t := hs
      intro hc
      have := Real.sin_sq_add_cos_sq s
      rw [hc, hs'] at this
      nlinarith

/-- The round unknot runs upwards at the rising point of each level. -/
theorem sign_roundUnknot_upFoot {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    integral.sign roundUnknot (0, upFoot t) = 1 := by
  rw [roundUnknot_eq, upFoot_eq]
  unfold integral.sign
  rw [deriv_height_roundUnknot]
  simp only
  rw [cos_upFoot, if_neg (not_lt.2 (halfChord_pos h1 h2).le)]

/-- The round unknot runs downwards at the falling point of each level. -/
theorem sign_roundUnknot_downFoot {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    integral.sign roundUnknot (0, downFoot t) = -1 := by
  rw [roundUnknot_eq, downFoot_eq]
  unfold integral.sign
  rw [deriv_height_roundUnknot]
  simp only
  rw [cos_downFoot, if_pos (neg_lt_zero.2 (halfChord_pos h1 h2))]

/-- Along the round unknot `dz / dt = -tan s`. -/
theorem slope_roundUnknot (s : ℝ) :
    integral.slope roundUnknot (0, s) = -(Real.sin s : ℂ) / (Real.cos s : ℂ) := by
  unfold integral.slope
  rw [deriv_planar_roundUnknot, roundUnknot_eq, deriv_height_roundUnknot]

/-- Along the chord of the round unknot at the height `t` the form `d log (z - z')` is
`d log (2 √(1 - t²)) = -t / (1 - t²) dt`. -/
theorem chordForm_roundUnknot {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    integral.chordForm roundUnknot ((0, upFoot t), (0, downFoot t))
      = ((-t / (1 - t ^ 2) : ℝ) : ℂ) := by
  unfold integral.chordForm
  rw [slope_roundUnknot, slope_roundUnknot, planar_roundUnknot]
  simp only
  rw [upFoot_eq, downFoot_eq, sin_upFoot h1.le h2.le, sin_downFoot h1.le h2.le, cos_upFoot,
    cos_downFoot]
  have hr := halfChord_pos h1 h2
  have hr2 := halfChord_sq h1.le h2.le
  rw [← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  congr 1
  generalize halfChord t = r at hr hr2
  rw [← hr2]
  field_simp
  ring

/-- The horizontal chord of the round unknot at the height of its centre joins the points of
parameters `0` and `π`. -/
theorem isChord_roundUnknot_zero : integral.IsChord roundUnknot 0 ((0, 0), (0, Real.pi)) := by
  have hpi := Real.pi_pos
  refine ⟨⟨le_rfl, by positivity⟩, ⟨hpi.le, by linarith⟩, ?_, ?_, ?_⟩
  · change Real.sin 0 = 0
    exact Real.sin_zero
  · change Real.sin Real.pi = 0
    exact Real.sin_pi
  · rw [Prod.Lex.toLex_lt_toLex]
    right
    exact ⟨rfl, Real.pi_pos⟩

/-- At every height strictly between its lowest and its highest point the round unknot has
exactly one horizontal chord, joining the rising and the falling point of that height. -/
theorem isChord_roundUnknot_iff {t : ℝ} (h1 : -1 < t) (h2 : t < 1)
    (q : (Fin 1 × ℝ) × (Fin 1 × ℝ)) :
    integral.IsChord roundUnknot t q ↔
      q = if 0 ≤ t then ((0, upFoot t), (0, downFoot t))
        else ((0, downFoot t), (0, upFoot t)) := by
  rw [roundUnknot_eq, upFoot_eq, downFoot_eq]
  constructor
  · rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, ha, hb, hlt⟩
    obtain ⟨⟨i, a⟩, ⟨j, b⟩⟩ := q
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    rw [Prod.Lex.toLex_lt_toLex] at hlt
    have hab : a < b := by
      rcases hlt with h | h
      · exact absurd h (lt_irrefl _)
      · exact h.2
    have ha' := eq_upFoot_or_eq_downFoot ha0 ha1 ha
    have hb' := eq_upFoot_or_eq_downFoot hb0 hb1 hb
    simp only at ha' hb' hab
    split_ifs with h0
    · have hud := upFoot_lt_downFoot h0 h2
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact absurd hab (lt_irrefl _)
      · rfl
      · exact absurd hab (not_lt.2 hud.le)
      · exact absurd hab (lt_irrefl _)
    · have hud := downFoot_lt_upFoot h1 (not_le.1 h0)
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact absurd hab (lt_irrefl _)
      · exact absurd hab (not_lt.2 hud.le)
      · rfl
      · exact absurd hab (lt_irrefl _)
  · rintro rfl
    split_ifs with h0
    · refine ⟨⟨upFoot_nonneg h1, upFoot_lt_two_pi h2⟩,
        ⟨(downFoot_pos h2).le, downFoot_lt_two_pi h1⟩,
        sin_upFoot h1.le h2.le, sin_downFoot h1.le h2.le, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]
      right
      exact ⟨rfl, upFoot_lt_downFoot h0 h2⟩
    · refine ⟨⟨(downFoot_pos h2).le, downFoot_lt_two_pi h1⟩,
        ⟨upFoot_nonneg h1, upFoot_lt_two_pi h2⟩,
        sin_downFoot h1.le h2.le, sin_upFoot h1.le h2.le, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]
      right
      exact ⟨rfl, downFoot_lt_upFoot h1 (not_le.1 h0)⟩

/-- Above its highest point and below its lowest point, and at these two points themselves, the
round unknot has no horizontal chord. -/
theorem not_isChord_roundUnknot {t : ℝ} (h : 1 ≤ |t|) (q : (Fin 1 × ℝ) × (Fin 1 × ℝ)) :
    ¬ integral.IsChord roundUnknot t q := by
  rw [roundUnknot_eq]
  rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, ha, hb, hlt⟩
  obtain ⟨⟨i, a⟩, ⟨j, b⟩⟩ := q
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  rw [Prod.Lex.toLex_lt_toLex] at hlt
  have hab : a < b := by
    rcases hlt with h | h
    · exact absurd h (lt_irrefl _)
    · exact h.2
  have ha' := eq_upFoot_or_eq_downFoot ha0 ha1 ha
  have hb' := eq_upFoot_or_eq_downFoot hb0 hb1 hb
  simp only at ha' hb' hab ha
  have hsin : Real.sin a = t := ha
  have hud : Kontsevich.upFoot t = Kontsevich.downFoot t := by
    have ht : t = 1 ∨ t = -1 := by
      rcases le_abs'.1 h with h' | h'
      · right
        have := Real.neg_one_le_sin a
        linarith
      · left
        have := Real.sin_le_one a
        linarith
    rcases ht with rfl | rfl
    · unfold Kontsevich.upFoot Kontsevich.downFoot
      rw [if_pos (by norm_num), Real.arcsin_one]
      ring
    · unfold Kontsevich.upFoot Kontsevich.downFoot
      rw [if_neg (by norm_num), Real.arcsin_neg_one]
      ring
  rw [← hud] at ha' hb'
  have : a = b := by
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rfl
  exact absurd hab (this ▸ lt_irrefl _)

/-- The Kontsevich integral of the round unknot has no term of positive degree: its horizontal
chords do not cross one another, so that every pairing has an isolated chord. -/
theorem integral_roundUnknot_apply_succ (m : ℕ) :
    (integral roundUnknot (m + 1) : ReducedSpace ℂ 1) = 0 := by
  refine integral_apply_eq_zero_of_hasIsolatedChord roundUnknot (m + 1) fun τ P hτ hreg hP => ?_
  refine roundUnknot_pairing_hasIsolatedChord (Nat.succ_pos m) τ hτ
    (fun j => (isRegularLevel_roundUnknot_iff _).1 (hreg j)) P fun j => ?_
  have hj := (isRegularLevel_roundUnknot_iff _).1 (hreg j)
  exact (isChord_roundUnknot_iff hj.1 hj.2 (P j)).1 (hP j)

/-- The Kontsevich integral of the round unknot, a circle in a vertical plane with one maximum
and one minimum of the height, is the unit of the completed algebra of chord diagrams. -/
theorem integral_roundUnknot : integral roundUnknot = 1 := by
  funext m
  apply Subtype.ext
  rw [Completed.one_apply]
  rcases m with _ | m
  · rw [if_pos rfl]
    exact integral_knot_apply_zero roundUnknot
  · rw [if_neg (Nat.succ_ne_zero m)]
    exact integral_roundUnknot_apply_succ m

/-! ### The Hopf link -/

/-- The regular levels of the Hopf link of two vertical circles are the heights strictly between
its lowest point `-1` and its highest point `2`, except the two critical values `0` and `1`
inside this range. -/
theorem isRegularLevel_roundHopf_iff (t : ℝ) :
    integral.IsRegularLevel roundHopf t ↔ (-1 < t ∧ t < 2) ∧ t ≠ 0 ∧ t ≠ 1 := by
  rw [roundHopf_eq]
  exact hopf_regular_iff t

/-- At a regular level the chords from the first to the second circle of the Hopf link join one
of the two points of the first circle to one of the two points of the second: four chords if the
level meets both circles, none otherwise. -/
theorem isChord_roundHopf_iff {t : ℝ} (ht : integral.IsRegularLevel roundHopf t) (a b : ℝ) :
    integral.IsChord roundHopf t ((0, a), (1, b)) ↔
      (0 < t ∧ t < 1) ∧ (a = upFoot t ∨ a = downFoot t) ∧
        (b = upFoot (t - 1) ∨ b = downFoot (t - 1)) := by
  have ht' := (isRegularLevel_roundHopf_iff t).1 ht
  rw [roundHopf_eq, upFoot_eq, downFoot_eq]
  exact hopf_chord_iff ht' a b

/-- Both circles of the Hopf link run upwards at their rising points and downwards at their
falling points. -/
theorem sign_roundHopf {t : ℝ} (h1 : -1 < t) (h2 : t < 1) (i : Fin 2) :
    integral.sign roundHopf (i, upFoot t) = 1 ∧ integral.sign roundHopf (i, downFoot t) = -1 := by
  rw [roundHopf_eq, upFoot_eq, downFoot_eq]
  unfold integral.sign
  simp only [deriv_height_morseHopf]
  rw [cos_upFoot, cos_downFoot, if_neg (not_lt.2 (halfChord_pos h1 h2).le),
    if_pos (neg_lt_zero.2 (halfChord_pos h1 h2))]
  exact ⟨rfl, rfl⟩

/-- The coefficient, in degree one, of the diagram whose chord joins the two circles is the
linking number of the link. For the Hopf link of two vertical circles it is `-1`: the second
circle passes once through the disc of the first, against the normal that the orientation of the
first circle gives to its disc. -/
theorem coefficient_roundHopf_mixedChord : integral.coefficient roundHopf 1 mixedChord = -1 := by
  rw [roundHopf_eq, mixedChord_eq]
  unfold integral.coefficient
  rw [hopf_pairing_integral (integral.IsRegularLevel morseHopf) (integral.IsChord morseHopf)
    (fun q => integral.sign morseHopf q.1 * integral.sign morseHopf q.2 *
      integral.chordForm morseHopf q)
    hopf_regular_iff (fun t q h => h.2.2.2.2)
    (fun t ht a b => hopf_chord_iff ((hopf_regular_iff t).1 ht) a b)
    (fun t h0 h1 => chordWeight_morseHopf_up_up h0 h1)
    (fun t h0 h1 => chordWeight_morseHopf_down_down h0 h1)
    (fun t h0 h1 => chordWeight_morseHopf_up_down h0 h1)
    (fun t h0 h1 => chordWeight_morseHopf_down_up h0 h1)]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- The term of degree one of the Kontsevich integral of the Hopf link is minus the diagram whose
chord joins the two circles: the other diagrams with one chord have an isolated chord. -/
theorem integral_roundHopf_apply_one :
    (integral roundHopf 1 : ReducedSpace ℂ 2) = -ReducedSpace.of ℂ mixedChord := by
  have hc := coefficient_roundHopf_mixedChord
  rw [mixedChord_eq] at hc ⊢
  change integral.term roundHopf 1 = -ReducedSpace.of ℂ Kontsevich.mixedChord
  unfold integral.term
  rw [finsum_eq_single _ Kontsevich.mixedChord]
  · rw [finsum_eq_if, if_pos order_mixedChord, hc, neg_one_smul]
  · intro D hD
    rw [finsum_eq_if]
    split_ifs with h
    · rcases eq_mixedChord_or_hasIsolatedChord h with h' | h'
      · exact absurd h' hD
      · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ h', smul_zero]
    · rfl

/-! ### The hump -/

/-- The coefficient of the diagram of two crossing chords in the Kontsevich integral of the hump
is `1/24`. -/
theorem coefficient_hump_crossedChords : integral.coefficient hump 2 crossedChords = 1 / 24 := by
  have key := integral_cross_of_eq_hump hump.height (integral.planar hump) (fun _ => rfl)
    (fun _ _ => rfl) (by decide)
  unfold integral.coefficient
  simp only [integral.IsRegularLevel, integral.IsChord, integral.sign, integral.slope,
    integral.chordForm]
  unfold crossedChords
  rw [key]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  rw [Complex.I_sq]
  ring

/-- The term of degree two of the Kontsevich integral of the hump is `1/24` times the diagram of
two crossing chords: the other diagrams with two chords on a circle have an isolated chord. -/
theorem integral_hump_apply_two :
    (integral hump 2 : ReducedSpace ℂ 1) = (1 / 24 : ℂ) • ReducedSpace.of ℂ crossedChords := by
  change integral.term hump 2 = _
  unfold integral.term
  have key : ∀ D ∈ OnCircles.ofOrder 1 2, D = crossedChords ∨ D.HasIsolatedChord := by decide
  rw [finsum_eq_single _ crossedChords]
  · rw [finsum_eq_if, if_pos (by decide), coefficient_hump_crossedChords]
  · intro D hD
    rw [finsum_eq_if]
    split_ifs with h
    · rcases key D (OnCircles.mem_ofOrder.2 h) with h' | h'
      · exact absurd h' hD
      · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ h', smul_zero]
    · rfl

/-- The class of the diagram of two crossing chords is not zero in the space of unframed chord
diagrams. -/
theorem of_crossedChords_ne_zero : ReducedSpace.of ℂ crossedChords ≠ 0 :=
  ReducedSpace.of_cross_ne_zero ℂ _

/-- The term of degree two of the Kontsevich integral of the hump is not zero. -/
theorem integral_hump_apply_two_ne_zero : (integral hump 2 : ReducedSpace ℂ 1) ≠ 0 := by
  rw [integral_hump_apply_two]
  exact smul_ne_zero (by norm_num) of_crossedChords_ne_zero

/-- The regular levels of the hump lie strictly between its minimum `-3/2` and its two maxima
`3/4` and differ from its local minimum `1/2`. -/
theorem isRegularLevel_hump_iff (τ : ℝ) :
    integral.IsRegularLevel hump τ ↔ -3 / 2 < τ ∧ τ < 3 / 4 ∧ τ ≠ 1 / 2 :=
  humpHeight_regular_iff' τ

/-- The number of horizontal chords of the hump at a regular level: six between the local
minimum and the maxima, where the level meets the hump in four points, and one below the local
minimum, where it meets it in two. -/
theorem ncard_isChord_hump {τ : ℝ} (hτ : integral.IsRegularLevel hump τ) :
    {q | integral.IsChord hump τ q}.ncard = if 1 / 2 < τ then 6 else 1 := by
  rw [isRegularLevel_hump_iff] at hτ
  exact ncard_isHumpChord hτ.1 hτ.2.1 hτ.2.2

/-- The number of summands of the part of degree `m` of the Kontsevich integral of the hump at
`m` regular levels, that is of choices of a horizontal chord at each level: a factor six for
each level above the local minimum. -/
theorem ncard_pairings_hump {m : ℕ} (τ : Fin m → ℝ)
    (hτ : ∀ j, integral.IsRegularLevel hump (τ j)) :
    {P : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ) | ∀ j, integral.IsChord hump (τ j) (P j)}.ncard =
      ∏ j, if 1 / 2 < τ j then 6 else 1 :=
  ncard_humpPairings τ fun j => (isRegularLevel_hump_iff (τ j)).1 (hτ j)

/-- The numbers of summands of the part of degree two of the Kontsevich integral of the hump on
the components of its domain of integration: `36` where both levels lie above the local
minimum, `6` where only the upper one does, and `1` where both lie below it. -/
theorem ncard_pairings_hump_two {t₁ t₂ : ℝ} (h : t₂ < t₁)
    (h₁ : integral.IsRegularLevel hump t₁) (h₂ : integral.IsRegularLevel hump t₂) :
    {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) |
        ∀ j, integral.IsChord hump (![t₁, t₂] j) (P j)}.ncard =
      if 1 / 2 < t₂ then 36 else if 1 / 2 < t₁ then 6 else 1 := by
  rw [isRegularLevel_hump_iff] at h₁ h₂
  exact ncard_humpPairings_two h₂.1 h h₁.2.1 h₁.2.2 h₂.2.2

/-! ### The Kontsevich integral is not an isotopy invariant -/

/-- The round unknot is a Morse knot. -/
theorem isMorse_roundUnknot : roundUnknot.IsMorse :=
  Kontsevich.isMorse_roundUnknot

/-- The hump is a Morse knot. -/
theorem isMorse_hump : hump.IsMorse := by
  intro i s h
  exact deriv_deriv_humpHeight_ne_zero h

/-- The round unknot is an unknot: a quarter turn about the first coordinate axis takes the circle
of the horizontal plane to it. -/
theorem unknot_isotopic_roundUnknot : Knot.unknot.IsotopicB roundUnknot := by
  have h := Knot.unknot.isotopic_mapEquiv_rotX (Real.pi / 2)
  have he : Knot.unknot.mapEquiv (Knot.rotX (Real.pi / 2)) = roundUnknot := by
    apply Knot.Link.ext
    intro i s
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Knot.mapEquiv_rotX_unknot_apply s
  rwa [he] at h

/-- The hump is an unknot: it is isotopic to the circle of the horizontal plane. -/
theorem unknot_isotopic_hump : Knot.unknot.IsotopicB hump := by
  refine ⟨fun u => Knot.Link.ofContDiff (fun _ => humpFamily u)
    (fun _ => contDiff_humpFamily_right u) (fun _ => periodic_humpFamily u)
    (fun _ => deriv_humpFamily_ne_zero u)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, humpFamily_injective h⟩), ?_, ?_, ?_⟩
  · intro i
    have h := contDiff_humpFamily.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  · apply Knot.Link.ext
    intro i s
    change humpFamily 0 s = Knot.unknotCurve s
    rw [humpFamily_zero]
  · apply Knot.Link.ext
    intro i s
    change humpFamily 1 s = humpCurve s
    rw [humpFamily_one]

/-- The Kontsevich integral is not an isotopy invariant: the hump and the round unknot, two
unknots, have different integrals. -/
theorem integral_hump_ne_integral_roundUnknot : integral hump ≠ integral roundUnknot := by
  intro h
  apply integral_hump_apply_two_ne_zero
  rw [h]
  exact integral_roundUnknot_apply_succ 1

/-- The Kontsevich integral is not an isotopy invariant of Morse knots: there are isotopic Morse
knots, the hump and the round unknot, with different integrals. -/
theorem exists_isotopic_integral_ne :
    ∃ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse ∧ K'.IsMorse ∧ K.IsotopicB K' ∧ integral K ≠ integral K' :=
  ⟨hump, roundUnknot, isMorse_hump, isMorse_roundUnknot,
    unknot_isotopic_hump.symm.trans unknot_isotopic_roundUnknot,
    integral_hump_ne_integral_roundUnknot⟩

/-! ### The mirror image and the reversed link -/

/-- Property. The Kontsevich integral commutes with the reflection in a horizontal plane: the
part of degree `m` of the Kontsevich integral of the mirror image of a link is `(-1) ^ m` times
that of the link. This is the operation `R` of the source on chord diagrams, which multiplies a
diagram with `m` chords by `(-1) ^ m`. -/
theorem integral_mirror_apply
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ) :
    (integral L.mirror m : ReducedSpace ℂ n) = (-1 : ℂ) ^ m • (integral L m : ReducedSpace ℂ n) :=
  Kontsevich.integral_mirror_apply L m

/-- Value. The mirror image of the Hopf link has the opposite linking number: the coefficient of
the chord joining its two circles is `1`. -/
theorem coefficient_mirror_roundHopf_mixedChord :
    integral.coefficient roundHopf.mirror 1 mixedChord = 1 := by
  rw [integral.coefficient_mirror, coefficient_roundHopf_mixedChord]
  norm_num

/-- Value. The term of degree two of the Kontsevich integral of the mirror image of the hump is
that of the hump. -/
theorem integral_mirror_hump_apply_two :
    (integral hump.mirror 2 : ReducedSpace ℂ 1)
      = (1 / 24 : ℂ) • ReducedSpace.of ℂ crossedChords := by
  rw [integral_mirror_apply, integral_hump_apply_two]
  norm_num

/-- Property. The Kontsevich integral commutes with the inversion of the orientation: the
coefficient of the diagram of a Gauss code in the Kontsevich integral of the reversed link is the
coefficient, in the Kontsevich integral of the link, of the diagram of the code read backwards,
which is the same diagram with the orientation of every circle inverted. -/
theorem coefficient_reverse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ)
    {w : Fin n → List ℕ} (hw : IsCode w) :
    integral.coefficient L.reverse m (OnCircles.mk w hw) =
      integral.coefficient L m (OnCircles.mk (fun c => (w c).reverse) hw.reverse) :=
  integral.coefficient_reverse L m hw

/-- Value. Reversing both circles of the Hopf link keeps the linking number: the coefficient of
the chord joining the two circles is `-1` again. -/
theorem coefficient_reverse_roundHopf_mixedChord :
    integral.coefficient roundHopf.reverse 1 mixedChord = -1 := by
  have h : OnCircles.mk (fun c => (![[0], [0]] c).reverse) (IsCode.reverse (by decide)) =
      mixedChord := by decide
  unfold mixedChord
  rw [coefficient_reverse, h]
  exact coefficient_roundHopf_mixedChord

/-- Value. The diagram of two crossing chords read backwards is itself, and its coefficient in
the Kontsevich integral of the reversed hump is `1/24` again. -/
theorem coefficient_reverse_hump_crossedChords :
    integral.coefficient hump.reverse 2 crossedChords = 1 / 24 := by
  have h : OnCircles.mk (fun c => (![[0, 1, 0, 1]] c).reverse) (IsCode.reverse (by decide)) =
      crossedChords := by decide
  unfold crossedChords
  rw [coefficient_reverse, h]
  exact coefficient_hump_crossedChords

/-! ### The number of critical points -/

/-- The height has two critical points on the round unknot, its highest and its lowest point. -/
theorem numCritical_roundUnknot : numCritical roundUnknot 0 = 2 := by
  rw [roundUnknot_eq]
  unfold numCritical
  rw [deriv_height_roundUnknot]
  exact ncard_critical_cos_Ico

/-- The height has two critical points on each circle of the Hopf link. -/
theorem numCritical_roundHopf (i : Fin 2) : numCritical roundHopf i = 2 := by
  rw [roundHopf_eq]
  unfold numCritical
  rw [deriv_height_morseHopf]
  exact ncard_critical_cos_Ico

/-- The height has four critical points on the hump. -/
theorem numCritical_hump : numCritical hump 0 = 4 := by
  unfold numCritical
  exact ncard_critical_humpHeight_Ico

/-- On a Morse link the number of critical points of the height on a component is twice the
number of the points of the component at which the height has a local maximum. -/
theorem numCritical_eq_two_mul_ncard_isLocalMax
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) (i : Fin n) :
    numCritical L i = 2 * {p | ∃ t, L i t = p ∧ IsLocalMax (L.height i) t}.ncard := by
  have h := L.encard_critical_coord_eq_two_mul i 2 (hL i)
  unfold numCritical
  have h' : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (L.height i) s = 0}.encard =
      2 * {p | ∃ t, L i t = p ∧ IsLocalMax (L.height i) t}.encard := h
  rw [Set.ncard, Set.ncard, h', ENat.toNat_mul]
  rfl

/-- The stated default: on the circle of the horizontal plane the height is constant, every
parameter is critical, and the number of critical points is read as zero. This circle is not a
Morse knot. -/
theorem numCritical_unknot : numCritical Knot.unknot 0 = 0 ∧ ¬ Knot.unknot.IsMorse := by
  have hh : Knot.unknot.height 0 = fun _ => 0 := by
    funext s
    change Knot.unknotCurve s 2 = 0
    rfl
  constructor
  · unfold numCritical
    rw [hh]
    have hset : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (fun _ : ℝ => (0 : ℝ)) s = 0}
        = Set.Ico 0 (2 * Real.pi) := by
      ext s
      simp
    rw [hset]
    exact (Set.Ico_infinite Real.two_pi_pos).ncard
  · intro h
    have h0 := h 0 0
    rw [hh] at h0
    simp at h0

/-- On a Morse link the height has an even number of critical points on every component: maxima
and minima alternate. -/
theorem even_numCritical_of_isMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) (i : Fin n) : Even (numCritical L i) := by
  rw [numCritical_eq_two_mul_ncard_isLocalMax L hL i]
  exact even_two_mul _

/-- On a Morse link the height has at least two critical points on every component: a highest
and a lowest point. -/
theorem two_le_numCritical_of_isMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) (i : Fin n) : 2 ≤ numCritical L i := by
  rw [numCritical_eq_two_mul_ncard_isLocalMax L hL i]
  have hfin : {p | ∃ t, L i t = p ∧ IsLocalMax (L.height i) t}.Finite :=
    L.finite_setOf_isLocalMax_coord i 2 (hL i)
  obtain ⟨t, ht⟩ := L.exists_isLocalMax_coord i 2
  have hne : {p | ∃ t, L i t = p ∧ IsLocalMax (L.height i) t}.Nonempty := ⟨L i t, t, rfl, ht⟩
  have hpos := (Set.ncard_pos hfin).2 hne
  omega

/-- The number of critical points of the height is not an isotopy invariant of Morse knots: the
hump has four and the round unknot, which is isotopic to it, has two. This is why the final
Kontsevich integral is corrected by a power of the integral of the hump. -/
theorem exists_isotopic_numCritical_ne :
    ∃ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse ∧ K'.IsMorse ∧ K.IsotopicB K' ∧ numCritical K 0 ≠ numCritical K' 0 :=
  ⟨hump, roundUnknot, isMorse_hump, isMorse_roundUnknot,
    unknot_isotopic_hump.symm.trans unknot_isotopic_roundUnknot, by
      rw [numCritical_hump, numCritical_roundUnknot]
      norm_num⟩

/-- A regular level of a link meets each component in finitely many points, and in an even
number of them: the component crosses the level upwards as often as downwards. -/
theorem finite_and_even_ncard_level
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {τ : ℝ}
    (hτ : integral.IsRegularLevel L τ) (i : Fin n) :
    {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ L.height i s = τ}.Finite ∧
      Even {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ L.height i s = τ}.ncard := by
  have hd : Differentiable ℝ (L.height i) := (L.contDiff_height i).differentiable (by simp)
  have hset : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ L.height i s = τ} =
      {t | t ∈ Set.Ico 0 (0 + 2 * Real.pi) ∧ L.height i t = τ} := by
    ext s
    simp [Set.mem_Ico]
  constructor
  · exact (NondegenerateCritical.finite_level hd (hτ.2 i) 0 (2 * Real.pi)).subset
      fun s hs => ⟨⟨hs.1.1, hs.1.2.le⟩, hs.2⟩
  · rw [hset, Set.ncard, NondegenerateCritical.encard_level_eq_two_mul hd (hτ.2 i)
      (L.periodic_height i) Real.two_pi_pos 0, ENat.toNat_mul]
    exact even_two_mul _

/-- On a Morse link a regular level meets a component in at most as many points as the height
has critical points on the component: between two consecutive points of the level the height
has a critical point. -/
theorem ncard_level_le_numCritical
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) {τ : ℝ} (hτ : integral.IsRegularLevel L τ) (i : Fin n) :
    {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ L.height i s = τ}.ncard ≤ numCritical L i := by
  have hc : ContDiff ℝ 2 (L.height i) := (L.contDiff_height i).of_le (by norm_cast)
  have key := NondegenerateCritical.encard_level_le_encard_critical hc (hL i)
    (L.periodic_height i) Real.two_pi_pos (hτ.2 i) 0
  have hset : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ L.height i s = τ} =
      {t | t ∈ Set.Ico 0 (0 + 2 * Real.pi) ∧ L.height i t = τ} := by
    ext s
    simp [Set.mem_Ico]
  have hset' : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (L.height i) s = 0} =
      {t | t ∈ Set.Ico 0 (0 + 2 * Real.pi) ∧ deriv (L.height i) t = 0} := by
    ext s
    simp [Set.mem_Ico]
  have hfin : {t | t ∈ Set.Ico 0 (0 + 2 * Real.pi) ∧ deriv (L.height i) t = 0}.Finite :=
    (NondegenerateCritical.finite_critical hc (hL i) 0 (2 * Real.pi)).subset
      fun t ht => ⟨⟨ht.1.1, by simpa using ht.1.2.le⟩, ht.2⟩
  unfold numCritical
  rw [hset, hset']
  exact ENat.toNat_le_toNat key hfin.encard_lt_top.ne

/-- The number of points of the hump at a regular level: four between the local minimum and the
maxima, two below the local minimum, so that it jumps by two at the local minimum; both are at
most the number `4` of critical points. -/
theorem ncard_level_hump {τ : ℝ} (hτ : integral.IsRegularLevel hump τ) :
    {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ hump.height 0 s = τ}.ncard =
      if 1 / 2 < τ then 4 else 2 := by
  rw [isRegularLevel_hump_iff] at hτ
  exact ncard_humpLevel hτ.1 hτ.2.1 hτ.2.2

end IntegralSanity

end Kontsevich
