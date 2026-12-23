/-
Tests for `Canon.Kontsevich.Invariant`: isolated chords and the framing independence relation,
the class of a series of chord diagrams, the Kontsevich invariant of a link.
-/
import Canon.Kontsevich.Invariant
import Canon.Lemmas.Kontsevich.Invariant
import Canon.Kontsevich.Framed.Sanity
import Canon.Kontsevich.Normalized.Sanity
import Canon.ChordDiagram.Completion.Sanity
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Lemmas.Kontsevich.RationalReduction
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Kontsevich.MorseLinks
import Canon.Lemmas.Jacobi.SupportDiagrams
import Canon.Lemmas.Jacobi.CodeDiagram.ChordSpace

/-!
# Tests for the Kontsevich invariant of a link

* Isolated chords: the diagram of one chord on a circle has one, the diagram of a chord joining
  two circles has none; the classes of the first kind lie in the framing independence relation,
  with the classes of all chord diagrams that have an isolated chord in the wider sense of chord
  diagrams; the empty diagram, one chord and two chords joining two circles, and two crossing
  chords on one circle do not.
* Chord diagrams as Jacobi diagrams: the class of a chord diagram does not depend on the Gauss
  code, it has the degree of the diagram, and the classes satisfy the four-term relations.
* The class of a series of chord diagrams: it exists exactly for the rational series, it is
  unique, it only depends on the series among unframed chord diagrams, its terms are computed
  there, with the coefficients of the series, and they are the same whatever Gauss codes are
  taken for the chord diagrams.
* The Kontsevich invariant: it is the class of the final framed Kontsevich integral of every
  Morse link of the isotopy class with every framing, and the only such series; it is an
  invariant of links, so that neither the Morse position nor the class chosen in the definition
  matters; it is never zero; it begins with the empty diagram; a knot has no
  term of degree one; the unknot has the term `-1/24` times two crossing chords in degree two,
  read on the Jacobi diagrams of two Gauss codes, which is not zero; the Hopf link has minus the chord joining the two circles in degree one,
  which is not zero; and it is given, degree by degree, by the same rational combinations as the
  final Kontsevich integral of the link.
-/

namespace Kontsevich

namespace InvariantSanity

open scoped Manifold

open ChordDiagram Jacobi invariant

variable {n : ℕ}

/-! ### Isolated chords and the framing independence relation -/

/-- Example: the Jacobi diagram of one chord on a circle has an isolated chord. -/
theorem hasIsolatedChord_theta :
    HasIsolatedChord (ListedDiagram.ofCode (n := 1) ![[0, 0]] (by decide)) :=
  hasIsolatedChord_ofCode _ (c := 0) (a := 0) (v := []) rfl

/-- Non-example: the Jacobi diagram of one chord joining two circles has no isolated chord. -/
theorem not_hasIsolatedChord_mixed :
    ¬ HasIsolatedChord (ListedDiagram.ofCode (n := 2) ![[0], [0]] (by decide)) := by
  rintro ⟨x, p, q, l, hl, -⟩
  have h := hl.perm.length_eq
  change (codePlaces ![[0], [0]] x).length = _ at h
  rw [length_codePlaces] at h
  fin_cases x <;> simp at h

/-- The class of a chord diagram on `n` circles with an isolated chord, in the sense of chord
diagrams (a chord with both feet on one circle and one arc between them closed under chords),
lies in the framing independence relation among Jacobi diagrams. -/
theorem chordClass_mem_framingIndependence_of_hasIsolatedChord {D : OnCircles n}
    (hD : D.HasIsolatedChord) : SupportSpace.chordClass ℚ D ∈ framingIndependence n :=
  chordClass_mem_framingIndependence hD

/-- The class of one chord on a circle lies in the framing independence relation. -/
theorem chordClass_theta_mem :
    SupportSpace.chordClass ℚ (OnCircles.mk ![[0, 0]] (by decide) : OnCircles 1)
      ∈ framingIndependence 1 :=
  chordClass_mem_framingIndependence OnCircles.hasIsolatedChord_theta

/-- The class of the empty diagram does not lie in the framing independence relation. -/
theorem of_empty_not_mem :
    SupportSpace.of ℚ _ (ListedDiagram.empty (Fin n)) ∉ framingIndependence n := by
  intro h
  have h0 := mixedIndicator_eq_zero_of_mem h
  rw [SupportSpace.mixedIndicator_of, if_pos ⟨inferInstanceAs (IsEmpty Empty),
    fun x p => p.elim⟩] at h0
  exact one_ne_zero h0

/-- The class of one chord joining two circles does not lie in the framing independence
relation. -/
theorem chordClass_mixed_not_mem :
    SupportSpace.chordClass ℚ (OnCircles.mk ![[0], [0]] (by decide) : OnCircles 2)
      ∉ framingIndependence 2 := by
  intro h
  have h0 := mixedIndicator_eq_zero_of_mem h
  rw [SupportSpace.mixedIndicator_chordClass ℚ _ (by decide)] at h0
  exact one_ne_zero h0

/-- The class of two chords joining two circles does not lie in the framing independence
relation, although on each circle their feet are neighbours: the feet of an isolated chord are
the two ends of one chord. -/
theorem chordClass_twoMixed_not_mem :
    SupportSpace.chordClass ℚ (OnCircles.mk ![[0, 1], [0, 1]] (by decide) : OnCircles 2)
      ∉ framingIndependence 2 := by
  intro h
  have h0 := mixedIndicator_eq_zero_of_mem h
  rw [SupportSpace.mixedIndicator_chordClass ℚ _ (by decide)] at h0
  exact one_ne_zero h0

/-- The class of two crossing chords on one circle does not lie in the framing independence
relation: neither chord is isolated, and the Alexander–Conway weight system tells the diagram
from the relation. -/
theorem chordClass_crossed_not_mem :
    SupportSpace.chordClass ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide) : OnCircles 1)
      ∉ framingIndependence 1 :=
  invariant.chordClass_crossed_not_mem

/-! ### Chord diagrams as Jacobi diagrams -/

/-- The class of a chord diagram among Jacobi diagrams is the class of the Jacobi diagram of any
of its Gauss codes: the code that is chosen does not matter. -/
theorem chordClass_mk_eq {w : Fin n → List ℕ} (hw : IsCode w) :
    SupportSpace.chordClass ℚ (OnCircles.mk w hw)
      = SupportSpace.of ℚ _ (ListedDiagram.ofCode w hw) :=
  SupportSpace.chordClass_mk ℚ hw

/-- A chord diagram with `d` chords is a Jacobi diagram of degree `d`. -/
theorem chordClass_mem_degreePart_order (D : OnCircles n) :
    SupportSpace.chordClass ℚ D ∈ SupportSpace.degreePart ℚ (fun _ : Fin n => true) D.order :=
  SupportSpace.chordClass_mem_degreePart ℚ D

/-- The classes of chord diagrams satisfy the four-term relations among Jacobi diagrams, where
these follow from the STU relations: a linear map from the space of chord diagrams modulo the
four-term relations sends every chord diagram to its class. -/
theorem exists_linearMap_chordClass :
    ∃ f : ChordDiagram.Space ℚ n →ₗ[ℚ] SupportSpace ℚ fun _ : Fin n => true,
      ∀ D : OnCircles n, f (Space.of ℚ D) = SupportSpace.chordClass ℚ D :=
  ⟨SupportSpace.ofChordSpace ℚ n, SupportSpace.ofChordSpace_of ℚ⟩

/-! ### The completed space -/

/-- A sequence lies in the completed space when its term of each degree is the class of an element
of that degree of the space of Jacobi diagrams. -/
theorem mem_completed_iff
    (x : ℕ → (SupportSpace ℚ fun _ : Fin n => true) ⧸ framingIndependence n) :
    x ∈ Completed n ↔ ∀ d, ∃ a ∈ SupportSpace.degreePart ℚ (fun _ : Fin n => true) d,
      (framingIndependence n).mkQ a = x d :=
  Iff.rfl

/-! ### The class of a series of chord diagrams -/

/-- A series of chord diagrams that has a class is rational. -/
theorem isRational_of_isClassOf {y : Space.Completed ℂ n} {x : Completed n}
    (h : IsClassOf y x) : y.IsRational := fun d =>
  let ⟨c, hc, hy, _⟩ := h d
  ⟨c, hc, hy⟩

/-- A series of chord diagrams has a class exactly when it is rational. -/
theorem exists_isClassOf_iff {y : Space.Completed ℂ n} :
    (∃ x : Completed n, IsClassOf y x) ↔ y.IsRational :=
  ⟨fun ⟨_, h⟩ => isRational_of_isClassOf h, exists_isClassOf⟩

/-- Non-example: the unit series times the imaginary unit is not rational, and has no class. -/
theorem not_exists_isClassOf_I_smul_one :
    ¬ ∃ x : Completed 1, IsClassOf (Complex.I • (1 : Space.Completed ℂ 1)) x :=
  fun ⟨_, h⟩ =>
    CompletionSanity.space_not_isRational_I_smul_one (isRational_of_isClassOf h)

/-- The class of a series of chord diagrams is unique: it does not depend on the rational
combinations of chord diagrams that are chosen for the terms of the series. -/
theorem isClassOf_unique {y : Space.Completed ℂ n} {x x' : Completed n} (hx : IsClassOf y x)
    (hx' : IsClassOf y x') : x = x' :=
  hx.unique hx'

/-- The class chosen for a rational series is the only one: whatever series is the class of `y`,
it is the value of `classOf`. -/
theorem classOf_eq {y : Space.Completed ℂ n} (hy : y.IsRational) {x : Completed n}
    (hx : IsClassOf y x) : (classOf y hy).1 = x :=
  (classOf y hy).2.unique hx

/-- Two series of chord diagrams that agree among unframed chord diagrams have the same class:
the diagrams with an isolated chord do not count. -/
theorem isClassOf_eq_of_toReduced_eq {y y' : Space.Completed ℂ n} {x x' : Completed n}
    (hx : IsClassOf y x) (hx' : IsClassOf y' x')
    (h : Space.Completed.toReduced ℂ n y = Space.Completed.toReduced ℂ n y') : x = x' :=
  hx.eq_of_toReduced_eq hx' h

/-- Value: where the term of degree `d` of the series is `q` times one chord diagram, among
unframed chord diagrams, the term of degree `d` of the class is `q` times the class of the Jacobi
diagram that the chord diagram is, with the same coefficient in every degree. -/
theorem isClassOf_apply_single {y : Space.Completed ℂ n} {x : Completed n} (h : IsClassOf y x)
    {d : ℕ} (D : OnCircles n) (q : ℚ)
    (hy : Space.toReduced ℂ n (y d) = algebraMap ℚ ℂ q • ReducedSpace.of ℂ D) :
    x.1 d = (framingIndependence n).mkQ (q • SupportSpace.chordClass ℚ D) := by
  rw [h.apply_eq (Finsupp.single D q)
    (by rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul]), hy]),
    Finsupp.sum_single_index (by rw [zero_smul])]

/-- The Gauss code that is chosen for a chord diagram does not matter. Where `x` is the class of
`y`, the term `x d` is the class modulo FI of the combination `∑ c D • [w D]` of the Jacobi
diagrams of Gauss codes `w D` of the chord diagrams `D`, whatever Gauss code `w D` is taken for
each chord diagram `D`. -/
theorem isClassOf_apply_ofCode {y : Space.Completed ℂ n} {x : Completed n} (h : IsClassOf y x)
    (d : ℕ) :
    ∃ c : OnCircles n →₀ ℚ, (∀ D ∈ c.support, D.order = d) ∧
      (y d : Space ℂ n) = (c.sum fun D q => algebraMap ℚ ℂ q • Space.of ℂ D) ∧
      ∀ (w : OnCircles n → Fin n → List ℕ) (hw : ∀ D, IsCode (w D)),
        (∀ D, OnCircles.mk (w D) (hw D) = D) →
        x.1 d = (framingIndependence n).mkQ
          (c.sum fun D q => q • SupportSpace.of ℚ _ (ListedDiagram.ofCode (w D) (hw D))) := by
  obtain ⟨c, hc, hy, hx⟩ := h d
  refine ⟨c, hc, hy, fun w hw hmk => ?_⟩
  rw [hx]
  congr 1
  refine Finsupp.sum_congr fun D _ => ?_
  rw [← SupportSpace.chordClass_mk ℚ (hw D), hmk D]

/-- Value: the series `exp (Θ / 2)` of the powers of the diagram with one chord, by which the
framed integral of a knot is multiplied when its framing is raised by one, has a class, and the
class has no term of positive degree. -/
theorem isClassOf_expTheta :
    (∃ x : Completed 1, IsClassOf (framedIntegral.expTheta (1 / 2)) x) ∧
      ∀ x : Completed 1, IsClassOf (framedIntegral.expTheta (1 / 2)) x →
        ∀ d, x.1 (d + 1) = 0 := by
  constructor
  · have h := framedIntegral.isRational_expTheta (1 / 2)
    rw [show ((1 / 2 : ℚ) : ℂ) = 1 / 2 by push_cast; rfl] at h
    exact exists_isClassOf h
  · intro x hx d
    have h := hx.apply_eq (d := d + 1) 0 (by
      rw [FramedSanity.expTheta_apply, map_smul, Space.toReduced_theta_pow ℂ (Nat.succ_ne_zero d),
        smul_zero, Finsupp.sum_zero_index])
    rw [h, Finsupp.sum_zero_index, map_zero]

/-! ### The Kontsevich invariant -/

/-- The defining property, for every link: the Kontsevich invariant of `L` is the class of the
final framed Kontsevich integral of every Morse link isotopic to `L`, with every framing. -/
theorem isClassOf_invariant_of_isMorse
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (hL' : L'.IsMorse) (w : Fin n → ℤ) :
    IsClassOf (finalFramedIntegral L' w) (invariant L) :=
  isClassOf_invariant h hL' w

/-- Every link has a Morse link isotopic to it whose framed invariant, with every framing, has the
invariant of the link as its class. -/
theorem exists_isMorse_isClassOf_invariant
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ L'.IsMorse ∧
        ∀ w : Fin n → ℤ, IsClassOf (finalFramedIntegral L' w) (invariant L) := by
  obtain ⟨L', h, hL'⟩ := Knot.Link.exists_isotopic_isMorse L
  exact ⟨L', h, hL', fun w => isClassOf_invariant h hL' w⟩

/-- The invariant is the only series that is the class of the framed invariant: one Morse link
of the isotopy class and one framing determine it. -/
theorem invariant_eq_iff
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (hL' : L'.IsMorse) (w : Fin n → ℤ) (x : Completed n) :
    invariant L = x ↔ IsClassOf (finalFramedIntegral L' w) x :=
  ⟨fun e => e ▸ isClassOf_invariant h hL' w, invariant_eq_of_isClassOf h hL' w⟩

/-- The Morse position chosen in the definition does not matter, nor does the zero framing: the
class of the final framed integral of any Morse link isotopic to `L`, with any framing, is the
invariant of `L`. -/
theorem classOf_finalFramedIntegral_eq_invariant
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (hL' : L'.IsMorse) (w : Fin n → ℤ) :
    (classOf (finalFramedIntegral L' w) (isRational_finalFramedIntegral_of_isMorse L' hL' w)).1
      = invariant L :=
  classOf_eq _ (isClassOf_invariant h hL' w)

/-- The Morse position chosen for a link has the invariant of the link. -/
theorem invariant_morsePosition
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    invariant (morsePosition L).1 = invariant L :=
  (invariant_eq_of_isotopic (morsePosition L).2.1).symm

/-- The class does not depend on the framing: the final framed integrals of a Morse link with two
framings have the same class. -/
theorem isClassOf_framing
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsMorse) (w w' : Fin n → ℤ) {x x' : Completed n}
    (hx : IsClassOf (finalFramedIntegral L w) x) (hx' : IsClassOf (finalFramedIntegral L w') x') :
    x = x' :=
  ((invariant_eq_iff (Knot.Link.IsotopicB.refl L) hL w x).mpr hx).symm.trans
    ((invariant_eq_iff (Knot.Link.IsotopicB.refl L) hL w' x').mpr hx')

/-- The Kontsevich invariant is an invariant of links: isotopic links have the same invariant. -/
theorem invariant_eq_of_isotopicB
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : invariant L = invariant L' :=
  invariant_eq_of_isotopic h

/-- The Kontsevich invariant and the final Kontsevich integral, the same invariant among unframed
chord diagrams with complex coefficients: in every degree one rational combination of chord
diagrams gives the term of both. -/
theorem exists_finalIntegral_eq_and_invariant_apply_eq
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (d : ℕ) :
    ∃ c : OnCircles n →₀ ℚ, (∀ D ∈ c.support, D.order = d) ∧
      (finalIntegral L d : ReducedSpace ℂ n)
        = (c.sum fun D q => algebraMap ℚ ℂ q • ReducedSpace.of ℂ D) ∧
      (invariant L).1 d = (framingIndependence n).mkQ
        (c.sum fun D q => q • SupportSpace.chordClass ℚ D) :=
  exists_finalIntegral_eq_and_invariant_eq L d

/-- Value: the Kontsevich invariant of every link begins with the class of the empty diagram. -/
theorem invariant_apply_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (invariant L).1 0
      = (framingIndependence n).mkQ (SupportSpace.of ℚ _ (ListedDiagram.empty (Fin n))) := by
  obtain ⟨L₀, h₀, hM₀⟩ := Knot.Link.exists_isotopic_isMorse L
  have h := (isClassOf_invariant h₀ hM₀ 0).apply_eq (d := 0)
    (Finsupp.single (OnCircles.mk (fun _ : Fin n => ([] : List ℕ)) isCode_empty) 1) (by
      rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul]), map_one, one_smul,
        (FramedSanity.finalFramedIntegral_apply_zero_one L₀ 0).1,
        ← Space.Completed.toReduced_apply, FramedSanity.toReduced_framedIntegral,
        integral_apply_zero])
  rw [h, Finsupp.sum_single_index (by rw [zero_smul]), one_smul, SupportSpace.chordClass_empty]

/-- The Kontsevich invariant of a link is never zero: its term of degree zero is the class of the
empty diagram, which does not lie in the framing independence relation. -/
theorem invariant_ne_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    invariant L ≠ 0 := by
  intro h
  have h0 := invariant_apply_zero L
  rw [h] at h0
  exact of_empty_not_mem ((Submodule.Quotient.mk_eq_zero _).mp h0.symm)

/-- Value: the Kontsevich invariant of a knot has no term of degree one. -/
theorem invariant_knot_apply_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (invariant K).1 1 = 0 := by
  obtain ⟨K₀, h₀, hM₀⟩ := Knot.Link.exists_isotopic_isMorse K
  have h := (isClassOf_invariant h₀ hM₀ 0).apply_eq (d := 1) 0 (by
    rw [finalFramedIntegral_apply_one, Finsupp.sum_zero_index]
    simp)
  rw [h, Finsupp.sum_zero_index, map_zero]

/-- Value: the term of degree two of the Kontsevich invariant of the unknot, here the round
circle in a vertical plane, is `-1/24` times the class of the diagram of two crossing chords. -/
theorem invariant_roundUnknot_apply_two :
    (invariant roundUnknot).1 2
      = (framingIndependence 1).mkQ ((-1 / 24 : ℚ) •
          SupportSpace.chordClass ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) := by
  have h := (isClassOf_invariant (Knot.Link.IsotopicB.refl roundUnknot) isMorse_roundUnknot
    0).apply_eq (d := 2) (Finsupp.single (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) (-1 / 24)) (by
      rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul]),
        FramedSanity.finalFramedIntegral_roundUnknot_apply_two, map_smul, map_sub,
        Space.toReduced_of, Space.toReduced_of,
        ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (D := OnCircles.mk ![[0, 0, 1, 1]]
          (by decide)) (by decide), zero_sub, smul_neg, ← neg_smul]
      congr 1
      rw [map_div₀, map_neg, map_one]
      norm_num)
  rw [h, Finsupp.sum_single_index (by rw [zero_smul])]

/-- Value on Jacobi diagrams, for two Gauss codes of one chord diagram: the term of degree two of
the Kontsevich invariant of the unknot is `-1/24` times the class of the Jacobi diagram of the
Gauss code `0101`, and also `-1/24` times that of the Gauss code `1010`, which reads the same
two crossing chords from another point of the circle. -/
theorem invariant_roundUnknot_apply_two_ofCode :
    (invariant roundUnknot).1 2
        = (framingIndependence 1).mkQ ((-1 / 24 : ℚ) •
            SupportSpace.of ℚ _ (ListedDiagram.ofCode (n := 1) ![[0, 1, 0, 1]] (by decide)))
      ∧ (invariant roundUnknot).1 2
        = (framingIndependence 1).mkQ ((-1 / 24 : ℚ) •
            SupportSpace.of ℚ _ (ListedDiagram.ofCode (n := 1) ![[1, 0, 1, 0]] (by decide))) := by
  have h : OnCircles.mk (k := 1) ![[1, 0, 1, 0]] (by decide)
      = OnCircles.mk ![[0, 1, 0, 1]] (by decide) :=
    OnCircles.mk_eq_of_isRotated _ _ fun c => by
      fin_cases c
      exact ⟨1, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [invariant_roundUnknot_apply_two, SupportSpace.chordClass_mk]
  · rw [invariant_roundUnknot_apply_two, ← h, SupportSpace.chordClass_mk]

/-- The term of degree two of the Kontsevich invariant of the unknot is not zero: the invariant
of the unknot is not the empty diagram alone. -/
theorem invariant_roundUnknot_apply_two_ne_zero : (invariant roundUnknot).1 2 ≠ 0 := by
  rw [invariant_roundUnknot_apply_two]
  intro h
  exact invariant.chordClass_crossed_not_mem ((Submodule.smul_mem_iff _ (by norm_num)).mp
    ((Submodule.Quotient.mk_eq_zero _).mp h))

/-- The unknot in three positions, the horizontal circle, which is not a Morse knot, the round
circle in a vertical plane and the hump with two maxima, has one Kontsevich invariant. -/
theorem invariant_unknot :
    invariant Knot.unknot = invariant roundUnknot ∧ invariant hump = invariant roundUnknot :=
  ⟨invariant_eq_of_isotopic Invariance.unknot_isotopic_roundUnknot,
    invariant_eq_of_isotopic
      (Invariance.unknot_isotopic_hump.symm.trans Invariance.unknot_isotopic_roundUnknot)⟩

/-- Value, for a link with two components: the term of degree one of the Kontsevich invariant of
the Hopf link of two vertical circles is minus the class of the chord joining the two circles. -/
theorem invariant_roundHopf_apply_one :
    (invariant FramedSanity.roundHopf).1 1
      = (framingIndependence 2).mkQ ((-1 : ℚ) •
          SupportSpace.chordClass ℚ (OnCircles.mk ![[0], [0]] (by decide))) := by
  have h := (isClassOf_invariant (Knot.Link.IsotopicB.refl FramedSanity.roundHopf)
    NormalizedSanity.isMorse_roundHopf 0).apply_eq (d := 1)
    (Finsupp.single (OnCircles.mk ![[0], [0]] (by decide)) (-1)) (by
      rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul]),
        FramedSanity.finalFramedIntegral_roundHopf_apply_one, map_add, map_add, map_neg,
        map_smul, map_smul, Space.toReduced_of, Space.toReduced_of, Space.toReduced_of,
        ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (D := OnCircles.mk ![[0, 0], []]
          (by decide)) (by decide),
        ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (D := OnCircles.mk ![[], [0, 0]]
          (by decide)) (by decide), smul_zero, smul_zero, add_zero, add_zero, map_neg, map_one,
        neg_one_smul])
  rw [h, Finsupp.sum_single_index (by rw [zero_smul])]

/-- The term of degree one of the Kontsevich invariant of the Hopf link is not zero, while that
of a knot is: the invariant sees the linking of the two components. -/
theorem invariant_roundHopf_apply_one_ne_zero : (invariant FramedSanity.roundHopf).1 1 ≠ 0 := by
  rw [invariant_roundHopf_apply_one]
  intro h
  have h1 := (Submodule.Quotient.mk_eq_zero _).mp h
  rw [neg_one_smul] at h1
  exact chordClass_mixed_not_mem ((Submodule.neg_mem_iff _).mp h1)

end InvariantSanity

end Kontsevich
