/-
Tests for `Canon.Jacobi.ChordSpace`: the map `λ` from chord diagrams to closed Jacobi diagrams,
the maps induced on the graded completions by `λ` and by the symmetrization.
-/
import Canon.Jacobi.ChordSpace
import Canon.Jacobi.Wheeling.Sanity
import Canon.Jacobi.SymmetrizationAt.Sanity
import Canon.Kontsevich.Framed.Sanity
import Canon.ChordDiagram.Deframing.Sanity
import Canon.Lemmas.Jacobi.OfChordDiagram
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.ChordSpan
import Canon.Lemmas.Jacobi.Resolution.Bijective
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.ChordDiagram.Kirchhoff
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Tests for the maps from chord diagrams and open diagrams to closed diagrams

* The map `λ`: its values on the classes of chord diagrams, which determine it; it respects the
  products and the degree, and it is onto; the diagram without chords, the diagram `Θ` and the
  two diagrams with two chords go to the empty diagram, the circle with one chord and the two
  closed diagrams with two chords, and the last two stay different; it is a linear isomorphism
  over every commutative ring.
* The map induced by `λ` on the completions: it acts term by term and is the only linear map
  that does, it is the map of graded completions induced by `λ`, it is multiplicative and sends
  one to one, the first terms of the final framed Kontsevich integral of a knot are computed as
  closed diagrams, and the series of closed diagrams remembers the framing number.
* The symmetrization on the completions: it acts term by term, it sends one to one, the strut
  and two struts are symmetrized (the second is the book's example with four legs), the terms of
  degree at most two of the symmetrized wheels element are computed, and it is not
  multiplicative.
* The Wheels formula in low degrees: for the hump with framing zero, a Morse unknot, the terms of
  degree at most two of the final framed Kontsevich integral, read as closed diagrams, are those
  of the symmetrized wheels element.
-/

namespace Jacobi

namespace ChordSpaceSanity

open scoped Manifold

open ChordDiagram TangleDiagram SmallDiagram

/-! ### The map `λ` -/

/-- The map `λ` sends the class of a chord diagram to the closed diagram of that chord diagram:
this is its defining property. -/
theorem ofChordSpace_of (k : Type*) [CommRing k] (D : OnCircles 1) :
    ofChordSpace k (ChordDiagram.Space.of k D) = TangleSpace.of k _ (ofChordDiagram D) := by
  change Finsupp.lift (ClosedSpace k) k (OnCircles 1)
    (fun D => TangleSpace.of k _ (ofChordDiagram D)) (Finsupp.single D 1) = _
  rw [Finsupp.lift_apply,
    Finsupp.sum_single_index (zero_smul k (TangleSpace.of k _ (ofChordDiagram D))), one_smul]

/-- The value of `λ` on the chord diagram with a given Gauss code: the closed diagram without
trivalent vertices whose legs are the places of the word, joined when they carry the same
letter. Every Gauss code of the diagram may be used. -/
theorem ofChordSpace_of_mk (k : Type*) [CommRing k] {w : Fin 1 → List ℕ} (hw : IsCode w) :
    ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk w hw))
      = TangleSpace.of k _ (chordTangle (w 0) (count_eq_two_of_isCode hw)) := by
  rw [ofChordSpace_of, ofChordDiagram_eq_of_chordTangle]

/-- The map `λ` is the only linear map with these values on the classes of chord diagrams. -/
theorem ofChordSpace_unique (k : Type*) [CommRing k]
    (f : ChordDiagram.Space k 1 →ₗ[k] ClosedSpace k)
    (hf : ∀ D : OnCircles 1,
      f (ChordDiagram.Space.of k D) = TangleSpace.of k _ (ofChordDiagram D)) :
    f = ofChordSpace k := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := ChordDiagram.Space.mkQ_surjective k x
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single D r =>
    have h : ChordDiagram.Space.mkQ k 1 (Finsupp.single D r) = r • ChordDiagram.Space.of k D := by
      rw [ChordDiagram.Space.of_eq_mkQ, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul, map_smul, hf, ofChordSpace_of]

/-- The map `λ` respects the products: it carries the connected sum of chord diagrams, the
product of the algebra of chord diagrams on a circle, to the connected sum of closed Jacobi
diagrams, the product of the algebra of closed diagrams. -/
theorem ofChordSpace_connectedSum (k : Type*) [CommRing k] [Invertible (2 : k)]
    (a b : ChordDiagram.Space k 1) :
    ofChordSpace k (ChordDiagram.Space.connectedSum 0 a b)
      = TangleSpace.connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl)
        (ofChordSpace k a) (ofChordSpace k b) :=
  Jacobi.ofChordSpace_connectedSum k a b

/-- The map `λ` is multiplicative, from the algebra of chord diagrams on a circle to the algebra
of closed Jacobi diagrams; it also sends the unit to the unit (`ofChordSpace_one`). -/
theorem ofChordSpace_mul (k : Type*) [CommRing k] [Invertible (2 : k)]
    (a b : ChordDiagram.Space k 1) :
    ofChordSpace k (a * b) = ofChordSpace k a * ofChordSpace k b :=
  Jacobi.ofChordSpace_mul k a b

/-- The map `λ` respects the degree: a combination of chord diagrams with `d` chords goes to a
combination of closed diagrams of degree `d`. -/
theorem map_degree_ofChordSpace_le (k : Type*) [CommRing k] (d : ℕ) :
    (ChordDiagram.Space.degree k 1 d).map (ofChordSpace k)
      ≤ TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d :=
  Submodule.map_le_iff_le_comap.mpr fun x hx => ofChordSpace_mem_degreePart k d x hx

/-- The map `λ` is onto: by the STU relations every closed diagram is a combination of closed
diagrams without trivalent vertices, and these are the closed diagrams of the chord diagrams. -/
theorem ofChordSpace_surjective (k : Type*) [CommRing k] :
    Function.Surjective (ofChordSpace k) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_ofChordDiagram k, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  exact ⟨ChordDiagram.Space.of k D, ofChordSpace_of k D⟩

/-- The map `λ` sends the unit of the algebra of chord diagrams, the diagram without chords, to
the unit of the algebra of closed diagrams, the empty diagram. -/
theorem ofChordSpace_one (k : Type*) [CommRing k] [Invertible (2 : k)] :
    ofChordSpace k 1 = 1 := by
  rw [ChordDiagram.Space.one_eq_of, ofChordSpace_of_mk, ClosedSpace.one_def]
  exact of_chordTangle_nil k _

/-- The map `λ` sends the chord diagram `Θ` with one chord to the circle with one chord. -/
theorem ofChordSpace_theta (k : Type*) [CommRing k] :
    ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk ![[0, 0]] (by decide)))
      = TangleSpace.of k _ strut := by
  rw [ofChordSpace_of_mk]
  exact of_chordTangle_theta k _

/-- The map `λ` sends the chord diagram with two chords side by side to the closed diagram with
two chords side by side. -/
theorem ofChordSpace_parallel (k : Type*) [CommRing k] :
    ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk ![[0, 0, 1, 1]] (by decide)))
      = TangleSpace.of k _ parallelChords := by
  rw [ofChordSpace_of_mk]
  exact of_chordTangle_parallel k _

/-- The map `λ` sends the chord diagram with two crossing chords to the closed diagram with two
crossing chords. -/
theorem ofChordSpace_cross (k : Type*) [CommRing k] :
    ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
      = TangleSpace.of k _ crossedChords := by
  rw [ofChordSpace_of_mk]
  exact of_chordTangle_cross k _

/-- The map `λ` keeps the two chord diagrams with two chords apart: it remembers the order of the
end points of the chords along the circle. -/
theorem ofChordSpace_parallel_ne_cross (k : Type*) [CommRing k] [CharZero k] :
    ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk ![[0, 0, 1, 1]] (by decide)))
      ≠ ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) := by
  rw [ofChordSpace_parallel, ofChordSpace_cross]
  exact fun h => TangleSpace.of_parallelChords_sub_of_crossedChords_ne_zero k (sub_eq_zero.mpr h)

/-- The map `λ` is a linear isomorphism: chord diagrams modulo the four-term relations are the
closed Jacobi diagrams, in every degree and over every commutative ring (Bar-Natan's theorem). -/
theorem ofChordSpace_isIso (k : Type*) [CommRing k] : Function.Bijective (ofChordSpace k) :=
  ofChordSpace_bijective k

/-! ### The map induced by `λ` on the completions -/

/-- The map induced by `λ` acts term by term. -/
theorem component_ofCompletedChordSpace (k : Type*) [CommRing k] [Invertible (2 : k)]
    (x : ChordDiagram.Space.Completed k 1) (d : ℕ) :
    GradedCompletion.component _ d (ofCompletedChordSpace k x)
      = ofChordSpace k (x d : ChordDiagram.Space k 1) := by
  exact PowerSeries.coeff_mk d fun d => ofChordSpace k (x d : ChordDiagram.Space k 1)

/-- The map induced by `λ` is the only linear map of the completions that applies `λ` to every
term. -/
theorem ofCompletedChordSpace_unique (k : Type*) [CommRing k] [Invertible (2 : k)]
    (f : ChordDiagram.Space.Completed k 1 →ₗ[k]
      GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle)))
    (hf : ∀ (x : ChordDiagram.Space.Completed k 1) (d : ℕ),
      GradedCompletion.component _ d (f x) = ofChordSpace k (x d : ChordDiagram.Space k 1)) :
    f = ofCompletedChordSpace k :=
  LinearMap.ext fun x => GradedCompletion.ext fun d => by
    rw [hf, component_ofCompletedChordSpace]

/-- When a series of chord diagrams, kept as the sequence of its terms, is written as a power
series over the algebra of chord diagrams, the map induced by `λ` is the map of graded
completions that applies `λ` to every coefficient: the same construction as for the
symmetrization. -/
theorem ofCompletedChordSpace_eq_mapL (k : Type*) [CommRing k] [Invertible (2 : k)]
    (x : ChordDiagram.Space.Completed k 1) :
    ofCompletedChordSpace k x
      = GradedCompletion.mapL (ofChordSpace k)
          (fun d a ha => ofChordSpace_mem_degreePart k d a ha)
          (ChordDiagram.Space.Completed.equivGradedCompletion x) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_ofCompletedChordSpace, GradedCompletion.component_mapL,
    ChordDiagram.Space.Completed.component_equivGradedCompletion]

/-- The map induced by `λ` sends the unit of the completed algebra of chord diagrams to the unit
of the completed algebra of closed diagrams. -/
theorem ofCompletedChordSpace_one (k : Type*) [CommRing k] [Invertible (2 : k)] :
    ofCompletedChordSpace k 1 = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_ofCompletedChordSpace, ChordDiagram.Space.Completed.one_apply,
    GradedCompletion.component_one]
  split_ifs
  · exact ofChordSpace_one k
  · exact map_zero _

/-- The map induced by `λ` is multiplicative, from the completed algebra of chord diagrams on a
circle to the completed algebra of closed Jacobi diagrams: on both sides the term of degree `d`
of a product collects the products of the terms of degrees `i` and `j` with `i + j = d`, and
`λ` respects the products. -/
theorem ofCompletedChordSpace_mul (k : Type*) [CommRing k] [Invertible (2 : k)]
    (x y : ChordDiagram.Space.Completed k 1) :
    ofCompletedChordSpace k (x * y) = ofCompletedChordSpace k x * ofCompletedChordSpace k y := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_ofCompletedChordSpace, ChordDiagram.Space.Completed.mul_apply, map_sum,
    GradedCompletion.component_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ofChordSpace_mul, component_ofCompletedChordSpace, component_ofCompletedChordSpace]

/-- The final framed Kontsevich integral of a knot, read as a series of closed diagrams, begins
with the empty diagram. -/
theorem component_zero_ofCompletedChordSpace_finalFramedIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    GradedCompletion.component _ 0 (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K w))
      = 1 := by
  rw [component_ofCompletedChordSpace,
    Kontsevich.FramedSanity.finalFramedIntegral_knot_apply_zero, ofChordSpace_one]

/-- The term of degree one of the final framed Kontsevich integral of a knot with framing number
`w`, read as a series of closed diagrams, is `w / 2` times the circle with one chord. -/
theorem component_one_ofCompletedChordSpace_finalFramedIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    GradedCompletion.component _ 1 (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K w))
      = ((w 0 : ℂ) / 2) • TangleSpace.of ℂ _ strut := by
  rw [component_ofCompletedChordSpace,
    Kontsevich.FramedSanity.finalFramedIntegral_knot_apply_one, map_smul, ofChordSpace_theta]

/-- The final framed Kontsevich integral of a knot, read as a series of closed diagrams,
remembers the framing number: its term of degree one is `w / 2` times the circle with one chord,
which is not zero. -/
theorem ofCompletedChordSpace_finalFramedIntegral_injective
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {w w' : Fin 1 → ℤ}
    (h : ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K w)
      = ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K w')) :
    w = w' := by
  have h1 := congrArg (GradedCompletion.component _ 1) h
  rw [component_one_ofCompletedChordSpace_finalFramedIntegral,
    component_one_ofCompletedChordSpace_finalFramedIntegral, ← sub_eq_zero, ← sub_smul] at h1
  rcases smul_eq_zero.mp h1 with h2 | h2
  · funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have h3 : (w 0 : ℂ) = (w' 0 : ℂ) := (div_left_inj' two_ne_zero).mp (sub_eq_zero.mp h2)
    exact_mod_cast h3
  · exact absurd h2 (TangleSpace.of_ne_zero_of_card_eq_zero ℂ _ strut rfl)

/-- The term of degree two of the final framed Kontsevich integral of the hump with framing
zero, an unknot, read as a series of closed diagrams: `1/24` times the difference of the closed
diagram with two chords side by side and the one with two crossing chords. It is not zero. -/
theorem component_two_ofCompletedChordSpace_finalFramedIntegral_hump :
    GradedCompletion.component _ 2
        (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral Kontsevich.hump 0))
      = (1 / 24 : ℂ) • (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) parallelChords
          - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) crossedChords) ∧
    GradedCompletion.component _ 2
        (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral Kontsevich.hump 0)) ≠ 0 := by
  have h : GradedCompletion.component _ 2
        (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral Kontsevich.hump 0))
      = (1 / 24 : ℂ) • (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) parallelChords
          - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) crossedChords) := by
    rw [component_ofCompletedChordSpace,
      Kontsevich.FramedSanity.finalFramedIntegral_hump_apply_two, map_smul, map_sub,
      ofChordSpace_parallel, ofChordSpace_cross]
  refine ⟨h, ?_⟩
  rw [h]
  exact smul_ne_zero (by norm_num)
    (TangleSpace.of_parallelChords_sub_of_crossedChords_ne_zero ℂ)

/-- The series `exp (z Θ)` of chord diagrams, read as a series of closed diagrams, has the term
`z` times the circle with one chord in degree one. -/
theorem component_one_ofCompletedChordSpace_expTheta (z : ℂ) :
    GradedCompletion.component _ 1
        (ofCompletedChordSpace ℂ (Kontsevich.framedIntegral.expTheta z))
      = z • TangleSpace.of ℂ _ strut := by
  rw [component_ofCompletedChordSpace, Kontsevich.FramedSanity.expTheta_apply_one, map_smul,
    ofChordSpace_theta]

/-! ### The symmetrization on the completions -/

/-- The symmetrization on the completions acts term by term. -/
theorem component_completedSymmetrization (k : Type*) [Field k] [CharZero k]
    (x : GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (d : ℕ) :
    GradedCompletion.component _ d (completedSymmetrization k x)
      = symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (GradedCompletion.component _ d x) :=
  GradedCompletion.component_mapL _ _ d x

/-- The symmetrization on the completions sends the unit of the completed algebra of open
diagrams to the unit of the completed algebra of closed diagrams: the empty diagram has no legs
to place. -/
theorem completedSymmetrization_one (k : Type*) [Field k] [CharZero k] :
    completedSymmetrization k 1 = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_completedSymmetrization, GradedCompletion.component_one,
    GradedCompletion.component_one]
  split_ifs
  · rw [OpenSpace.one_def, ClosedSpace.one_def]
    exact SymmetrizationAtSanity.symmetrizationAt_of_numLegs_le_one _ _ (empty Unit)
      (Nat.zero_le 1)
  · exact map_zero _

/-- The series whose only term is the strut, in degree one, is sent by the symmetrization to the
series whose only term is the circle with one chord, in degree one. -/
theorem completedSymmetrization_ofHomogeneous_strut (k : Type*) [Field k] [CharZero k]
    (h : TangleSpace.of k _ strut
      ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk) 1)
    (h' : TangleSpace.of k _ strut
      ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) 1) :
    completedSymmetrization k (GradedCompletion.ofHomogeneous _ 1 ⟨_, h⟩)
      = GradedCompletion.ofHomogeneous _ 1 ⟨_, h'⟩ := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_completedSymmetrization, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs
  · exact SymmetrizationAtSanity.symmetrizationAt_of_numLegs_le_two _ _ rfl strut (by decide)
  · exact map_zero _

/-- The book's example of the symmetrization, on the completions: the series whose only term is
the open diagram with two struts, in degree two, is sent to a series whose term of degree two is
two thirds of two chords side by side plus one third of two crossing chords. Of the twenty-four
orderings of the four legs on the circle, sixteen give the first chord diagram and eight give the
second. -/
theorem component_two_completedSymmetrization_ofHomogeneous_parallelChords :
    GradedCompletion.component _ 2
        (completedSymmetrization ℚ
          (GradedCompletion.ofHomogeneous _ 2
            ⟨TangleSpace.of ℚ (fun _ : Unit => SiteKind.asterisk) parallelChords,
              Submodule.subset_span ⟨parallelChords, rfl, rfl⟩⟩))
      = (2 / 3 : ℚ) • TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle) parallelChords
        + (1 / 3 : ℚ) • TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle) crossedChords := by
  rw [component_completedSymmetrization, GradedCompletion.component_ofHomogeneous_self]
  exact SymmetrizationAtSanity.symmetrizationAt_twoStruts

/-- The symmetrized wheels element begins with the empty diagram. -/
theorem component_zero_completedSymmetrization_wheelsElement (k : Type*) [Field k] [CharZero k] :
    GradedCompletion.component _ 0 (completedSymmetrization k (wheelsElement k)) = 1 := by
  rw [component_completedSymmetrization, WheelingSanity.component_zero_wheelsElement,
    OpenSpace.one_def, ClosedSpace.one_def]
  exact SymmetrizationAtSanity.symmetrizationAt_of_numLegs_le_one _ _ (empty Unit)
    (Nat.zero_le 1)

/-- The symmetrized wheels element has no terms of odd degree. -/
theorem component_completedSymmetrization_wheelsElement_of_odd (k : Type*) [Field k]
    [CharZero k] {d : ℕ} (hd : Odd d) :
    GradedCompletion.component _ d (completedSymmetrization k (wheelsElement k)) = 0 := by
  rw [component_completedSymmetrization, WheelingSanity.component_wheelsElement_of_odd k hd,
    map_zero]

/-- The term of degree two of the symmetrized wheels element: the wheel with two spokes has the
coefficient `1/48` and, placed on a circle, is twice the difference of two chords side by side
and two crossing chords. -/
theorem component_two_completedSymmetrization_wheelsElement (k : Type*) [Field k] [CharZero k] :
    GradedCompletion.component _ 2 (completedSymmetrization k (wheelsElement k))
      = (1 / 24 : k) • (TangleSpace.of k (fun _ : Unit => SiteKind.circle) parallelChords
          - TangleSpace.of k (fun _ : Unit => SiteKind.circle) crossedChords) := by
  rw [component_completedSymmetrization, WheelingSanity.component_two_wheelsElement, map_smul,
    wheel,
    SymmetrizationAtSanity.symmetrizationAt_of_numLegs_le_two _ _ rfl (wheelDiagram 2) (by decide),
    TangleSpace.of_wheelDiagram_two, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  norm_num

/-- The term of degree two of the symmetrized wheels element is not zero. -/
theorem component_two_completedSymmetrization_wheelsElement_ne_zero (k : Type*) [Field k]
    [CharZero k] :
    GradedCompletion.component _ 2 (completedSymmetrization k (wheelsElement k)) ≠ 0 := by
  rw [component_two_completedSymmetrization_wheelsElement]
  exact smul_ne_zero (by norm_num)
    (TangleSpace.of_parallelChords_sub_of_crossedChords_ne_zero k)

/-- The symmetrization on the completions is not multiplicative: for the series `x` whose only
term is the strut, in degree one, the symmetrization of `x * x` is not the square of the
symmetrization of `x`. In degree two the first is two thirds of two chords side by side plus one
third of two crossing chords, and the second is two chords side by side. -/
theorem completedSymmetrization_mul_ne :
    ¬ ∀ x y : GradedCompletion (TangleSpace.degreePart ℚ (fun _ : Unit => SiteKind.asterisk)),
      completedSymmetrization ℚ (x * y)
        = completedSymmetrization ℚ x * completedSymmetrization ℚ y := by
  intro h
  have hs : TangleSpace.of ℚ (fun _ : Unit => SiteKind.asterisk) strut
      ∈ TangleSpace.degreePart ℚ (fun _ : Unit => SiteKind.asterisk) 1 :=
    Submodule.subset_span ⟨strut, rfl, rfl⟩
  have h2 := congrArg (GradedCompletion.component _ 2)
    (h (GradedCompletion.ofHomogeneous _ 1 ⟨_, hs⟩) (GradedCompletion.ofHomogeneous _ 1 ⟨_, hs⟩))
  rw [component_completedSymmetrization, GradedCompletion.component_mul,
    GradedCompletion.component_mul] at h2
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, component_completedSymmetrization,
    GradedCompletion.component_ofHomogeneous] at h2
  norm_num at h2
  exact ProductTest.symmetrizationAt_union_strut_strut_ne h2

/-! ### The Wheels formula in low degrees -/

/-- The Wheels formula holds up to degree two for the hump with framing zero, which is a Morse
knot isotopic to the unknot: the terms of degree at most two of its final framed Kontsevich
integral, read as closed diagrams, are those of the symmetrized wheels element, namely the empty
diagram, zero, and `1/24` times the difference of two chords side by side and two crossing
chords. -/
theorem component_ofCompletedChordSpace_finalFramedIntegral_hump {d : ℕ} (hd : d ≤ 2) :
    GradedCompletion.component _ d
        (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral Kontsevich.hump 0))
      = GradedCompletion.component _ d (completedSymmetrization ℂ (wheelsElement ℂ)) := by
  interval_cases d
  · rw [component_zero_ofCompletedChordSpace_finalFramedIntegral,
      component_zero_completedSymmetrization_wheelsElement]
  · rw [component_one_ofCompletedChordSpace_finalFramedIntegral,
      component_completedSymmetrization_wheelsElement_of_odd ℂ odd_one]
    simp
  · rw [component_ofCompletedChordSpace,
      Kontsevich.FramedSanity.finalFramedIntegral_hump_apply_two, map_smul, map_sub,
      ofChordSpace_parallel, ofChordSpace_cross,
      component_two_completedSymmetrization_wheelsElement]

end ChordSpaceSanity

end Jacobi
