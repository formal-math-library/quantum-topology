/-
Tests for the parts of series modulo the one-term relation.
-/
import Canon.Jacobi.OneTermPart
import Canon.Jacobi.FramingIndependence.Sanity
import Canon.Lemmas.Kontsevich.HumpDegreeTwo
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.Jacobi.ChordDegreeSpan
import Canon.Lemmas.Jacobi.ConwayWeight
import Canon.Lemmas.Jacobi.ChordSubstitution.DescentSection
import Canon.Lemmas.Jacobi.CodeDiagram.Crossed
import Canon.Lemmas.Jacobi.OneTermDegreeFour
import Canon.Lemmas.Jacobi.Universality.Triangular
import Canon.Lemmas.ChordDiagram.ChainWeight
import Canon.Lemmas.ChordDiagram.DegreeSmall
import Canon.Lemmas.Vassiliev.Fundamental.Assembly

/-!
# Tests for `Canon.Jacobi.OneTermPart`

* one chord is zero, two crossing chords are not, two chords side by side are zero;
* by STU the classes of the chord diagrams span `Ā_n`; two crossed pairs of chords are not zero
  in degree four;
* in degree three an isolated chord gives zero and three pairwise crossing chords are twice the
  chain, which spans and which a weight system takes to one;
* in degree four the three basic diagrams are independent and span, so `dim Ā_4 = 3`;
* in every degree a chord diagram with an isolated chord is zero, and a series has image zero
  exactly when its part of that degree is spanned by diagrams with an isolated chord;
* the image of a series sees its part of that degree alone; it takes the series of a chord
  diagram to the class of the diagram; it is onto, zero in degree one and not in degree two, and
  it kills the multiples of the chord;
* over a field of characteristic zero it has the kernel of the passage to unframed chord
  diagrams, the linear functionals on `Ā_n` are the unframed weight systems, among them the
  symbols of invariants of order `n`; `dim A_n = 2, 3` and `dim Ā_n = 1, 1` for `n = 2, 3`.
-/

noncomputable section

namespace Jacobi.OneTermPartSanity

open ChordDiagram TangleSpace TangleDiagram SmallDiagram FramingIndependenceTest
open scoped Manifold

section Ring

variable (k : Type*) [CommRing k]

/-- One chord. -/
def oneChord : {D : OnCircles 1 // D.order = 1} :=
  ⟨OnCircles.mk ![[0, 0]] (by decide), (OnCircles.order_mk _).trans (by simp)⟩

/-- Two chords side by side. -/
def parallel : {D : OnCircles 1 // D.order = 2} :=
  ⟨OnCircles.mk ![[0, 0, 1, 1]] (by decide), (OnCircles.order_mk _).trans (by simp)⟩

/-- Two crossing chords. -/
def cross : {D : OnCircles 1 // D.order = 2} :=
  ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), (OnCircles.order_mk _).trans (by simp)⟩

/-- Value: one chord is zero. -/
theorem oneTermChordClass_oneChord : oneTermChordClass k 1 oneChord = 0 := by
  refine Eq.trans ?_ (mk_cls_strut_eq_zero k)
  show ClosedSpace.FIQuotient.mk k 1 _ = _
  refine congrArg _ (Subtype.ext ?_)
  exact ofChordSpace_of_theta k

/-- Value: two chords side by side are zero. -/
theorem oneTermChordClass_parallel : oneTermChordClass k 2 parallel = 0 := by
  refine Eq.trans ?_ (mk_cls_eq_zero_of_hasIsolatedChord k _ (by decide)
    hasIsolatedChord_parallelChords)
  show ClosedSpace.FIQuotient.mk k 2 _ = _
  refine congrArg _ (Subtype.ext ?_)
  exact ofChordSpace_of_parallel k

/-- Example: two crossing chords are not zero. -/
theorem oneTermChordClass_cross [Nontrivial k] : oneTermChordClass k 2 cross ≠ 0 := by
  intro h
  refine mk_cls_crossedChords_ne_zero k (Eq.trans ?_ h)
  show _ = ClosedSpace.FIQuotient.mk k 2 _
  refine congrArg _ (Subtype.ext ?_)
  exact (ofChordSpace_of_cross k).symm

/-- Property: the map from chord diagrams onto `Ā_n` is surjective, by the STU relations: in every
degree the classes of the chord diagrams span. -/
theorem span_range_oneTermChordClass (n : ℕ) :
    Submodule.span k (Set.range (oneTermChordClass k n)) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨⟨y, hy⟩, rfl⟩ := FramingIndependenceTest.mk_surjective k n a
  obtain ⟨c, hc⟩ := exists_finsupp_ofChordDiagram_eq k hy
  refine Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, ?_⟩
  have h : ∀ D : {D : OnCircles 1 // D.order = n}, TangleSpace.of k _ (ofChordDiagram D.1) ∈
      TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) n := fun D =>
    Submodule.subset_span ⟨_, (degree_ofChordDiagram_eq_order D.1).trans D.2, rfl⟩
  have hD : ∀ D, oneTermChordClass k n D = ClosedSpace.FIQuotient.mk k n ⟨_, h D⟩ := fun D =>
    congrArg (ClosedSpace.FIQuotient.mk k n) (Subtype.ext (Jacobi.ofChordSpace_of k D.1))
  simp only [hD, ← map_smul]
  rw [← map_finsuppSum]
  refine congrArg _ (Subtype.ext ?_)
  refine Eq.trans ?_ hc
  rw [Finsupp.sum, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
  rfl

/-- Two crossed pairs of chords, one after the other. -/
def doubleCross : {D : OnCircles 1 // D.order = 4} :=
  ⟨OnCircles.mk ![[0, 1, 0, 1, 2, 3, 2, 3]] (by decide), (OnCircles.order_mk _).trans (by simp)⟩

/-- Value: the Alexander–Conway weight system is one on two crossed pairs of chords and zero on
isolated chords, so their class in `Ā_4` is not zero. -/
theorem oneTermChordClass_doubleCross [Nontrivial k] :
    oneTermChordClass k 4 doubleCross ≠ 0 := by
  intro h
  have hm := LinearMap.mem_ker.2 h
  rw [FramingIndependenceTest.ker_mk] at hm
  have hzero : ∀ a : TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) 4,
      a ∈ ClosedSpace.isolatedChordSpan k 4 → conwayWeight k (a : ClosedSpace k) = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨D, -, ⟨p, q, l, hpq, hl⟩, hD⟩ := ha
      rw [hD, conwayWeight_of, D.conwayState_eq_zero_of_pair_next (l := l) hl hpq, Int.cast_zero]
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [Submodule.coe_add, map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [Submodule.coe_smul, map_smul, ha, smul_zero]
  have h1 := hzero _ hm
  change conwayWeight k (ofChordSpace k (ChordDiagram.Space.of k doubleCross.1)) = 0 at h1
  rw [Jacobi.ofChordSpace_of, doubleCross, conwayWeight_ofChordDiagram] at h1
  rw [if_pos (by decide)] at h1
  exact one_ne_zero h1

/-- Property: the one-term relation in every degree: a chord diagram in which some chord joins
neighbouring points of the circle is zero. -/
theorem oneTermChordClass_isolated (a : ℕ) (w : List ℕ)
    (hw : ChordDiagram.IsCode (![a :: a :: w] : Fin 1 → List ℕ)) (n : ℕ)
    (hn : (OnCircles.mk _ hw).order = n) :
    oneTermChordClass k n ⟨OnCircles.mk _ hw, hn⟩ = 0 := by
  have hd : (chordTangle (a :: a :: w) (count_eq_two_of_isCode hw)).degree = n := by
    rw [← hn, OnCircles.order_mk]
    simp [TangleDiagram.degree, chordTangle]
    exact congrArg (· / 2)
      ((congrArg₂ (· + ·) (Fintype.card_fin 0) (Fintype.card_fin _)).trans (Nat.zero_add _))
  have hfin : List.finRange (w.length + 2) =
      (0 : Fin (w.length + 2)) :: (1 : Fin (w.length + 2)) ::
        (List.finRange (w.length + 2)).drop 2 := by
    simp [List.finRange_succ]
  refine Eq.trans ?_ (mk_cls_eq_zero_of_hasIsolatedChord k _ hd
    ⟨(0 : Fin (w.length + 2)), (1 : Fin (w.length + 2)), (List.finRange (w.length + 2)).drop 2,
      congrArg Sum.inr ((chordPartner_spec (count_eq_two_of_isCode hw)
        (0 : Fin (w.length + 2)) (1 : Fin (w.length + 2))).2 ⟨Fin.one_pos.ne', rfl⟩),
      show (List.finRange (w.length + 2)).IsRotated _ from hfin ▸ List.IsRotated.refl _⟩)
  show ClosedSpace.FIQuotient.mk k n _ = _
  exact congrArg _ (Subtype.ext (ofChordSpace_of_mk k hw))

/-- Property: the class of a chord diagram with the Gauss code `w` is that of the Jacobi diagram on
the circle with these chords and without trivalent vertices, with the coefficient one. -/
theorem oneTermChordClass_eq_mk (n : ℕ) (w : List ℕ)
    (hw : ChordDiagram.IsCode (![w] : Fin 1 → List ℕ)) (hn : (OnCircles.mk _ hw).order = n)
    (hd : (chordTangle w (count_eq_two_of_isCode hw)).degree = n) :
    oneTermChordClass k n ⟨OnCircles.mk _ hw, hn⟩ =
      ClosedSpace.FIQuotient.mk k n
        ⟨TangleSpace.of k _ (chordTangle w (count_eq_two_of_isCode hw)),
          Submodule.subset_span ⟨_, hd, rfl⟩⟩ := by
  show ClosedSpace.FIQuotient.mk k n _ = _
  exact congrArg _ (Subtype.ext (ofChordSpace_of_mk k hw))

/-- The chord diagrams of order three, numbered as in `ChordDiagram.threeDiagram`. -/
def three (i : Fin 5) : {D : OnCircles 1 // D.order = 3} :=
  ⟨threeDiagram i, (OnCircles.order_eq_three_iff _).mpr ⟨i, rfl⟩⟩

/-- Value: in degree three a chord beside two crossing chords is zero, and three pairwise crossing
chords are twice the chain, by the four-term relation. -/
theorem oneTermChordClass_three :
    oneTermChordClass k 3 (three 1) = 0 ∧
      oneTermChordClass k 3 (three 4) = (2 : ℤ) • oneTermChordClass k 3 (three 3) := by
  have h1 : oneTermChordClass k 3 (three 1) = 0 := by
    refine Eq.trans ?_ (mk_cls_eq_zero_of_hasIsolatedChord k
      (chordTangle [0, 0, 1, 2, 1, 2] (by decide)) (d := 3) rfl
      ⟨(0 : Fin 6), (1 : Fin 6), ([2, 3, 4, 5] : List (Fin 6)), by decide, List.IsRotated.refl _⟩)
    show ClosedSpace.FIQuotient.mk k 3 _ = _
    refine congrArg _ (Subtype.ext ?_)
    show ofChordSpace k (ChordDiagram.Space.of k (threeDiagram 1)) = _
    rw [Jacobi.ofChordSpace_of, threeDiagram, ofChordDiagram_eq_of_chordTangle]
    rfl
  refine ⟨h1, ?_⟩
  rw [← sub_zero ((2 : ℤ) • oneTermChordClass k 3 (three 3)), ← h1]
  show ClosedSpace.FIQuotient.mk k 3 _ = _ • ClosedSpace.FIQuotient.mk k 3 _ -
    ClosedSpace.FIQuotient.mk k 3 _
  rw [← map_zsmul, ← map_sub]
  refine congrArg _ (Subtype.ext ?_)
  show ofChordSpace k (ChordDiagram.Space.of k (threeDiagram 4)) =
    (2 : ℤ) • ofChordSpace k (ChordDiagram.Space.of k (threeDiagram 3)) -
      ofChordSpace k (ChordDiagram.Space.of k (threeDiagram 1))
  rw [ChordDiagram.Space.of_threeDiagram_four, map_sub, map_zsmul]

/-- Value: a weight system without framing takes one at the chain and two at three pairwise
crossing chords, so neither is zero in degree three over the rationals. -/
theorem exists_functional_three :
    ∃ φ : ClosedSpace.FIQuotient ℚ 3 →ₗ[ℚ] ℚ,
      φ (oneTermChordClass ℚ 3 (three 3)) = 1 ∧ φ (oneTermChordClass ℚ 3 (three 4)) = 2 := by
  obtain ⟨φ, hφ⟩ := exists_functional_of_unframedWeightSystem ℚ 3
    ⟨_, chainIndicator_mem_unframedWeightSystem ℚ⟩
  have h3 : φ (oneTermChordClass ℚ 3 (three 3)) = 1 := by
    rw [hφ]
    have e : (three 3).1 = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) :=
      Subtype.ext val_threeDiagram.2.2.2.1
    dsimp only
    rw [if_pos e]
  refine ⟨φ, h3, ?_⟩
  rw [(oneTermChordClass_three ℚ).2, map_zsmul, h3]
  norm_num

/-- Value: the other two diagrams with an isolated chord are zero, so `Ā_3` is spanned by the
chain, one dimension as in the table of dimensions of unframed weight systems. -/
theorem span_three :
    oneTermChordClass k 3 (three 0) = 0 ∧ oneTermChordClass k 3 (three 2) = 0 ∧
      Submodule.span k {oneTermChordClass k 3 (three 3)} = ⊤ := by
  have h0 : oneTermChordClass k 3 (three 0) = 0 := by
    refine Eq.trans ?_ (mk_cls_eq_zero_of_hasIsolatedChord k
      (chordTangle [0, 0, 1, 1, 2, 2] (by decide)) (d := 3) rfl
      ⟨(0 : Fin 6), (1 : Fin 6), ([2, 3, 4, 5] : List (Fin 6)), by decide, List.IsRotated.refl _⟩)
    show ClosedSpace.FIQuotient.mk k 3 _ = _
    refine congrArg _ (Subtype.ext ?_)
    show ofChordSpace k (ChordDiagram.Space.of k (threeDiagram 0)) = _
    rw [Jacobi.ofChordSpace_of, threeDiagram, ofChordDiagram_eq_of_chordTangle]
    rfl
  have h2 : oneTermChordClass k 3 (three 2) = 0 := by
    refine Eq.trans ?_ (mk_cls_eq_zero_of_hasIsolatedChord k
      (chordTangle [0, 0, 1, 2, 2, 1] (by decide)) (d := 3) rfl
      ⟨(0 : Fin 6), (1 : Fin 6), ([2, 3, 4, 5] : List (Fin 6)), by decide, List.IsRotated.refl _⟩)
    show ClosedSpace.FIQuotient.mk k 3 _ = _
    refine congrArg _ (Subtype.ext ?_)
    show ofChordSpace k (ChordDiagram.Space.of k (threeDiagram 2)) = _
    rw [Jacobi.ofChordSpace_of, threeDiagram, ofChordDiagram_eq_of_chordTangle]
    rfl
  refine ⟨h0, h2, eq_top_iff.2 ?_⟩
  rw [← span_range_oneTermChordClass k 3, Submodule.span_le]
  rintro _ ⟨⟨D, hD⟩, rfl⟩
  obtain ⟨i, rfl⟩ := (OnCircles.order_eq_three_iff D).1 hD
  show oneTermChordClass k 3 (three i) ∈ _
  have hc : oneTermChordClass k 3 (three 3) ∈
      Submodule.span k {oneTermChordClass k 3 (three 3)} := Submodule.subset_span rfl
  fin_cases i
  · exact h0 ▸ Submodule.zero_mem _
  · exact (oneTermChordClass_three k).1 ▸ Submodule.zero_mem _
  · exact h2 ▸ Submodule.zero_mem _
  · exact hc
  · exact (oneTermChordClass_three k).2 ▸ zsmul_mem hc 2

variable [Invertible (2 : k)]

/-- Value: `dim Ā_4 = 3`, as in the table of dimensions, with three chord diagrams as a basis. -/
theorem oneTermChordClass_four [Nontrivial k] :
    Module.finrank k (ClosedSpace.FIQuotient k 4) = 3 ∧
      LinearIndependent k (fun j : Fin 3 =>
        oneTermChordClass k 4 ⟨fourDiagram (reducedFourBasisIndex j), order_fourDiagram _⟩) :=
  ⟨finrank_FIQuotient_four k, linearIndependent_oneTermChordClass_four k⟩

/-- Property: only the part of degree `n` counts. -/
theorem oneTermPart_congr (n : ℕ)
    (x y : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle))
    (h : GradedCompletion.component _ n x = GradedCompletion.component _ n y) :
    oneTermPart k n x = oneTermPart k n y :=
  congrArg (ClosedSpace.FIQuotient.mk k n) (Subtype.ext h)

/-- Property: nothing but the one-term relation is divided out: a series has image zero in `Ā_n`
exactly when its part of degree `n` is a combination of diagrams with an isolated chord. -/
theorem oneTermPart_eq_zero_iff (n : ℕ)
    (x : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle)) :
    oneTermPart k n x = 0 ↔
      GradedCompletion.component _ n x ∈ Submodule.span k {a : ClosedSpace k |
        ∃ D : TangleDiagram Unit, D.degree = n ∧ D.HasIsolatedChord ∧
          a = TangleSpace.of k _ D} := by
  have key : ∀ y : TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) n,
      ClosedSpace.FIQuotient.mk k n y = 0 ↔ (y : ClosedSpace k) ∈ Submodule.span k
        {a : ClosedSpace k | ∃ D : TangleDiagram Unit, D.degree = n ∧ D.HasIsolatedChord ∧
          a = TangleSpace.of k _ D} := by
    intro y
    rw [← LinearMap.mem_ker, FramingIndependenceTest.ker_mk, ClosedSpace.isolatedChordSpan,
      ← Submodule.apply_mem_span_image_iff_mem_span (Submodule.injective_subtype _)]
    refine iff_of_eq (congrArg (fun S => (y : ClosedSpace k) ∈ Submodule.span k S) ?_)
    ext a
    constructor
    · rintro ⟨b, ⟨D, hd, hi, hb⟩, rfl⟩
      exact ⟨D, hd, hi, hb⟩
    · rintro ⟨D, hd, hi, rfl⟩
      exact ⟨⟨_, Submodule.subset_span ⟨D, hd, rfl⟩⟩, ⟨D, hd, hi, rfl⟩, rfl⟩
  exact key _

/-- Property: in each degree `n`, a series with a chord diagram of `n` chords as its part of
degree `n` goes to the class of that diagram. -/
theorem oneTermPart_chordDiagram (n : ℕ) (D : {D : OnCircles 1 // D.order = n})
    (x : ChordDiagram.Space.Completed k 1)
    (h : (x n : ChordDiagram.Space k 1) = ChordDiagram.Space.of k D.1) :
    oneTermPart k n (ofCompletedChordSpace k x) = oneTermChordClass k n D :=
  congrArg (ClosedSpace.FIQuotient.mk k n) (Subtype.ext
    ((component_ofCompletedChordSpace k x n).trans (congrArg (ofChordSpace k) h)))

/-- Value: the series of two crossing chords has a non-zero image in degree two. -/
theorem oneTermPart_cross [Nontrivial k] (x : ChordDiagram.Space.Completed k 1)
    (h : (x 2 : ChordDiagram.Space k 1) = ChordDiagram.Space.of k cross.1) :
    oneTermPart k 2 (ofCompletedChordSpace k x) = oneTermChordClass k 2 cross ∧
      oneTermPart k 2 (ofCompletedChordSpace k x) ≠ 0 :=
  have e := oneTermPart_chordDiagram k 2 cross x h
  ⟨e, e ▸ oneTermChordClass_cross k⟩

/-- Value: the empty series has image zero in degree two, its unit not in degree zero. -/
theorem oneTermPart_one [Nontrivial k] :
    oneTermPart k 2 1 = 0 ∧ oneTermPart k 0 1 ≠ 0 := by
  constructor
  · show ClosedSpace.FIQuotient.mk k 2 _ = 0
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) (map_zero (ClosedSpace.FIQuotient.mk k 2))
    show GradedCompletion.component _ 2 (1 : GradedCompletion _) = 0
    rw [GradedCompletion.component_one, if_neg (by decide)]
  · intro h
    refine mk_cls_empty_ne_zero k
      (Eq.trans (congrArg (ClosedSpace.FIQuotient.mk k 0) (Subtype.ext ?_)) h)
    show TangleSpace.of k _ (TangleDiagram.empty Unit) = GradedCompletion.component _ 0 1
    rw [GradedCompletion.component_one, if_pos rfl, ClosedSpace.one_def]

/-- The chord diagram without chords. -/
def noChord : {D : OnCircles 1 // D.order = 0} :=
  ⟨OnCircles.mk ![[]] (by decide), (OnCircles.order_mk _).trans (by simp)⟩

/-- Value: the diagram without chords is the image of the unit, and is not zero. -/
theorem oneTermChordClass_noChord [Nontrivial k] :
    oneTermChordClass k 0 noChord = oneTermPart k 0 1 ∧ oneTermChordClass k 0 noChord ≠ 0 := by
  have h : oneTermChordClass k 0 noChord = oneTermPart k 0 1 := by
    show ClosedSpace.FIQuotient.mk k 0 _ = ClosedSpace.FIQuotient.mk k 0 _
    refine congrArg _ (Subtype.ext ?_)
    show ofChordSpace k (ChordDiagram.Space.of k noChord.1) = GradedCompletion.component _ 0 1
    rw [GradedCompletion.component_one, if_pos rfl, noChord, ofChordSpace_of_mk, ClosedSpace.one_def]
    exact of_chordTangle_nil k _
  exact ⟨h, h ▸ (oneTermPart_one k).2⟩

/-- Property: every element of `Ā_n` is the part of degree `n` of a series. -/
theorem oneTermPart_surjective (n : ℕ) : Function.Surjective (oneTermPart k n) := by
  intro a
  obtain ⟨y, rfl⟩ := FramingIndependenceTest.mk_surjective k n a
  refine ⟨GradedCompletion.mk _ (Pi.single n y), ?_⟩
  refine congrArg (ClosedSpace.FIQuotient.mk k n) (Subtype.ext ?_)
  exact (GradedCompletion.component_mk _ n).trans (congrArg Subtype.val (Pi.single_eq_same (M := fun d => TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d) n y))

/-- Value: every series has image zero in degree one: `Ā_1 = 0`. -/
theorem oneTermPart_degree_one
    (x : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle)) :
    oneTermPart k 1 x = 0 := by
  have := subsingleton_FIQuotient_one k
  exact Subsingleton.elim _ _

/-- Value: some series has an image other than zero in degree two: `Ā_2 ≠ 0`. -/
theorem oneTermPart_degree_two [Nontrivial k] :
    ∃ x : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle),
      oneTermPart k 2 x ≠ 0 := by
  obtain ⟨x, hx⟩ := oneTermPart_surjective k 2 (oneTermChordClass k 2 cross)
  exact ⟨x, fun h => oneTermChordClass_cross k (hx ▸ h)⟩

end Ring

section Field

variable (k : Type*) [Field k] [CharZero k]

/-- Link: the kernel is that of the chord diagrams: a combination of chord diagrams with `n` chords
has class zero in `Ā_n` exactly when it is zero modulo the four-term and one-term relations. -/
theorem mk_ofChordSpace_eq_zero_iff (n : ℕ) (x : ChordDiagram.Space k 1)
    (hx : x ∈ ChordDiagram.Space.degree k 1 n) :
    ClosedSpace.FIQuotient.mk k n ⟨ofChordSpace k x, ofChordSpace_mem_degreePart k n x hx⟩ = 0 ↔
      ChordDiagram.Space.toReduced k 1 x = 0 := by
  constructor
  · intro h
    have hm := LinearMap.mem_ker.2 h
    rw [ker_mk] at hm
    set e := LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)
    have key : ClosedSpace.isolatedChordSpan k n ≤ LinearMap.ker
        (((ChordDiagram.Space.toReduced k 1).comp e.symm.toLinearMap).domRestrict
          (degreePart k (fun _ : Unit => SiteKind.circle) n)) := by
      refine Submodule.span_le.2 ?_
      rintro a ⟨D, -, hD, ha⟩
      exact toReduced_eq_zero_of_hasIsolatedChord k hD ((e.apply_symm_apply _).trans ha)
    have h1 : ChordDiagram.Space.toReduced k 1 (e.symm (e x)) = 0 := key hm
    rwa [e.symm_apply_apply] at h1
  · intro h
    have hd : deframe k 1 x = 0 := by rw [← unframedSection_toReduced, h, map_zero]
    have hm := sub_deframe_mem k hx
    rw [hd, sub_zero] at hm
    rcases n with _ | m
    · rw [if_pos rfl, Submodule.mem_bot] at hm
      subst hm
      exact (congrArg _ (Subtype.ext (map_zero (ofChordSpace k)))).trans (map_zero _)
    · rw [if_neg m.succ_ne_zero, Nat.succ_sub_one] at hm
      obtain ⟨y, hy, rfl⟩ := hm
      obtain ⟨b, hb, hbe⟩ :=
        theta_mul_mem_isolatedChordSpan k (ofChordSpace_mem_degreePart k m y hy)
      refine (congrArg _ (Subtype.ext ?_)).trans (LinearMap.mem_ker.1 ((ker_mk k _).symm ▸ hb))
      show ofChordSpace k _ = (b : ClosedSpace k)
      rw [LinearMap.mulLeft_apply, ofChordSpace_mul, ← of_strandChord_circle]
      exact hbe.symm

/-- Link: the parts of a series of chord diagrams vanish modulo the one-term relation exactly
where its images in the spaces of unframed chord diagrams do. -/
theorem oneTermPart_ofCompletedChordSpace_eq_zero_iff (n : ℕ)
    (x : ChordDiagram.Space.Completed k 1) :
    oneTermPart k n (ofCompletedChordSpace k x) = 0 ↔
      ChordDiagram.Space.toReduced k 1 (x n : ChordDiagram.Space k 1) = 0 := by
  rw [← mk_ofChordSpace_eq_zero_iff k n _ (x n).2]
  refine Eq.congr_left (congrArg (ClosedSpace.FIQuotient.mk k n) (Subtype.ext ?_))
  exact component_ofCompletedChordSpace k x n

/-- Property: a chord diagram with a chord that crosses no other is zero, wherever that chord
stands. -/
theorem oneTermChordClass_of_hasIsolatedChord (n : ℕ) (D : {D : OnCircles 1 // D.order = n})
    (h : D.1.HasIsolatedChord) : oneTermChordClass k n D = 0 := by
  have hx : ChordDiagram.Space.of k D.1 ∈ ChordDiagram.Space.degree k 1 n := by
    have h := ChordDiagram.Space.of_mem_degree k D.1
    rwa [D.2] at h
  refine (mk_ofChordSpace_eq_zero_iff k n _ hx).2 ?_
  rw [ChordDiagram.Space.toReduced_of, ReducedSpace.of_eq_zero_of_hasIsolatedChord k h]

/-- Property: the linear functionals on `Ā_n` are the unframed weight systems of order `n`: each
gives one on the chord diagrams. -/
theorem comp_oneTermChordClass_mem_unframedWeightSystem (n : ℕ)
    (φ : ClosedSpace.FIQuotient k n →ₗ[k] k) :
    (fun D => φ (oneTermChordClass k n D)) ∈ unframedWeightSystem k n := by
  refine ⟨fun x hx => ?_, fun D hD => by
    show φ (oneTermChordClass k n D) = 0
    rw [oneTermChordClass_of_hasIsolatedChord k n D hD, map_zero]⟩
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
    (φ.comp (ClosedSpace.FIQuotient.mk k n))
  have key : Finsupp.linearCombination k
      (extendByZero k n fun D => φ (oneTermChordClass k n D)) =
      ((ψ.comp (degreeComponent k (fun _ : Unit => SiteKind.circle) n)).comp
        (ofChordSpace k)).comp (fourTerm k 1).mkQ := by
    ext D
    show Finsupp.linearCombination k (extendByZero k n _) (Finsupp.single D 1) =
      ψ (degreeComponent k _ n (ofChordSpace k (ChordDiagram.Space.of k D)))
    rw [Finsupp.linearCombination_single, one_smul, ofChordSpace_of, degreeComponent_of,
      degree_ofChordDiagram_eq_order, extendByZero]
    split_ifs with hD
    · have hm : TangleSpace.of k (fun _ : Unit => SiteKind.circle) (ofChordDiagram D) ∈
          degreePart k (fun _ : Unit => SiteKind.circle) n :=
        Submodule.subset_span ⟨_, (degree_ofChordDiagram_eq_order D).trans hD, rfl⟩
      refine Eq.trans ?_ (LinearMap.congr_fun hψ ⟨_, hm⟩).symm
      exact congrArg φ (congrArg (ClosedSpace.FIQuotient.mk k n) (Subtype.ext (ofChordSpace_of k D)))
    · exact (map_zero ψ).symm
  rw [key]
  show ψ (degreeComponent k _ n (ofChordSpace k (Submodule.Quotient.mk x))) = 0
  have hx0 : ofChordSpace k (Submodule.Quotient.mk x) = 0 :=
    (congrArg (ofChordSpace k) ((Submodule.Quotient.mk_eq_zero _).2 hx)).trans (map_zero _)
  exact (congrArg (fun a => ψ (degreeComponent k _ n a)) hx0).trans
    ((congrArg ψ (map_zero _)).trans (map_zero ψ))

/-- Property: every unframed weight system of order `n` is one functional on `Ā_n` and no other,
so `Ā_n` has for its dual the space of these weight systems. -/
theorem existsUnique_functional (n : ℕ) (w : unframedWeightSystem k n) :
    ∃! φ : ClosedSpace.FIQuotient k n →ₗ[k] k, ∀ D, φ (oneTermChordClass k n D) = w.1 D := by
  obtain ⟨φ, hφ⟩ := exists_functional_of_unframedWeightSystem k n w
  exact ⟨φ, hφ, fun ψ hψ => LinearMap.ext_on (span_range_oneTermChordClass k n) (by
    rintro _ ⟨D, rfl⟩
    rw [hψ D, hφ D])⟩

/-- Property: the chord times a series is zero modulo the one-term relation in every degree. -/
theorem oneTermPart_theta_mul (n : ℕ)
    (y x : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle))
    (h : ∀ m, GradedCompletion.component _ m y = if m = 1 then
      TangleSpace.of k (fun _ : Unit => SiteKind.circle) (strandChord () ()) else 0) :
    oneTermPart k n (y * x) = 0 := by
  rw [oneTermPart_eq_zero_iff, GradedCompletion.component_mul]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [h]
  split_ifs with h1
  · obtain ⟨b, hb, hbe⟩ :=
      theta_mul_mem_isolatedChordSpan k (GradedCompletion.component_mem p.2 x)
    rw [← hbe]
    obtain rfl : p.2 + 1 = n := by
      have : p.1 + p.2 = n := by simpa using hp
      omega
    clear hbe
    induction hb using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨D, hd, hD, hDa⟩ := ha
      exact Submodule.subset_span ⟨D, hd, hD, hDa⟩
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ r ha
  · rw [zero_mul]
    exact Submodule.zero_mem _

/-- Value: `dim Ā_2 = 1` and `dim Ā_3 = 1`. -/
theorem finrank_two_three :
    Module.finrank k (ClosedSpace.FIQuotient k 2) = 1 ∧
      Module.finrank k (ClosedSpace.FIQuotient k 3) = 1 := by
  constructor
  · refine finrank_eq_one_iff'.2 ⟨_, mk_cls_crossedChords_ne_zero k, fun a => ?_⟩
    obtain ⟨r, hr, -⟩ := existsUnique_smul_crossedChords k a
    exact ⟨r, hr.symm⟩
  · obtain ⟨φ, hφ⟩ := exists_functional_of_unframedWeightSystem k 3
      ⟨_, chainIndicator_mem_unframedWeightSystem k⟩
    have h3 : oneTermChordClass k 3 (three 3) ≠ 0 := by
      intro h
      have h1 := hφ (three 3)
      rw [h, map_zero] at h1
      dsimp only at h1
      rw [if_pos (show (three 3).1 = OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide) from
        Subtype.ext val_threeDiagram.2.2.2.1)] at h1
      exact one_ne_zero h1.symm
    rw [← finrank_top, ← (span_three k).2.2, finrank_span_singleton h3]

/-- Value: before the one-term relation `A_n` has the dimensions 2 and 3 in the degrees 2 and 3
of the table. -/
theorem finrank_degreePart_two_three :
    Module.finrank k (degreePart k (fun _ : Unit => SiteKind.circle) 2) = 2 ∧
      Module.finrank k (degreePart k (fun _ : Unit => SiteKind.circle) 3) = 3 := by
  have key : ∀ n, (ChordDiagram.Space.degree k 1 n).map (ofChordSpace k) =
      degreePart k (fun _ : Unit => SiteKind.circle) n := fun n => le_antisymm
    (Submodule.map_le_iff_le_comap.2 fun x hx => ofChordSpace_mem_degreePart k n x hx)
    fun a ha => by
      obtain ⟨x, hx, hxa⟩ := exists_mem_degree_ofChordSpace_eq k ha
      exact ⟨x, hx, hxa⟩
  have heq : ∀ n, Module.finrank k (degreePart k (fun _ : Unit => SiteKind.circle) n) =
      Module.finrank k (ChordDiagram.Space.degree k 1 n) := fun n => by
    rw [← key n]
    exact (Submodule.equivMapOfInjective _ (ofChordSpace_injective k) _).symm.finrank_eq
  exact ⟨(heq 2).trans (ChordDiagram.Space.finrank_degree_two k),
    (heq 3).trans (ChordDiagram.Space.finrank_degree_three k)⟩

/-- Property: the map (8) in dual form: the symbol of an invariant of order at most `n + 1` is one
functional on `Ā_{n+1}`, which is zero exactly when the invariant has order at most `n`. -/
theorem existsUnique_functional_symbol (n : ℕ)
    (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → k)
    (hv : Knot.Link.IsVassilievOfOrderLE (n + 1) v) :
    ∃! φ : ClosedSpace.FIQuotient k (n + 1) →ₗ[k] k,
      Vassiliev.IsSymbol (n + 1) v (fun D => φ (oneTermChordClass k (n + 1) D)) ∧
        (φ = 0 ↔ Knot.Link.IsVassilievOfOrderLE n v) := by
  have hs := Vassiliev.isSymbol_braidSymbol hv
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_functional k (n + 1)
    ⟨_, Vassiliev.braidSymbol_mem_unframedWeightSystem hv⟩
  refine ⟨φ, ⟨by simpa only [hφ] using hs, fun h0 => ?_, fun h => ?_⟩, fun ψ hψ => huniq ψ fun D =>
    congrFun (Vassiliev.isSymbol_unique hψ.1 hs) D⟩
  · refine Vassiliev.isVassilievOfOrderLE_of_braidSymbol_eq_zero hv (funext fun D => ?_)
    exact (hφ D).symm.trans (by rw [h0]; rfl)
  · refine LinearMap.ext_on (span_range_oneTermChordClass k (n + 1)) ?_
    rintro _ ⟨D, rfl⟩
    by_contra hne
    exact (Vassiliev.not_isVassilievOfOrderLE_of_isSymbol hs
      (Function.ne_iff.2 ⟨D, fun h0 => hne ((hφ D).trans h0)⟩)).2 n n.lt_succ_self h

end Field

end Jacobi.OneTermPartSanity

end
