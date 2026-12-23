/-
Tests for Reidemeister equivalence of plane diagrams without directions.
-/
import Canon.Diagram.UnorientedMoves
import Canon.Diagram.PlaneMoves.Sanity
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Diagram.UnorientedMoveRelations
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.LinkPoly.ReidemeisterBracket

/-!
# Tests for Reidemeister equivalence of diagrams without directions

The relation `Diagram.PlaneDiagram.UnorientedReidemeisterEquivalent` is compared with the relation
for directed diagrams, `Diagram.PlaneDiagram.ReidemeisterEquivalent`, and with the equivalence of
unoriented links; the examples are the explicit diagrams of
`Canon.Diagram.PlaneMoves.Sanity` and a diagram of the Hopf link.

* The relation: it is an equivalence relation, and it is a finite chain of steps, each an isotopy
  of the plane that disregards the directions or a Reidemeister move
  (`unorientedReidemeisterEquivalent_iff_chain`).
* The directions: the relation contains the relation for directed diagrams; it does not depend on
  the directions chosen for the curves (`unorientedReidemeisterEquivalent_reorient_iff`); two
  diagrams are related exactly if the first, with some of its curves reversed, is related to the
  second as a directed diagram (`unorientedReidemeisterEquivalent_iff_exists_reorient`); for knot
  diagrams this is the first diagram or its reverse
  (`unorientedReidemeisterEquivalent_iff_of_knot`), and for a knot that is isotopic to its
  reverse the two relations agree (`unorientedReidemeisterEquivalent_iff_of_isotopic_reverse`).
* The links of the diagrams: two diagrams of links are related exactly if the links are equivalent
  as unoriented links (`unorientedReidemeisterEquivalent_iff_unorientedEquivalent`), which is
  Reidemeister's theorem for unoriented links.
* An invariant: for two different curves, the parity of the number of points at which the first
  passes over the second, up to the numbering of the curves
  (`UnorientedReidemeisterEquivalent.ncard_overPoints_mod_two`); the Kauffman bracket of a code,
  which does not use the directions, up to a factor `± A ^ k`
  (`exists_kauffmanBracket_eq_of_unorientedReidemeisterEquivalent`).
* Examples of knots: the round circle and the circle with one kink are related, although their
  writhes differ and they are not framed Reidemeister equivalent
  (`unorientedReidemeisterEquivalent_kinkDiagram_writhe`); every diagram of the unknot is related
  to the round circle; the diagram of the trefoil with three crossings is not related to the
  round circle, nor to its mirror image
  (`not_unorientedReidemeisterEquivalent_trefoilPlane_mirror`), and every diagram of the trefoil,
  or of the reversed trefoil, is related to it.
* Examples of links: the diagram of the Hopf link with two crossings is related to the same
  diagram with one circle reversed, but not as a directed diagram
  (`unorientedReidemeisterEquivalent_hopfFlatPlane_reorient`), so for links the relation is
  strictly larger than the relation for directed diagrams; it is not related to a diagram of the
  trivial link; the clasp is not related to the two disjoint circles
  (`not_unorientedReidemeisterEquivalent_clasp`), which are related to the circle with a finger
  pushed over it; two crossing circles with a strand on either side of their crossing are
  related by a third move.
-/

namespace Diagram

namespace PlaneDiagram

open Set

variable {n : ℕ}

/-! ### The relation -/

section Relation

variable {D D' : PlaneDiagram n}

/-- **Reidemeister equivalence of diagrams without directions is an equivalence relation.** -/
theorem unorientedReidemeisterEquivalent_equivalence :
    Equivalence (UnorientedReidemeisterEquivalent (n := n)) :=
  ⟨UnorientedReidemeisterEquivalent.refl, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The steps of the relation are symmetric: an isotopy of the plane that disregards the
directions, or a Reidemeister move, can be undone by one. -/
theorem unorientedPlaneIsotopic_or_isReidemeisterMove_symm
    (h : D.UnorientedPlaneIsotopic D' ∨ D.IsReidemeisterMove D') :
    D'.UnorientedPlaneIsotopic D ∨ D'.IsReidemeisterMove D :=
  h.imp UnorientedPlaneIsotopic.symm IsReidemeisterMove.symm

/-- **The relation is a finite sequence of steps**: two diagrams are Reidemeister equivalent as
diagrams without directions exactly if a finite chain leads from the first to the second, each
step being an isotopy of the plane that disregards the directions or a Reidemeister move. -/
theorem unorientedReidemeisterEquivalent_iff_chain :
    D.UnorientedReidemeisterEquivalent D' ↔
      Relation.ReflTransGen
        (fun E E' : PlaneDiagram n => E.UnorientedPlaneIsotopic E' ∨ E.IsReidemeisterMove E')
        D D' := by
  have : Std.Symm
      (fun E E' : PlaneDiagram n => E.UnorientedPlaneIsotopic E' ∨ E.IsReidemeisterMove E') :=
    ⟨fun _ _ h => unorientedPlaneIsotopic_or_isReidemeisterMove_symm h⟩
  rw [UnorientedReidemeisterEquivalent, Relation.EqvGen.eqvGen_eq_reflTransGen]

/-- A Reidemeister step relates diagrams without directions. -/
theorem unorientedReidemeisterEquivalent_of_reidemeisterStep (h : D.ReidemeisterStep D') :
    D.UnorientedReidemeisterEquivalent D' :=
  h.reidemeisterEquivalent.unorientedReidemeisterEquivalent

/-- **The framed relation is contained in the relation**: diagrams that can be transformed into
each other by isotopies of the plane and the moves `FΩ₁`, `Ω₂`, `Ω₃` are Reidemeister equivalent
as diagrams without directions.  The converse fails
(`unorientedReidemeisterEquivalent_kinkDiagram_writhe`). -/
theorem unorientedReidemeisterEquivalent_of_framedReidemeisterEquivalent
    (h : D.FramedReidemeisterEquivalent D') : D.UnorientedReidemeisterEquivalent D' :=
  h.reidemeisterEquivalent.unorientedReidemeisterEquivalent

/-- **The relation contains the relations for directed diagrams**: Reidemeister equivalent
diagrams, and oriented Reidemeister equivalent diagrams, are Reidemeister equivalent as diagrams
without directions. -/
theorem unorientedReidemeisterEquivalent_of_reidemeisterEquivalent :
    (D.ReidemeisterEquivalent D' → D.UnorientedReidemeisterEquivalent D') ∧
      (D.OrientedReidemeisterEquivalent D' → D.UnorientedReidemeisterEquivalent D') :=
  ⟨fun h => h.unorientedReidemeisterEquivalent,
    fun h => h.toReidemeisterEquivalent.unorientedReidemeisterEquivalent⟩

/-- **The relation does not depend on the directions of the curves**: reversing some curves of
either diagram does not change whether the two diagrams are related. -/
theorem unorientedReidemeisterEquivalent_reorient_iff (ε ε' : Fin n → Bool) :
    (D.reorient ε).UnorientedReidemeisterEquivalent (D'.reorient ε') ↔
      D.UnorientedReidemeisterEquivalent D' :=
  ⟨fun h => ((unorientedReidemeisterEquivalent_reorient D ε).trans h).trans
      (unorientedReidemeisterEquivalent_reorient D' ε').symm,
    fun h => ((unorientedReidemeisterEquivalent_reorient D ε).symm.trans h).trans
      (unorientedReidemeisterEquivalent_reorient D' ε')⟩

end Relation

/-! ### The links of the diagrams -/

section Links

open scoped Manifold

variable {D D' : PlaneDiagram n}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **Reidemeister's theorem for unoriented links**: two diagrams of links are Reidemeister
equivalent as diagrams without directions exactly if the links are equivalent as unoriented
links, that is isotopic after a relabelling of the components and the reversal of some of
them. -/
theorem unorientedReidemeisterEquivalent_iff_unorientedEquivalent (hD : D.IsDiagramOf L)
    (hD' : D'.IsDiagramOf L') :
    D.UnorientedReidemeisterEquivalent D' ↔ L.UnorientedEquivalent L' := by
  refine ⟨fun h => h.unorientedEquivalent hD hD', ?_⟩
  rintro ⟨σ, ε, h⟩
  have h2 : ((D.reindex σ).reorient ε).ReidemeisterEquivalent D' :=
    (reidemeisterEquivalent_iff_equivalent ((hD.reindex σ).reorient ε) hD').2 h.equivalent
  exact ((planeIsotopic_reindex D σ).reidemeisterEquivalent.unorientedReidemeisterEquivalent.trans
    (unorientedReidemeisterEquivalent_reorient _ ε)).trans h2.unorientedReidemeisterEquivalent

/-- **The relation in terms of the relation for directed diagrams**: two diagrams are
Reidemeister equivalent as diagrams without directions exactly if the first, with some of its
curves reversed, is Reidemeister equivalent to the second as a directed diagram. -/
theorem unorientedReidemeisterEquivalent_iff_exists_reorient :
    D.UnorientedReidemeisterEquivalent D' ↔
      ∃ ε : Fin n → Bool, (D.reorient ε).ReidemeisterEquivalent D' := by
  constructor
  · intro h
    obtain ⟨L, hL⟩ := D.exists_isDiagramOf
    obtain ⟨L', hL'⟩ := D'.exists_isDiagramOf
    obtain ⟨σ, ε, hiso⟩ := h.unorientedEquivalent hL hL'
    have h2 : ((D.reindex σ).reorient ε).ReidemeisterEquivalent D' :=
      (reidemeisterEquivalent_iff_equivalent ((hL.reindex σ).reorient ε) hL').2 hiso.equivalent
    obtain ⟨ε', h3⟩ := (planeIsotopic_reindex D σ).exists_reorient ε
    exact ⟨ε', h3.reidemeisterEquivalent.trans h2⟩
  · rintro ⟨ε, h⟩
    exact (unorientedReidemeisterEquivalent_reorient D ε).trans
      h.unorientedReidemeisterEquivalent

/-- **For knot diagrams**, the source's case: two diagrams with one component are Reidemeister
equivalent as diagrams without directions exactly if the first or its reverse is Reidemeister
equivalent to the second as a directed diagram. -/
theorem unorientedReidemeisterEquivalent_iff_of_knot {K K' : PlaneDiagram 1} :
    K.UnorientedReidemeisterEquivalent K' ↔
      K.ReidemeisterEquivalent K' ∨ K.reverse.ReidemeisterEquivalent K' := by
  rw [unorientedReidemeisterEquivalent_iff_exists_reorient]
  constructor
  · rintro ⟨ε, h⟩
    cases hε : ε 0
    · left
      have e : ε = fun _ => false := funext fun i => by rw [Subsingleton.elim i 0, hε]
      rwa [e, reorient_false] at h
    · right
      have e : ε = fun _ => true := funext fun i => by rw [Subsingleton.elim i 0, hε]
      rwa [e] at h
  · rintro (h | h)
    · exact ⟨fun _ => false, by rwa [reorient_false]⟩
    · exact ⟨fun _ => true, h⟩

/-- **For knots the relation is isotopy up to reversal**: two diagrams of knots are Reidemeister
equivalent as diagrams without directions exactly if the first knot or its reverse is isotopic to
the second. -/
theorem unorientedReidemeisterEquivalent_iff_isotopic_of_knot {K K' : PlaneDiagram 1}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsDiagramOf L) (hK' : K'.IsDiagramOf L') :
    K.UnorientedReidemeisterEquivalent K' ↔ L.IsotopicB L' ∨ L.reverse.IsotopicB L' := by
  rw [unorientedReidemeisterEquivalent_iff_unorientedEquivalent hK hK',
    Knot.Link.unorientedEquivalent_iff]

/-- **For a knot that is isotopic to its reverse the two relations agree**: if a knot diagram is
a diagram of a knot isotopic to its reverse, such as the unknot or the trefoil, then it is
Reidemeister equivalent to another diagram as a diagram without directions exactly if it is so as
a directed diagram. -/
theorem unorientedReidemeisterEquivalent_iff_of_isotopic_reverse {K K' : PlaneDiagram 1}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsDiagramOf L) (hL : L.IsotopicB L.reverse) :
    K.UnorientedReidemeisterEquivalent K' ↔ K.ReidemeisterEquivalent K' := by
  refine ⟨fun h => ?_, fun h => h.unorientedReidemeisterEquivalent⟩
  rcases unorientedReidemeisterEquivalent_iff_of_knot.1 h with h1 | h1
  · exact h1
  · exact ((reidemeisterEquivalent_iff_equivalent hK hK.reverse).2 hL.equivalent).trans h1

end Links

/-! ### An invariant -/

section Invariant

variable {D D' : PlaneDiagram n}

/-- Reversing some curves of a diagram does not change the points at which one curve passes over
another. -/
theorem overPoints_reorient (D : PlaneDiagram n) (ε : Fin n → Bool) (l m : Fin n) :
    (D.reorient ε).overPoints l m = D.overPoints l m := by
  ext p
  constructor
  · rintro ⟨s, t, hs, ht, ho⟩
    exact ⟨flipParam (ε l) s, flipParam (ε m) t, hs, ht, ho⟩
  · rintro ⟨s, t, hs, ht, ho⟩
    refine ⟨flipParam (ε l) s, flipParam (ε m) t, ?_, ?_, ?_⟩
    · rw [reorient_apply, flipParam_flipParam]
      exact hs
    · rw [reorient_apply, flipParam_flipParam]
      exact ht
    · rw [reorient_over_iff, flipParam_flipParam]
      exact ho

/-- **An invariant of the relation**: for two different curves of a diagram, the parity of the
number of points at which the first passes over the second is the same for diagrams that are
Reidemeister equivalent as diagrams without directions, up to the numbering of the curves. -/
theorem UnorientedReidemeisterEquivalent.ncard_overPoints_mod_two
    (h : D.UnorientedReidemeisterEquivalent D') :
    ∃ σ : Equiv.Perm (Fin n), ∀ l m : Fin n, l ≠ m →
      (D'.overPoints l m).ncard % 2 = (D.overPoints (σ l) (σ m)).ncard % 2 := by
  obtain ⟨ε, h1⟩ := unorientedReidemeisterEquivalent_iff_exists_reorient.1 h
  obtain ⟨σ, hσ⟩ := h1.ncard_overPoints_mod_two
  exact ⟨σ, fun l m hlm => by rw [hσ l m hlm, overPoints_reorient]⟩

open LaurentPolynomial in
/-- **The Kauffman bracket of a diagram without directions is determined up to a factor
`± A ^ k`**: the bracket of a code does not use the directions, and if two diagrams are
Reidemeister equivalent as diagrams without directions, then the Kauffman bracket of a code of
one is `A ^ k` or `-A ^ k` times the bracket of a code of the other, for some integer `k`. -/
theorem exists_kauffmanBracket_eq_of_unorientedReidemeisterEquivalent {P P' : PD}
    {o : P.Orientation} {o' : P'.Orientation} (hm : D.UnorientedReidemeisterEquivalent D')
    (h : P.Presents o D) (h' : P'.Presents o' D') :
    ∃ k : ℤ, LinkPoly.kauffmanBracket P' = T k * LinkPoly.kauffmanBracket P ∨
      LinkPoly.kauffmanBracket P' = -(T k * LinkPoly.kauffmanBracket P) := by
  obtain ⟨ε, hε⟩ := unorientedReidemeisterEquivalent_iff_exists_reorient.1 hm
  obtain ⟨comp, par, hmk⟩ := h
  obtain ⟨o₂, ho₂⟩ := hmk.exists_orientation_reorient ε
  exact LinkPoly.exists_kauffmanBracket_eq_of_reidemeisterEquivalent
    (reidemeisterEquivalent_of_presents hε ⟨_, _, hmk.reorient ε ho₂⟩ h').1

end Invariant

/-! ### Examples -/

section Examples

open Witness Example

/-- **A kink can be added and removed**: the round circle and the circle with one kink are
Reidemeister equivalent as diagrams without directions, and so are the round circle and the
reversed circle with one kink. -/
theorem unorientedReidemeisterEquivalent_kinkDiagram (r₁ r₂ : Bool) :
    (kinkDiagram false false r₁ r₂).UnorientedReidemeisterEquivalent
        (kinkDiagram true false r₁ r₂) ∧
      (kinkDiagram false false r₁ r₂).UnorientedReidemeisterEquivalent
        (kinkDiagram true false r₁ r₂).reverse :=
  ⟨(reidemeisterEquivalent_kinkDiagram r₁ r₂).1.unorientedReidemeisterEquivalent,
    (reidemeisterEquivalent_kinkDiagram r₁ r₂).1.unorientedReidemeisterEquivalent.trans
      (unorientedReidemeisterEquivalent_reverse _)⟩

/-- **The same knot has diagrams with different writhes, and the relation is not the framed
one**: the round circle and the circle with one kink are Reidemeister equivalent as diagrams
without directions, but their writhes, `0` and `±1`, are different, and they are not framed
Reidemeister equivalent. -/
theorem unorientedReidemeisterEquivalent_kinkDiagram_writhe (r₁ r₂ : Bool) :
    (kinkDiagram false false r₁ r₂).UnorientedReidemeisterEquivalent
        (kinkDiagram true false r₁ r₂) ∧
      (kinkDiagram false false r₁ r₂).writhe ≠ (kinkDiagram true false r₁ r₂).writhe ∧
      ¬ (kinkDiagram false false r₁ r₂).FramedReidemeisterEquivalent
        (kinkDiagram true false r₁ r₂) := by
  refine ⟨(unorientedReidemeisterEquivalent_kinkDiagram r₁ r₂).1, ?_,
    not_framedReidemeisterEquivalent_kinkDiagram r₁ r₂⟩
  rw [writhe_kinkDiagram_false_false, writhe_kinkDiagram_true_false]
  cases r₁ <;> simp

/-- **Reversing one circle of the Hopf link**: the diagram of the Hopf link with two crossings is
Reidemeister equivalent, as a diagram without directions, to the same diagram with its first
circle reversed, but the two are not Reidemeister equivalent as directed diagrams.  So for
diagrams of links the relation is strictly larger than the relation for directed diagrams. -/
theorem unorientedReidemeisterEquivalent_hopfFlatPlane_reorient :
    hopfFlatPlane.UnorientedReidemeisterEquivalent (hopfFlatPlane.reorient ![true, false]) ∧
      ¬ hopfFlatPlane.ReidemeisterEquivalent (hopfFlatPlane.reorient ![true, false]) := by
  have hD : hopfFlatPlane.IsDiagramOf Knot.hopfLink :=
    ⟨_, Grid.Diagram.isotopic_hopfLink_hopfFlat, hopfFlatPlane_isProjectionOf⟩
  exact ⟨unorientedReidemeisterEquivalent_reorient _ _, fun h =>
    Knot.not_equivalent_reorient_hopfLink (h.equivalent hD (hD.reorient _)).symm⟩

/-- **The Hopf link is linked**: the diagram of the Hopf link with two crossings is not
Reidemeister equivalent, as a diagram without directions, to any diagram of the trivial link with
two components. -/
theorem not_unorientedReidemeisterEquivalent_hopfFlatPlane {D : PlaneDiagram 2}
    (hD : D.IsDiagramOf (Knot.unlink 2)) : ¬ hopfFlatPlane.UnorientedReidemeisterEquivalent D :=
  fun h => Knot.not_unorientedEquivalent_hopfLink_unlink (h.unorientedEquivalent
    ⟨_, Grid.Diagram.isotopic_hopfLink_hopfFlat, hopfFlatPlane_isProjectionOf⟩ hD)

/-- **The clasp is not related to the two disjoint circles**, even as a diagram without
directions: in the clasp the finger passes over the first circle once, in the diagram of the
disjoint circles never, and the parity of this number is an invariant. -/
theorem not_unorientedReidemeisterEquivalent_clasp (o₁ o₂ : Bool) :
    ¬ (bigonDiagram false o₁ o₂).UnorientedReidemeisterEquivalent
      (bigonDiagram true true false) := by
  intro h
  obtain ⟨σ, hσ⟩ := h.ncard_overPoints_mod_two
  have e := hσ 1 0 (by decide)
  have h0 : (bigonDiagram false o₁ o₂).overPoints (σ 1) (σ 0) = ∅ := by
    refine Set.subset_empty_iff.1 ?_
    rw [← crossings_bigonDiagram_false o₁ o₂]
    exact (bigonDiagram false o₁ o₂).overPoints_subset_crossings
      fun h => absurd (σ.injective h) (by decide)
  rw [overPoints_clasp, h0, Set.ncard_singleton, Set.ncard_empty] at e
  omega

/-- The two disjoint circles and the circle with the finger over it differ by a second move, so
they are Reidemeister equivalent as diagrams without directions. -/
theorem unorientedReidemeisterEquivalent_bigonDiagram (o₁ o₂ : Bool) :
    (bigonDiagram false o₁ o₂).UnorientedReidemeisterEquivalent (bigonDiagram true true true) :=
  (reidemeisterEquivalent_bigonDiagram o₁ o₂).1.unorientedReidemeisterEquivalent

/-- **A strand can be moved across a crossing**: the two diagrams of two crossing circles and a
strand that passes their crossing on one side or on the other differ by a third move, so they are
Reidemeister equivalent as diagrams without directions. -/
theorem unorientedReidemeisterEquivalent_triDiagram :
    (triDiagram false (Equiv.refl _)).UnorientedReidemeisterEquivalent
      (triDiagram true (Equiv.refl _)) :=
  IsReidemeisterMove.unorientedReidemeisterEquivalent (Or.inr (Or.inr isOmega3_triDiagram))

/-- **The trefoil diagram cannot be unknotted**: the plane diagram of the trefoil with three
crossings is not Reidemeister equivalent to the round circle, even as a diagram without
directions. -/
theorem not_unorientedReidemeisterEquivalent_trefoilPlane_roundPlane :
    ¬ trefoilPlane.UnorientedReidemeisterEquivalent roundPlane := by
  intro h
  rcases (unorientedReidemeisterEquivalent_iff_isotopic_of_knot
    trefoilPlane_isProjectionOf.isDiagramOf roundPlane_isProjectionOf_unknot.isDiagramOf).1 h
    with h1 | h1
  · exact Knot.not_isotopic_leftTrefoil_unknot h1
  · have h2 := h1.reverse
    rw [Knot.Link.reverse, Knot.Link.reverse, Knot.Link.reorient_reorient_self] at h2
    exact Knot.not_isotopic_leftTrefoil_unknot (h2.trans Knot.unknot_isotopic_reverse.symm)

/-- **Every diagram of the trivial knot can be unknotted**: every plane diagram of the unknot,
however complicated, is Reidemeister equivalent, as a diagram without directions, to the round
circle. -/
theorem unorientedReidemeisterEquivalent_roundPlane_of_isDiagramOf {K : PlaneDiagram 1}
    (h : K.IsDiagramOf Knot.unknot) : K.UnorientedReidemeisterEquivalent roundPlane :=
  (unorientedReidemeisterEquivalent_iff_unorientedEquivalent h
    roundPlane_isProjectionOf_unknot.isDiagramOf).2 (Knot.Link.UnorientedEquivalent.refl _)

/-- **Any two diagrams of the unoriented trefoil are related**: every plane diagram of the
left-handed trefoil, and every plane diagram of its reverse, is Reidemeister equivalent, as a
diagram without directions, to the diagram of the trefoil with three crossings. -/
theorem unorientedReidemeisterEquivalent_trefoilPlane_of_isDiagramOf {K : PlaneDiagram 1}
    (h : K.IsDiagramOf Knot.leftTrefoil ∨ K.IsDiagramOf Knot.leftTrefoil.reverse) :
    K.UnorientedReidemeisterEquivalent trefoilPlane := by
  rcases h with h | h
  · exact (unorientedReidemeisterEquivalent_iff_unorientedEquivalent h
      trefoilPlane_isProjectionOf.isDiagramOf).2 (Knot.Link.UnorientedEquivalent.refl _)
  · exact (unorientedReidemeisterEquivalent_iff_unorientedEquivalent h
      trefoilPlane_isProjectionOf.isDiagramOf).2 (Knot.Link.unorientedEquivalent_reverse _).symm

/-- **The trefoil diagram is not related to its mirror image**, the diagram with the same curve
and all crossings changed, even as a diagram without directions: the trefoil is isotopic to its
reverse, so the reversed diagram is Reidemeister equivalent to the diagram as a directed diagram,
and the diagram is not Reidemeister equivalent to its mirror image. -/
theorem not_unorientedReidemeisterEquivalent_trefoilPlane_mirror :
    ¬ trefoilPlane.UnorientedReidemeisterEquivalent trefoilPlane.mirror := by
  intro h
  rcases unorientedReidemeisterEquivalent_iff_of_knot.1 h with h1 | h1
  · exact not_reidemeisterEquivalent_trefoilPlane_mirror h1
  · have hD := trefoilPlane_isProjectionOf.isDiagramOf
    have h2 : trefoilPlane.ReidemeisterEquivalent trefoilPlane.reverse :=
      (reidemeisterEquivalent_iff_equivalent hD hD.reverse).2
        Knot.leftTrefoil_isotopic_reverse.equivalent
    exact not_reidemeisterEquivalent_trefoilPlane_mirror (h2.trans h1)

end Examples

end PlaneDiagram

end Diagram
