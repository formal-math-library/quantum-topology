/-
Tests for resolutions of a link diagram with several marks on an arc.
-/
import Canon.KhovanovRozansky.MarkedResolution
import Canon.KhovanovRozansky.ClosedGraph.Sanity
import Canon.KhovanovRozansky.LinkResolution.Sanity
import Canon.Lemmas.KhovanovRozansky.Subdivision
import Canon.Lemmas.KhovanovRozansky.SubdivisionArcs
import Canon.Lemmas.KhovanovRozansky.SubdivisionWide

/-!
# Tests for `KhovanovRozansky.markedResolution`

The graph `markedResolution.subdivide Γ r` replaces each mark `m` of a closed graph `Γ` by a
chain of `r m + 1` marks, and `markedResolution D o r s` is the resolution of a link diagram with
`r e + 1` marks on the arc `e`.

* The graph itself: without further marks it is the graph one started from; the numbers of its
  wide edges and arcs; which mark follows which; the number of circles left when the wide edges
  are deleted, the parity and, for every `n`, the cohomology do not depend on the marks.
* Examples: the circle with two marks, which is `ClosedGraph.circleTwoMarks`; the circle with any
  number of marks, whose cohomology is that of a circle for every `n`; the graph `theta` with a
  further mark on one loop.
* Resolutions: without further marks `markedResolution` is `resolution`; the counts; for every
  `n` the cohomology of every resolution does not depend on the marks, in every degree; for
  `n = 2` that of a resolution of a planar diagram has total dimension `2 ^ k`; for `n = 1`
  a resolution with a wide edge has no cohomology; for every `n` the circle without crossings,
  with any marks, has the cohomology of the circle; the two resolutions of the diagram of the
  unknot with one crossing, with one further mark on each arc.
-/

namespace KhovanovRozansky

namespace MarkedResolutionSanity

open ClosedGraph markedResolution Diagram.Example

open scoped TensorProduct DirectSum

variable {M : Type} (Γ : ClosedGraph M) (r : M → ℕ)

/-- A mark of a subdivided graph as the pair of the mark it replaces and its place in the
chain. -/
def pair {M : Type} {r : M → ℕ} (x : Σ m : M, Fin (r m + 1)) : M × ℕ :=
  (x.1, x.2)

/-! ### The subdivided graph -/

/-- Link. Without further marks the subdivided graph is the graph one started from, the mark
`m` being renamed `(m, 0)`. -/
theorem subdivide_zero :
    (subdivide Γ fun _ => 0).wide = Γ.wide.map (fun t i => (⟨t i, 0⟩ : Σ _ : M, Fin (0 + 1))) ∧
      (subdivide Γ fun _ => 0).arcs = Γ.arcs.map (fun a => (⟨a.1, 0⟩, ⟨a.2, 0⟩)) ∧
      (subdivide Γ fun _ => 0).loops = Γ.loops := by
  refine ⟨?_, ?_, rfl⟩
  · rw [wide_subdivide, subdivideWide]
    refine List.map_congr_left fun t _ => funext fun i => ?_
    fin_cases i <;> rfl
  · rw [arcs_subdivide, subdivideArcs]
    simp

/-- Value. The subdivided graph has the wide edges and the loops without marks of the graph,
and `r m` more arcs for every mark `m`. -/
theorem length_subdivide [Fintype M] :
    (subdivide Γ r).wide.length = Γ.wide.length ∧
      (subdivide Γ r).arcs.length = Γ.arcs.length + ∑ m, r m ∧
      (subdivide Γ r).loops = Γ.loops := by
  classical
  refine ⟨by simp [subdivideWide], ?_, rfl⟩
  have h : (headMarks Γ.wide Γ.arcs).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun m => List.mem_toFinset.2 (Γ.mem_headMarks m)
  rw [arcs_subdivide, subdivideArcs, List.length_append, List.length_map, List.length_flatMap,
    ← h, List.sum_toFinset _ Γ.nodup_headMarks]
  simp

/-- Property. In the subdivided graph a mark is followed by the next mark of its chain, and the
last mark of a chain by the first mark of the chain of the mark that follows in the graph: at a
wide edge the chain on the thin edge entering on the left is followed by the chain on the thin
edge leaving on the left, and likewise on the right. -/
theorem follows_subdivide_iff (x y : Σ m : M, Fin (r m + 1)) :
    (subdivide Γ r).Follows x y ↔
      (x.1 = y.1 ∧ (x.2 : ℕ) + 1 = y.2) ∨
        (Γ.Follows x.1 y.1 ∧ x.2 = Fin.last _ ∧ y.2 = 0) := by
  obtain ⟨m, i⟩ := x
  obtain ⟨m', i'⟩ := y
  unfold Follows
  rw [wide_subdivide, arcs_subdivide, subdivideWide, subdivideArcs]
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and,
    Prod.mk.injEq, Sigma.mk.injEq, exists_exists_and_eq_and, Matrix.cons_val]
  constructor
  · rintro ((⟨a, ha, ⟨rfl, h1⟩, rfl, h2⟩ | ⟨a, -, k, ⟨rfl, h1⟩, rfl, h2⟩) |
      ⟨t, ht, (⟨⟨rfl, h1⟩, rfl, h2⟩ | ⟨⟨rfl, h1⟩, rfl, h2⟩)⟩)
    · exact Or.inr ⟨Or.inl ha, (eq_of_heq h2).symm, (eq_of_heq h1).symm⟩
    · refine Or.inl ⟨rfl, ?_⟩
      rw [← eq_of_heq h1, ← eq_of_heq h2]
      simp
    · exact Or.inr ⟨Or.inr ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩, (eq_of_heq h1).symm, (eq_of_heq h2).symm⟩
    · exact Or.inr ⟨Or.inr ⟨t, ht, Or.inr ⟨rfl, rfl⟩⟩, (eq_of_heq h1).symm, (eq_of_heq h2).symm⟩
  · rintro (⟨rfl, h⟩ | ⟨(ha | ⟨t, ht, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩), hi, hi'⟩)
    · refine Or.inl (Or.inr ⟨m, Γ.mem_headMarks m, ⟨i, by omega⟩, ⟨rfl, ?_⟩, rfl, ?_⟩)
      · exact heq_of_eq (Fin.ext h)
      · exact heq_of_eq (Fin.ext rfl)
    · exact Or.inl (Or.inl ⟨(m', m), ha, ⟨rfl, heq_of_eq hi'.symm⟩, rfl, heq_of_eq hi.symm⟩)
    · exact Or.inr ⟨t, ht, Or.inl ⟨⟨rfl, heq_of_eq hi.symm⟩, rfl, heq_of_eq hi'.symm⟩⟩
    · exact Or.inr ⟨t, ht, Or.inr ⟨⟨rfl, heq_of_eq hi.symm⟩, rfl, heq_of_eq hi'.symm⟩⟩

/-- Property. Further marks change neither the number of circles left when the wide edges are
deleted nor the parity. -/
theorem numCircles_and_parity_subdivide :
    (subdivide Γ r).numCirclesDeletingWideEdges = Γ.numCirclesDeletingWideEdges ∧
      (subdivide Γ r).parity = Γ.parity :=
  ⟨numCirclesDeletingWideEdges_subdivide Γ r, parity_subdivide Γ r⟩

/-- Property. For every `n` the cohomology of a closed graph does not depend on the marks: in
every degree the cohomology of the subdivided graph is isomorphic to that of the graph. -/
theorem cohomology_subdivide_linearEquiv (n : ℕ) (j : ℤ) :
    Nonempty ((subdivide Γ r).cohomology n j ≃ₗ[ℚ] Γ.cohomology n j) :=
  ClosedGraph.nonempty_cohomology_subdivide_linearEquiv Γ r n j

/-! ### Circles and graphs with one wide edge -/

/-- Link. The circle with one mark, with one further mark, is the circle with two marks
`ClosedGraph.circleTwoMarks`: an arc from the second mark to the first and an arc from the
first to the second. -/
theorem subdivide_circle :
    (subdivide circle fun _ => 1).wide = [] ∧
      (subdivide circle fun _ => 1).arcs = [(⟨(), 0⟩, ⟨(), 1⟩), (⟨(), 1⟩, ⟨(), 0⟩)] ∧
      (subdivide circle fun _ => 1).loops = 0 ∧
      (subdivide circle fun _ => 1).arcs.map
        (Prod.map (fun x => decide (x.2 = 0)) fun x => decide (x.2 = 0)) = circleTwoMarks.arcs := by
  decide

/-- Value. For every `n` the circle with `k + 1` marks has the cohomology of the circle: of
dimension one in the degrees `1 - n, 3 - n, …, n - 1`, and zero otherwise. -/
theorem finrank_cohomology_subdivide_circle (k n : ℕ) (j : ℤ) :
    Module.finrank ℚ ((subdivide circle fun _ => k).cohomology n j)
      = if ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 :=
  finrank_cohomology_subdivide_of_unique circle rfl rfl _ n j

/-- Value. The graph `theta` with one further mark on its left loop: the wide edge is bounded by
the first marks of the two loops that leave it and by their last marks, and the two marks of the
left loop bound an arc. -/
theorem subdivide_theta :
    (subdivide theta fun b => if b then 1 else 0).wide
        = [![⟨true, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨true, 1⟩]] ∧
      (subdivide theta fun b => if b then 1 else 0).arcs = [(⟨true, 1⟩, ⟨true, 0⟩)] ∧
      (subdivide theta fun b => if b then 1 else 0).loops = 0 := by
  decide

/-- Value. With any further marks the graph `theta` has parity `2` and one circle is left when
its wide edge is deleted, and for `n = 2` its cohomology has total dimension `2`. -/
theorem parity_and_finrank_cohomology_subdivide_theta (r : Bool → ℕ) :
    (subdivide theta r).parity = 2 ∧ (subdivide theta r).numCirclesDeletingWideEdges = 1 ∧
      Module.finrank ℚ (⨁ j : ℤ, (subdivide theta r).cohomology 2 j) = 2 := by
  refine ⟨(parity_subdivide theta r).trans parity_theta,
    (numCirclesDeletingWideEdges_subdivide theta r).trans numCirclesDeletingWideEdges_theta, ?_⟩
  obtain ⟨e, -⟩ := exists_cohomology_subdivide_linearEquiv_mem_iff theta r rfl (by
    rw [numCirclesDeletingWideEdges_theta, parity_theta]
    decide)
  rw [e.finrank_eq, (finite_and_finrank_tensorPower_cohomologyRing _).2,
    numCirclesDeletingWideEdges_subdivide, numCirclesDeletingWideEdges_theta]
  rfl

/-! ### Resolutions of a link diagram -/

/-- Link. With one mark on every arc the marked resolution is the resolution
`KhovanovRozansky.resolution`, the mark on the arc `e` being renamed `(e, 0)`. -/
theorem markedResolution_zero (D : Diagram.PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) :
    (markedResolution D o (fun _ => 0) s).wide
        = (resolution D o s).wide.map (fun t i => (⟨t i, 0⟩ : Σ _ : D.Edge, Fin (0 + 1))) ∧
      (markedResolution D o (fun _ => 0) s).arcs
        = (resolution D o s).arcs.map (fun a => (⟨a.1, 0⟩, ⟨a.2, 0⟩)) ∧
      (markedResolution D o (fun _ => 0) s).loops = 0 :=
  subdivide_zero (resolution D o s)

/-- Value. A marked resolution has a wide edge for each crossing at which it is the resolution
`Γ¹`, two arcs for each crossing at which it is the resolution `Γ⁰`, one arc for each component
without crossings and one more arc for each further mark; it has no loop without marks. -/
theorem length_markedResolution (D : Diagram.PD) (o : D.Orientation) (r : D.Edge → ℕ)
    (s : Fin D.numCrossings → Bool) :
    (markedResolution D o r s).wide.length = (List.finRange D.numCrossings).countP s ∧
      (markedResolution D o r s).arcs.length
        = 2 * (List.finRange D.numCrossings).countP (fun c => !s c) + D.loops + ∑ e, r e ∧
      (markedResolution D o r s).loops = 0 := by
  have h := length_subdivide (resolution D o s) r
  exact ⟨h.1.trans (resolution_wide_length D o s),
    h.2.1.trans (by rw [resolution_arcs_length]), rfl⟩

/-- Property. The number of circles left when the wide edges are deleted and the parity of a
marked resolution are those of the resolution with one mark on every arc. -/
theorem numCircles_and_parity_markedResolution (D : Diagram.PD) (o : D.Orientation)
    (r : D.Edge → ℕ) (s : Fin D.numCrossings → Bool) :
    (markedResolution D o r s).numCirclesDeletingWideEdges
        = (resolution D o s).numCirclesDeletingWideEdges ∧
      (markedResolution D o r s).parity = (resolution D o s).parity :=
  numCircles_and_parity_subdivide (resolution D o s) r

/-- Property. For `n = 2` the cohomology of a resolution of a planar oriented link diagram does
not depend on the marks: in every degree the cohomology of the marked resolution is isomorphic
to that of the resolution with one mark on every arc, and its total dimension is `2 ^ k`, where
`k` is the number of circles left when the wide edges are deleted. -/
theorem cohomology_markedResolution_of_isPlanar (D : Diagram.PD) (o : D.Orientation)
    (h : D.IsPlanar) (r : D.Edge → ℕ) (s : Fin D.numCrossings → Bool) :
    (∀ j : ℤ, Nonempty ((markedResolution D o r s).cohomology 2 j ≃ₗ[ℚ]
        (resolution D o s).cohomology 2 j)) ∧
      Module.finrank ℚ (⨁ j : ℤ, (markedResolution D o r s).cohomology 2 j)
        = 2 ^ (resolution D o s).numCirclesDeletingWideEdges := by
  refine ⟨nonempty_cohomology_markedResolution_linearEquiv D o h r s, ?_⟩
  obtain ⟨e, -⟩ := exists_cohomology_markedResolution_linearEquiv_mem_iff D o h r s
  rw [e.finrank_eq, (finite_and_finrank_tensorPower_cohomologyRing _).2,
    (numCircles_and_parity_markedResolution D o r s).1]

/-- Property. For every `n` the cohomology of a resolution of an oriented link diagram does not
depend on the marks: for every resolution, with or without wide edges, and in every degree, the
cohomology of the marked resolution is isomorphic to that of the resolution with one mark on
every arc. -/
theorem cohomology_markedResolution_linearEquiv (D : Diagram.PD) (o : D.Orientation)
    (r : D.Edge → ℕ) (s : Fin D.numCrossings → Bool) (n : ℕ) (j : ℤ) :
    Nonempty ((markedResolution D o r s).cohomology n j ≃ₗ[ℚ] (resolution D o s).cohomology n j) :=
  nonempty_cohomology_markedResolution_linearEquiv_cohomology_resolution D o r s n j

/-- Property. For every `n` the cohomology of the oriented resolution of an oriented link
diagram, the resolution without wide edges, does not depend on the marks. -/
theorem cohomology_markedResolution_of_forall_eq_false (D : Diagram.PD) (o : D.Orientation)
    (r : D.Edge → ℕ) (s : Fin D.numCrossings → Bool) (hs : ∀ c, s c = false) (n : ℕ) (j : ℤ) :
    Nonempty ((markedResolution D o r s).cohomology n j ≃ₗ[ℚ] (resolution D o s).cohomology n j) :=
  nonempty_cohomology_markedResolution_linearEquiv_of_forall_eq_false D o r s hs n j

/-- Value. For `n = 1` a marked resolution with a wide edge has no cohomology, whatever the
marks: the factorization of a wide edge is then contractible. -/
theorem subsingleton_cohomology_markedResolution_one (D : Diagram.PD) (o : D.Orientation)
    (r : D.Edge → ℕ) (s : Fin D.numCrossings → Bool) (c : Fin D.numCrossings) (hc : s c = true)
    (j : ℤ) : Subsingleton ((markedResolution D o r s).cohomology 1 j) := by
  refine subsingleton_cohomology_factorization_one_of_wide _ rfl (fun h => ?_) _ j
  have hlen := (length_markedResolution D o r s).1
  rw [h, List.length_nil] at hlen
  exact List.countP_pos_iff.2 ⟨c, List.mem_finRange c, hc⟩ |>.ne hlen

/-- Value. For every `n` the diagram of the unknot without crossings, with any number of marks
on its circle, has the cohomology of the circle: of dimension one in each of the degrees
`1 - n, 3 - n, …, n - 1`, and zero in the other degrees; for `n = 1` it is `ℚ` in degree `0`. -/
theorem finrank_cohomology_markedResolution_unknot (o : unknot.Orientation) (r : unknot.Edge → ℕ)
    (s : Fin unknot.numCrossings → Bool) (n : ℕ) (j : ℤ) :
    Module.finrank ℚ ((markedResolution unknot o r s).cohomology n j)
      = if ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
  have h : Nat.card unknot.Edge = 1 := natCard_edge_of_numCrossings_eq_zero unknot rfl
  obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h
  have : Unique unknot.Edge := ⟨⟨x⟩, fun y => Subsingleton.elim _ _⟩
  have hw : (resolution unknot o s).wide = [] :=
    List.eq_nil_of_length_eq_zero ((resolution_wide_length unknot o s).trans rfl)
  have hl : (resolution unknot o s).loops = 0 := resolution_loops unknot o s
  have key := finrank_cohomology_subdivide_of_unique (resolution unknot o s) hw hl r n j
  unfold markedResolution
  exact key

/-! ### The diagram of the unknot with one crossing -/

/-- Value. The resolution `Γ¹` of the diagram of the unknot with one crossing, with one further
mark on each of its two arcs: the wide edge is bounded by the first marks of the two arcs,
which leave it, and by their last marks; each arc returns on the side on which it left; the two
marks of each arc bound an arc of the graph. -/
theorem markedResolution_kink_true :
    (markedResolution kink kinkOrientation (fun _ => 1) fun _ => true).wide.map
        (fun t i => pair (t i))
        = [![(kink.edgeOf ((0 : Fin 1), (2 : ZMod 4)), 0),
            (kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)), 0),
            (kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)), 1),
            (kink.edgeOf ((0 : Fin 1), (2 : ZMod 4)), 1)]] ∧
      (markedResolution kink kinkOrientation (fun _ => 1) fun _ => true).arcs.map
        (Prod.map pair pair)
        = [((kink.edgeOf ((0 : Fin 1), (2 : ZMod 4)), 1),
              (kink.edgeOf ((0 : Fin 1), (2 : ZMod 4)), 0)),
            ((kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)), 1),
              (kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)), 0))] := by
  decide

/-- Value. The resolution `Γ⁰` of the diagram of the unknot with one crossing, with one further
mark on each of its two arcs, is two circles with two marks each: no wide edge, and on each
arc an arc of the graph from its last mark to its first and one from its first to its last. -/
theorem markedResolution_kink_false :
    (markedResolution kink kinkOrientation (fun _ => 1) fun _ => false).wide = [] ∧
      (markedResolution kink kinkOrientation (fun _ => 1) fun _ => false).arcs.map
        (Prod.map pair pair)
        = [((kink.edgeOf ((0 : Fin 1), (2 : ZMod 4)), 0),
              (kink.edgeOf ((0 : Fin 1), (2 : ZMod 4)), 1)),
            ((kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)), 0),
              (kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)), 1)),
            ((kink.edgeOf ((0 : Fin 1), (2 : ZMod 4)), 1),
              (kink.edgeOf ((0 : Fin 1), (2 : ZMod 4)), 0)),
            ((kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)), 1),
              (kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)), 0))] := by
  decide

/-- Value. For `n = 2` and any marks, the resolution `Γ⁰` of the diagram of the unknot with one
crossing, two circles, has cohomology of total dimension `4`, and the resolution `Γ¹`, a wide
edge with two loops attached, of total dimension `2`. -/
theorem finrank_cohomology_markedResolution_kink (r : kink.Edge → ℕ) :
    Module.finrank ℚ
        (⨁ j : ℤ, (markedResolution kink kinkOrientation r fun _ => false).cohomology 2 j) = 4 ∧
      Module.finrank ℚ
        (⨁ j : ℤ, (markedResolution kink kinkOrientation r fun _ => true).cohomology 2 j) = 2 := by
  have h : kink.IsPlanar := by decide
  rw [(cohomology_markedResolution_of_isPlanar kink kinkOrientation h r _).2,
    (cohomology_markedResolution_of_isPlanar kink kinkOrientation h r _).2,
    numCirclesDeletingWideEdges_resolution_kink_false,
    numCirclesDeletingWideEdges_resolution_kink_true]
  exact ⟨rfl, rfl⟩

end MarkedResolutionSanity

end KhovanovRozansky
