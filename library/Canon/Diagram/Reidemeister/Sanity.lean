/-
Tests for the Reidemeister moves on combinatorial link diagrams.
-/
import Canon.Diagram.Reidemeister
import Canon.Diagram.Witnesses.Moves
import Canon.Lemmas.Diagram.FigureEightBeside
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Diagram.StrandCount
import Mathlib.Tactic

namespace Diagram

namespace PD

namespace Reidemeister

open Example


/-! ### Pulling strands straight -/

/-- Cutting the pair of darts `0`, `2` out of the one-crossing diagram joins them to each other
and joins their former partners `1`, `3` to each other. -/
theorem detach_kinkEdge :
    detach kinkEdge (0, 0) (0, 2) (0, 0) = (0, 2) ∧ detach kinkEdge (0, 0) (0, 2) (0, 2) = (0, 0) ∧
      detach kinkEdge (0, 0) (0, 2) (0, 1) = (0, 3) ∧
      detach kinkEdge (0, 0) (0, 2) (0, 3) = (0, 1) := by
  decide

/-- Cutting a pair of darts out of a pairing leaves the pairing of the other points alone. -/
theorem detach_hopfEdge :
    detach hopfEdge (0, 0) (0, 2) (0, 1) = (1, 2) ∧ detach hopfEdge (0, 0) (0, 2) (1, 3) = (1, 1) ∧
      detach hopfEdge (0, 0) (0, 2) (1, 1) = (1, 3) := by
  decide

/-- Nothing is pulled straight when the list of crossings is empty. -/
theorem straightened_nil (D : PD) : D.straightened [] = D.edge := rfl

/-- Pulling the strands straight through the first crossing of the trefoil joins the second and
the third crossing by four arcs, two of which are new. -/
theorem straightened_trefoilLeft :
    trefoilLeft.straightened [(0 : Fin 3)] ((1 : Fin 3), 0) = (((2 : Fin 3), 3) : trefoilLeft.Dart) ∧
      trefoilLeft.straightened [(0 : Fin 3)] ((1 : Fin 3), 1) = (((2 : Fin 3), 2) : trefoilLeft.Dart) ∧
      trefoilLeft.straightened [(0 : Fin 3)] ((1 : Fin 3), 2) = (((2 : Fin 3), 0) : trefoilLeft.Dart) ∧
      trefoilLeft.straightened [(0 : Fin 3)] ((1 : Fin 3), 3) = (((2 : Fin 3), 1) : trefoilLeft.Dart) := by
  decide

/-- At a crossing through which the strands are pulled straight, the two ends of each strand are
joined to each other. -/
theorem straightened_self_trefoilLeft :
    trefoilLeft.straightened [(0 : Fin 3)] ((0 : Fin 3), 0) = (((0 : Fin 3), 2) : trefoilLeft.Dart) ∧
      trefoilLeft.straightened [(0 : Fin 3)] ((0 : Fin 3), 1) = (((0 : Fin 3), 3) : trefoilLeft.Dart) := by
  decide

/-- The order in which two crossings are worked off does not matter in the trefoil. -/
theorem straightened_comm_trefoilLeft :
    ∀ d, trefoilLeft.straightened [(0 : Fin 3), (1 : Fin 3)] d =
      trefoilLeft.straightened [(1 : Fin 3), (0 : Fin 3)] d := by
  decide

/-- Pulling the strands straight through the crossing of the one-crossing diagram of the unknot
closes up one strand. -/
theorem closedStrands_kink : kink.closedStrands [(0 : Fin 1)] = 1 := by decide

/-- Pulling the strands straight through both crossings of the Hopf link diagram closes up two
strands, in either order. -/
theorem closedStrands_hopf :
    hopf.closedStrands [(0 : Fin 2), (1 : Fin 2)] = 2 ∧
      hopf.closedStrands [(1 : Fin 2), (0 : Fin 2)] = 2 := by
  decide

/-- In the diagram of the unknot with two crossings one strand closes up. -/
theorem closedStrands_twoCrossingUnknot :
    twoCrossingUnknot.closedStrands [(0 : Fin 2), (1 : Fin 2)] = 1 := by
  decide

/-- In the trefoil no strand closes up before the last crossing is reached, and then one does. -/
theorem closedStrands_trefoilLeft :
    trefoilLeft.closedStrands [(0 : Fin 3)] = 0 ∧
      trefoilLeft.closedStrands [(0 : Fin 3), (1 : Fin 3)] = 0 ∧
      trefoilLeft.closedStrands [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)] = 1 := by
  decide

/-! ### Erasing crossings -/

/-- The round circle is the one-crossing diagram of the unknot with its crossing erased. -/
theorem erases_kink : kink.Erases [(0 : Fin 1)] unknot := by decide

/-- Erasing the crossing of the one-crossing diagram leaves one circle, not two and not none. -/
theorem not_erases_kink :
    ¬ kink.Erases [(0 : Fin 1)] (unlink 2) ∧ ¬ kink.Erases [(0 : Fin 1)] Example.empty := by
  decide

/-- Erasing no crossing does not turn the one-crossing diagram into a circle. -/
theorem not_erases_nil_kink : ¬ kink.Erases [] unknot := by decide

/-- The two unlinked circles are the Hopf link diagram with both crossings erased: erasing is
not a Reidemeister move. -/
theorem erases_hopf : hopf.Erases [(0 : Fin 2), (1 : Fin 2)] (unlink 2) := by decide

/-- The erased crossings are exactly the listed ones: the trefoil with one crossing erased is not
a diagram with one crossing. -/
theorem not_erases_trefoilLeft : ¬ trefoilLeft.Erases [(0 : Fin 3)] kink := by decide

/-! ### Curls and the first move -/

/-- The one-crossing diagrams of the unknot are the round circle with a positive, respectively a
negative, curl added. -/
theorem addsCurl_unknot : AddsCurl true unknot kink ∧ AddsCurl false unknot kinkNeg := by decide

/-- The sign of the curl is recorded: the positive one-crossing diagram is not the circle with a
negative curl, nor the other way round. -/
theorem not_addsCurl_unknot :
    ¬ AddsCurl false unknot kink ∧ ¬ AddsCurl true unknot kinkNeg := by
  decide

/-- Adding a curl adds a crossing and keeps the number of components: the one-crossing diagram is
neither itself with a curl added, nor two circles with a curl added. -/
theorem not_addsCurl_kink :
    (∀ positive, ¬ AddsCurl positive kink kink) ∧ ∀ positive, ¬ AddsCurl positive (unlink 2) kink := by
  decide

/-- When the curl of the one-crossing diagram is removed, its strand closes up into a circle: the
diagram is the round circle with a curl added, and not the empty diagram with a curl added. -/
theorem not_addsCurl_empty : ∀ positive, ¬ AddsCurl positive Example.empty kink := by decide

/-- A second positive curl on the same side of a positive curl gives `sameCurls`; the crossing
that remains keeps its over strand, so that the negative one-crossing diagram does not arise. -/
theorem addsCurl_sameCurls :
    AddsCurl true kink sameCurls ∧ ¬ AddsCurl false kink sameCurls ∧
      ¬ AddsCurl true kinkNeg sameCurls := by
  decide

/-- The curl may lie on either side of the strand: `oppositeCurls` is the negative one-crossing
diagram with a positive curl added, and the positive one with a negative curl added. -/
theorem addsCurl_oppositeCurls :
    AddsCurl true kinkNeg oppositeCurls ∧ AddsCurl false kink oppositeCurls := by
  decide

/-- The trefoil has no curl: the right-handed trefoil is no diagram with a curl added, and the
left-handed one is not the Hopf link diagram with a curl added. -/
theorem not_addsCurl_trefoil :
    (∀ (D : PD) (positive : Bool), ¬ AddsCurl positive D trefoilRight) ∧
      ∀ positive, ¬ AddsCurl positive hopf trefoilLeft := by
  refine ⟨?_, by decide⟩
  rintro D positive ⟨d, hd, -⟩
  revert d
  decide

/-- The first move relates the round circle to the one-crossing diagrams, in both directions. -/
theorem isOmega1_unknot :
    unknot.IsOmega1 kink ∧ kink.IsOmega1 unknot ∧ unknot.IsOmega1 kinkNeg ∧
      kinkNeg.IsOmega1 unknot := by
  decide

/-- The first move changes the number of crossings by exactly one, and it does not relate the
two one-crossing diagrams of opposite signs. -/
theorem not_isOmega1 :
    ¬ unknot.IsOmega1 unknot ∧ ¬ unknot.IsOmega1 twoCrossingUnknot ∧ ¬ kink.IsOmega1 kinkNeg ∧
      ¬ hopf.IsOmega1 trefoilLeft := by
  decide

/-- A second curl is one first move away from a diagram with one curl of the right sign: the
circle with two positive curls from the positive one-crossing diagram, the circle with a negative
and a positive curl from either one-crossing diagram.  Two positive curls do not arise from the
negative one-crossing diagram, and a single move never leads from the round circle to a diagram
with two curls. -/
theorem isOmega1_curls :
    kink.IsOmega1 sameCurls ∧ kinkNeg.IsOmega1 oppositeCurls ∧ kink.IsOmega1 oppositeCurls ∧
      ¬ kinkNeg.IsOmega1 sameCurls ∧ ¬ unknot.IsOmega1 sameCurls := by
  decide

/-! ### Bigons and the second move -/

/-- Pushing one arc of a circle over another gives the diagram of the unknot with two
crossings, and pushing one circle over another gives `splitPair`. -/
theorem addsBigon_unknot : AddsBigon unknot twoCrossingUnknot ∧ AddsBigon (unlink 2) splitPair := by
  decide

/-- The second move relates these diagrams in both directions. -/
theorem isOmega2_unknot :
    unknot.IsOmega2 twoCrossingUnknot ∧ twoCrossingUnknot.IsOmega2 unknot ∧
      (unlink 2).IsOmega2 splitPair := by
  decide

/-- The Hopf link diagram has faces with two sides. -/
theorem hopf_face :
    hopf.edge (hopf.rot ((0 : Fin 2), 0)) = (((1 : Fin 2), 2) : hopf.Dart) ∧
      hopf.edge (hopf.rot ((1 : Fin 2), 2)) = (((0 : Fin 2), 0) : hopf.Dart) := by
  decide

/-- A clasp is not removed by the second move: in the Hopf link diagram each strand passes over
at one corner of a face with two sides and under at the other. -/
theorem not_isOmega2_hopf : ¬ (unlink 2).IsOmega2 hopf ∧ ¬ unknot.IsOmega2 hopf := by decide

/-- Two positive curls on the same side of a circle bound a face with two sides, and it is not
removed by the second move. -/
theorem not_isOmega2_sameCurls :
    sameCurls.edge (sameCurls.rot ((0 : Fin 2), 0)) = (((1 : Fin 2), 1) : sameCurls.Dart) ∧
      sameCurls.edge (sameCurls.rot ((1 : Fin 2), 1)) = (((0 : Fin 2), 0) : sameCurls.Dart) ∧
      ¬ unknot.IsOmega2 sameCurls := by
  decide

/-- The two arcs must bound a face: in `oppositeCurlsPos` two arcs join the two crossings, one
of them passing over at both ends and the other under at both ends, and yet the second move does
not apply. -/
theorem not_isOmega2_oppositeCurlsPos :
    oppositeCurlsPos.edge ((0 : Fin 2), 3) = (((1 : Fin 2), 1) : oppositeCurlsPos.Dart) ∧
      oppositeCurlsPos.isOver ((0 : Fin 2), 3) = true ∧
      oppositeCurlsPos.isOver ((1 : Fin 2), 1) = true ∧
      oppositeCurlsPos.edge ((0 : Fin 2), 2) = (((1 : Fin 2), 0) : oppositeCurlsPos.Dart) ∧
      oppositeCurlsPos.isOver ((0 : Fin 2), 2) = false ∧
      oppositeCurlsPos.isOver ((1 : Fin 2), 0) = false ∧
      ¬ unknot.IsOmega2 oppositeCurlsPos := by
  decide

/-- The second move changes the number of crossings by exactly two. -/
theorem not_isOmega2 :
    ¬ unknot.IsOmega2 unknot ∧ ¬ unknot.IsOmega2 kink ∧ ¬ kink.IsOmega2 twoCrossingUnknot := by
  decide

/-- The second move creates no component: the unknot diagram with two crossings is not two
circles with a bigon added. -/
theorem not_isOmega2_unlink : ¬ (unlink 2).IsOmega2 twoCrossingUnknot := by decide

/-- Every diagram is drawn on the sphere, so that any two diagrams have the same genus: the clause
of the second move that the genus is kept holds for every pair of diagrams. -/
theorem sameGenus_all (D D' : PD) : SameGenus D D' :=
  sameGenus D D'

/-- The second move is the addition or the removal of a bigon. -/
theorem isOmega2_iff_addsBigon {D D' : PD} :
    D.IsOmega2 D' ↔ AddsBigon D D' ∨ AddsBigon D' D :=
  isOmega2_iff

/-! ### Triangles and the third move -/

/-- The exchange of passages at a triangle of `trefoilChanged` moves twelve darts in six pairs. -/
theorem trianglePerm_trefoilChanged :
    trefoilChanged.trianglePerm ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1) ((2 : Fin 3), 2) =
        (((1 : Fin 3), 3) : trefoilChanged.Dart) ∧
      trefoilChanged.trianglePerm ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1) ((2 : Fin 3), 0) =
        (((1 : Fin 3), 1) : trefoilChanged.Dart) ∧
      trefoilChanged.trianglePerm ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1) ((0 : Fin 3), 2) =
        (((2 : Fin 3), 3) : trefoilChanged.Dart) ∧
      ∀ d, trefoilChanged.trianglePerm ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1)
        (trefoilChanged.trianglePerm ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1) d) = d := by
  decide

/-- Moving a strand across a triangle of `trefoilChanged` gives the arcs of `threeCurls`. -/
theorem flipEdge_trefoilChanged :
    ∀ d : Fin 3 × ZMod 4,
      (trefoilChanged.flipEdge ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1) d).1.val =
          (threeCurlsEdge d).1.val ∧
        (trefoilChanged.flipEdge ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1) d).2 =
          (threeCurlsEdge d).2 := by
  decide

/-- Moving the strand back across the triangle of `threeCurls` gives back the arcs of the trefoil
diagram. -/
theorem flipEdge_threeCurls :
    ∀ d : Fin 3 × ZMod 4,
      (threeCurls.flipEdge ((2 : Fin 3), 3) ((1 : Fin 3), 3) ((0 : Fin 3), 3) d).1.val =
          (trefoilEdge d).1.val ∧
        (threeCurls.flipEdge ((2 : Fin 3), 3) ((1 : Fin 3), 3) ((0 : Fin 3), 3) d).2 =
          (trefoilEdge d).2 := by
  decide

/-- The arcs after a flip pair the darts again: following an arc twice leads back, and no arc
ends where it starts. -/
theorem flipEdge_flipEdge (D : PD) (a b c d : D.Dart) :
    D.flipEdge a b c (D.flipEdge a b c d) = d ∧ D.flipEdge a b c d ≠ d := by
  refine ⟨?_, fun h => D.edge_ne _ ((D.trianglePerm a b c).eq_symm_apply.mpr h)⟩
  unfold flipEdge
  rw [Equiv.symm_apply_apply, D.edge_edge, Equiv.apply_symm_apply]

/-- Moving a strand across the crossing of the other two turns `trefoilChanged` into
`threeCurls`. -/
theorem flipsTriangle_trefoilChanged : FlipsTriangle trefoilChanged threeCurls := by
  refine ⟨((2 : Fin 3), 1), ((1 : Fin 3), 1), ((0 : Fin 3), 1), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, rfl, Equiv.refl _, fun _ => 0, ?_, ?_⟩ <;> decide

/-- The move back. -/
theorem flipsTriangle_threeCurls : FlipsTriangle threeCurls trefoilChanged := by
  refine ⟨((2 : Fin 3), 3), ((1 : Fin 3), 3), ((0 : Fin 3), 3), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, rfl, Equiv.refl _, fun _ => 0, ?_, ?_⟩ <;> decide

/-- The third move relates `trefoilChanged` and `threeCurls`, in both directions. -/
theorem isOmega3_trefoilChanged :
    trefoilChanged.IsOmega3 threeCurls ∧ threeCurls.IsOmega3 trefoilChanged :=
  ⟨Or.inl flipsTriangle_trefoilChanged, Or.inl flipsTriangle_threeCurls⟩

/-- The trefoil has faces with three sides. -/
theorem trefoilLeft_face :
    trefoilLeft.edge (trefoilLeft.rot ((0 : Fin 3), 1)) = (((2 : Fin 3), 1) : trefoilLeft.Dart) ∧
      trefoilLeft.edge (trefoilLeft.rot ((2 : Fin 3), 1)) = (((1 : Fin 3), 1) : trefoilLeft.Dart) ∧
      trefoilLeft.edge (trefoilLeft.rot ((1 : Fin 3), 1)) = (((0 : Fin 3), 1) : trefoilLeft.Dart) := by
  decide

/-- The triangles of the trefoil cannot be flipped: each of the three strands passes over the
next one, so that they do not lie in three layers. -/
theorem not_flipsTriangle_trefoilLeft (D : PD) : ¬ FlipsTriangle trefoilLeft D := by
  rintro ⟨a, b, c, -, -, -, rfl, rfl, h₃, h, -⟩
  revert a
  decide

/-- Nor can the triangles of the right-handed trefoil. -/
theorem not_flipsTriangle_trefoilRight (D : PD) : ¬ FlipsTriangle trefoilRight D := by
  rintro ⟨a, b, c, -, -, -, rfl, rfl, h₃, h, -⟩
  revert a
  decide

/-- The third move does not relate the two trefoils, nor a trefoil to itself, nor does it apply
to diagrams with fewer than three crossings. -/
theorem not_isOmega3 :
    ¬ trefoilLeft.IsOmega3 trefoilRight ∧ ¬ trefoilLeft.IsOmega3 trefoilLeft ∧
      ¬ hopf.IsOmega3 hopf ∧ ¬ unknot.IsOmega3 unknot :=
  ⟨fun h => h.elim (not_flipsTriangle_trefoilLeft _) (not_flipsTriangle_trefoilRight _),
    fun h => h.elim (not_flipsTriangle_trefoilLeft _) (not_flipsTriangle_trefoilLeft _),
    by decide, by decide⟩

/-! ### Two curls and the framed first move -/

/-- The diagram of the unknot with two crossings is also the round circle with two curls of
opposite signs on the same side. -/
theorem addsTwoCurls_unknot : AddsTwoCurls unknot twoCrossingUnknot := by decide

/-- The framed first move relates the round circle and the diagram with two crossings, and the
negative one-crossing diagram and the triangle with three curls. -/
theorem isFOmega1_unknot :
    unknot.IsFOmega1 twoCrossingUnknot ∧ twoCrossingUnknot.IsFOmega1 unknot ∧
      kinkNeg.IsFOmega1 threeCurls := by
  decide

/-- Two curls of the same sign are not added by the framed first move. -/
theorem not_isFOmega1_sameCurls : ¬ unknot.IsFOmega1 sameCurls := by decide

/-- Two curls of opposite signs on opposite sides of the strand are not added by the framed
first move. -/
theorem not_isFOmega1_oppositeCurls : ¬ unknot.IsFOmega1 oppositeCurls := by decide

/-- The framed first move adds two crossings at a time, so it does not add a single curl; and of
the three curls of `threeCurls` it removes a positive and a negative one, which leaves the
negative and not the positive one-crossing diagram. -/
theorem not_isFOmega1 :
    ¬ unknot.IsFOmega1 kink ∧ ¬ unknot.IsFOmega1 kinkNeg ∧ ¬ kink.IsFOmega1 threeCurls := by
  decide

/-! ### What the moves keep -/

/-- The cutting of pairs, the arcs with strands pulled straight and the count of the strands that
close up satisfy the equations that determine them. -/
theorem isStraightening (D : PD) : D.IsStraightening detach D.straightened D.closedStrands :=
  ⟨fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- Erasing the crossings of a list without repetitions keeps the number of components: a strand
that closes up is counted as a component without crossings. -/
theorem numComponents_eq_of_erases {D' D : PD} {cs : List D'.Crossing} (hcs : cs.Nodup)
    (h : D'.Erases cs D) : D.numComponentsB = D'.numComponentsB := by
  obtain ⟨f, r, hl, hf, hmem, hedge, -⟩ := h
  exact (isStraightening D').numComponents_eq hcs hl hf hmem hedge

/-- Erasing the crossings of a list without repetitions lowers the number of crossings by the
length of the list. -/
theorem numCrossings_eq_of_erases {D' D : PD} {cs : List D'.Crossing} (hcs : cs.Nodup)
    (h : D'.Erases cs D) : D'.numCrossings = D.numCrossings + cs.length := by
  obtain ⟨f, r, -, hf, hmem, -, -⟩ := h
  exact numCrossings_eq_add_length hcs hf hmem

/-- Adding a curl adds one crossing and keeps the number of components. -/
theorem addsCurl_counts {positive : Bool} {D D' : PD} (h : AddsCurl positive D D') :
    D'.numCrossings = D.numCrossings + 1 ∧ D.numComponentsB = D'.numComponentsB := by
  obtain ⟨d, -, -, h⟩ := h
  exact ⟨numCrossings_eq_of_erases (List.nodup_singleton _) h,
    numComponents_eq_of_erases (List.nodup_singleton _) h⟩

/-- Pushing one strand over another adds two crossings and keeps the number of components. -/
theorem addsBigon_counts {D D' : PD} (h : AddsBigon D D') :
    D'.numCrossings = D.numCrossings + 2 ∧ D.numComponentsB = D'.numComponentsB := by
  obtain ⟨a, b, hab, -, -, -, h⟩ := h
  have hnd : [a.1, b.1].Nodup := by simpa using hab
  exact ⟨numCrossings_eq_of_erases hnd h, numComponents_eq_of_erases hnd h⟩

/-- Adding two curls adds two crossings and keeps the number of components. -/
theorem addsTwoCurls_counts {D D' : PD} (h : AddsTwoCurls D D') :
    D'.numCrossings = D.numCrossings + 2 ∧ D.numComponentsB = D'.numComponentsB := by
  obtain ⟨d₁, d₂, hd, -, -, -, -, h⟩ := h
  have hnd : [d₁.1, d₂.1].Nodup := by simpa using hd
  exact ⟨numCrossings_eq_of_erases hnd h, numComponents_eq_of_erases hnd h⟩

/-- The bijection of the darts given by a bijection `e` of the crossings and a rotation `r x` of
the labels of the four darts at each crossing `x`: the dart `(x, i)` goes to `(e x, i + r x)`. -/
def relabel {D D' : PD} (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) :
    D.Dart ≃ D'.Dart where
  toFun d := (e d.1, d.2 + r d.1)
  invFun d := (e.symm d.1, d.2 - r (e.symm d.1))
  left_inv d := by simp
  right_inv d := by simp

/-- The inverse of a relabelling of the darts is the relabelling by the inverse bijection and the
opposite rotations. -/
theorem relabel_symm_apply {D D' : PD} (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (d : D'.Dart) : (relabel e r).symm d = relabel e.symm (fun y => -r (e.symm y)) d :=
  Prod.ext rfl (sub_eq_add_neg _ _)

/-- A relabelling of the darts carries the next dart counterclockwise to the next dart
counterclockwise. -/
theorem rot_relabel {D D' : PD} (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (d : D.Dart) : D'.rot (relabel e r d) = relabel e r (D.rot d) :=
  Prod.ext rfl (add_right_comm _ _ _)

/-- A relabelling of the darts carries the dart across the crossing to the dart across the
crossing. -/
theorem opp_relabel {D D' : PD} (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (d : D.Dart) : D'.opp (relabel e r d) = relabel e r (D.opp d) :=
  Prod.ext rfl (add_right_comm _ _ _)

/-- A diagram is a diagram with a strand moved across a triangle exactly if a relabelling of the
darts carries the flipped arcs to its arcs and over strands to over strands, the components
without crossings being as many. -/
theorem flipsAt_iff {D D' : PD} {a b c : D.Dart} :
    D.FlipsAt a b c D' ↔ D.loops = D'.loops ∧
      ∃ (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4),
        (∀ d, D'.edge (relabel e r d) = relabel e r (D.flipEdge a b c d)) ∧
        ∀ d, D'.isOver (relabel e r d) = D.isOver d :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨fun h => ⟨fun d => h.1 d.1 d.2, fun d => h.2 d.1 d.2⟩,
      fun h => ⟨fun x i => h.1 (x, i), fun x i => h.2 (x, i)⟩⟩

/-- Moving a strand across a crossing keeps the number of crossings and the number of
components: the exchange of passages at the triangle commutes with the passage across the
crossings. -/
theorem flipsTriangle_counts {D D' : PD} (h : FlipsTriangle D D') :
    D'.numCrossings = D.numCrossings ∧ D.numComponentsB = D'.numComponentsB := by
  obtain ⟨a, b, c, hab, hbc, hac, -, -, -, -, h⟩ := h
  obtain ⟨hl, e, r, he, -⟩ := flipsAt_iff.1 h
  refine ⟨by simpa using (Fintype.card_congr e).symm, ?_⟩
  have hτ : D.oppPerm * D.trianglePerm a b c = D.trianglePerm a b c * D.oppPerm :=
    D.oppPerm_mul_triangle_swaps hab hbc hac
  have key : numCycles (D.oppPerm * D.edgePerm) = numCycles (D'.oppPerm * D'.edgePerm) := by
    refine numCycles_eq_of_conj ((D.trianglePerm a b c).trans (relabel e r)) _ _ fun d => ?_
    show D'.opp (D'.edge (relabel e r (D.trianglePerm a b c d))) =
      relabel e r (D.trianglePerm a b c (D.oppPerm (D.edge d)))
    rw [he, opp_relabel, ← Equiv.Perm.mul_apply, ← hτ]
    unfold flipEdge
    rw [Equiv.symm_apply_apply]
    rfl
  unfold numComponentsB
  rw [key, hl]

/-- The first move keeps the number of components and changes the number of crossings by one. -/
theorem isOmega1_counts {D D' : PD} (h : D.IsOmega1 D') :
    D.numComponentsB = D'.numComponentsB ∧
      (D'.numCrossings = D.numCrossings + 1 ∨ D.numCrossings = D'.numCrossings + 1) := by
  rcases h with ⟨p, h⟩ | ⟨p, h⟩
  · exact ⟨(addsCurl_counts h).2, Or.inl (addsCurl_counts h).1⟩
  · exact ⟨(addsCurl_counts h).2.symm, Or.inr (addsCurl_counts h).1⟩

/-- The first move can be undone by a first move, and it never leaves a diagram as it is. -/
theorem isOmega1_symm_irrefl (D D' : PD) :
    (D.IsOmega1 D' ↔ D'.IsOmega1 D) ∧ ¬ D.IsOmega1 D := by
  refine ⟨?_, fun h => ?_⟩
  · unfold IsOmega1
    exact Or.comm
  · have h1 := (isOmega1_counts h).2
    omega

/-- The second move keeps the number of components and changes the number of crossings by
two. -/
theorem isOmega2_counts {D D' : PD} (h : D.IsOmega2 D') :
    D.numComponentsB = D'.numComponentsB ∧
      (D'.numCrossings = D.numCrossings + 2 ∨ D.numCrossings = D'.numCrossings + 2) := by
  rcases h with h | h
  · exact ⟨(addsBigon_counts h).2, Or.inl (addsBigon_counts h).1⟩
  · exact ⟨(addsBigon_counts h).2.symm, Or.inr (addsBigon_counts h).1⟩

/-- The third move keeps the number of components and the number of crossings. -/
theorem isOmega3_counts {D D' : PD} (h : D.IsOmega3 D') :
    D.numComponentsB = D'.numComponentsB ∧ D'.numCrossings = D.numCrossings := by
  rcases h with h | h
  · exact ⟨(flipsTriangle_counts h).2, (flipsTriangle_counts h).1⟩
  · exact ⟨(flipsTriangle_counts h).2.symm, (flipsTriangle_counts h).1.symm⟩

/-- The framed first move keeps the number of components and changes the number of crossings by
two. -/
theorem isFOmega1_counts {D D' : PD} (h : D.IsFOmega1 D') :
    D.numComponentsB = D'.numComponentsB ∧
      (D'.numCrossings = D.numCrossings + 2 ∨ D.numCrossings = D'.numCrossings + 2) := by
  rcases h with h | h
  · exact ⟨(addsTwoCurls_counts h).2, Or.inl (addsTwoCurls_counts h).1⟩
  · exact ⟨(addsTwoCurls_counts h).2.symm, Or.inr (addsTwoCurls_counts h).1⟩

/-! ### One move -/

/-- Each of the three moves is a Reidemeister move. -/
theorem isReidemeisterMove_examples :
    unknot.IsReidemeisterMove kink ∧ unknot.IsReidemeisterMove twoCrossingUnknot ∧
      trefoilChanged.IsReidemeisterMove threeCurls :=
  ⟨by decide, by decide, Or.inr (Or.inr isOmega3_trefoilChanged.1)⟩

/-- A Reidemeister move keeps the number of components and changes the number of crossings by at
most two, in both directions. -/
theorem isReidemeisterMove_counts {D D' : PD} (h : D.IsReidemeisterMove D') :
    D.numComponentsB = D'.numComponentsB ∧ D'.numCrossings ≤ D.numCrossings + 2 ∧
      D.numCrossings ≤ D'.numCrossings + 2 := by
  rcases h with h | h | h
  · exact ⟨(isOmega1_counts h).1, by have := (isOmega1_counts h).2; omega,
      by have := (isOmega1_counts h).2; omega⟩
  · exact ⟨(isOmega2_counts h).1, by have := (isOmega2_counts h).2; omega,
      by have := (isOmega2_counts h).2; omega⟩
  · exact ⟨(isOmega3_counts h).1, by have := (isOmega3_counts h).2; omega,
      by have := (isOmega3_counts h).2; omega⟩

/-- No single move relates the two trefoils, the round circle to itself, to two circles or to
the Hopf link diagram, nor the two one-crossing diagrams to each other. -/
theorem not_isReidemeisterMove :
    ¬ trefoilLeft.IsReidemeisterMove trefoilRight ∧ ¬ unknot.IsReidemeisterMove unknot ∧
      ¬ unknot.IsReidemeisterMove (unlink 2) ∧ ¬ unknot.IsReidemeisterMove hopf ∧
      ¬ kink.IsReidemeisterMove kinkNeg := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  rintro (h | h | h)
  · exact absurd (isOmega1_counts h).2 (by decide)
  · exact absurd (isOmega2_counts h).2 (by decide)
  · exact not_isOmega3.1 h

/-- Each move can be undone by a move of the same kind. -/
theorem isReidemeisterMove_symm {D D' : PD} (h : D.IsReidemeisterMove D') :
    D'.IsReidemeisterMove D := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨h.1.symm, Eq.symm h.2⟩)
  · exact Or.inr (Or.inr h.symm)

/-! ### The local writhes of the crossings of a move -/

/-- The local writhe of a crossing, read at any of its four darts: the crossing is positive when
the directions at a dart and at the next one agree exactly if the next one lies on the under
strand. -/
theorem sign_eq_at (D : PD) (o : D.Orientation) (d : D.Dart) :
    D.sign o d.1 = if (o.out d == o.out (D.rot d)) != D.isOver (D.rot d) then 1 else -1 := by
  have key : ∀ u v : ZMod 4 → Bool, (∀ j, u (j + 2) = !u j) → (∀ j, v (j + 1) = !v j) →
      ∀ i, ((u 0 == u 1) != v 1) = ((u i == u (i + 1)) != v (i + 1)) := by decide
  obtain ⟨c, i⟩ := d
  have h := key (fun j => o.out (c, j)) (fun j => D.isOver (c, j)) (fun j => o.out_opp (c, j))
    (D.isOver_rot c) i
  exact congrArg (fun b : Bool => if b then (1 : ℤ) else -1) h

/-- The crossing of a curl is positive exactly if the dart of the curl lies on the under strand,
whatever the direction of the strand. -/
theorem sign_of_curl (D : PD) (o : D.Orientation) (d : D.Dart) (h : D.edge d = D.rot d) :
    D.sign o d.1 = if D.isOver d then -1 else 1 := by
  have e := o.out_edge d
  rw [h] at e
  have r : D.isOver (D.rot d) = !D.isOver d := D.isOver_rot d.1 d.2
  rw [sign_eq_at D o d, e, r]
  cases o.out d <;> cases D.isOver d <;> rfl

/-- A positive curl adds a crossing of local writhe `+1` and a negative curl one of local writhe
`-1`, for every direction of the strand. -/
theorem sign_of_addsCurl {positive : Bool} {D D' : PD} (h : AddsCurl positive D D')
    (o : D'.Orientation) :
    ∃ c, D'.Erases [c] D ∧ D'.sign o c = if positive then 1 else -1 := by
  obtain ⟨d, hd, hov, he⟩ := h
  refine ⟨d.1, he, ?_⟩
  rw [sign_of_curl D' o d hd, hov]
  cases positive <;> rfl

/-- The crossing of the positive one-crossing diagram has local writhe `+1` and that of the
negative one `-1`, for both directions of the strand. -/
theorem sign_kink (o : kink.Orientation) (o' : kinkNeg.Orientation) :
    kink.sign o (0 : Fin 1) = 1 ∧ kinkNeg.sign o' (0 : Fin 1) = -1 :=
  ⟨sign_of_curl kink o ((0 : Fin 1), 0) (by decide),
    sign_of_curl kinkNeg o' ((0 : Fin 1), 0) (by decide)⟩

/-- The two crossings of a face with two sides at which one strand is on top have opposite local
writhes, for every direction of the strands. -/
theorem sign_add_sign_of_bigon (D : PD) (o : D.Orientation) (a b : D.Dart)
    (hab : D.edge (D.rot a) = b) (hba : D.edge (D.rot b) = a) (hov : D.isOver a ≠ D.isOver b) :
    D.sign o a.1 + D.sign o b.1 = 0 := by
  have e1 := o.out_edge (D.rot a)
  have e2 := o.out_edge (D.rot b)
  rw [hab] at e1
  rw [hba] at e2
  have r1 : D.isOver (D.rot a) = !D.isOver a := D.isOver_rot a.1 a.2
  have r2 : D.isOver (D.rot b) = !D.isOver b := D.isOver_rot b.1 b.2
  rw [sign_eq_at D o a, sign_eq_at D o b, r1, r2, e1, e2]
  revert hov
  cases o.out (D.rot a) <;> cases o.out (D.rot b) <;> cases D.isOver a <;> cases D.isOver b <;>
    simp

/-- The two crossings added by a second move have opposite local writhes, for every direction of
the strands: the move keeps the writhe. -/
theorem sign_of_isOmega2 {D D' : PD} (h : D.IsOmega2 D') (hn : D.numCrossings ≤ D'.numCrossings)
    (o : D'.Orientation) :
    ∃ c₁ c₂, c₁ ≠ c₂ ∧ D'.Erases [c₁, c₂] D ∧ D'.sign o c₁ + D'.sign o c₂ = 0 := by
  rcases h with h | h
  · obtain ⟨a, b, hab, h1, h2, hov, he⟩ := h
    exact ⟨a.1, b.1, hab, he, sign_add_sign_of_bigon D' o a b h1 h2 hov⟩
  · have := (addsBigon_counts h).1
    omega

/-- The two crossings added by a framed first move have opposite local writhes, for every
direction of the strand: the move keeps the writhe. -/
theorem sign_of_isFOmega1 {D D' : PD} (h : D.IsFOmega1 D') (hn : D.numCrossings ≤ D'.numCrossings)
    (o : D'.Orientation) :
    ∃ c₁ c₂, c₁ ≠ c₂ ∧ D'.Erases [c₁, c₂] D ∧ D'.sign o c₁ + D'.sign o c₂ = 0 := by
  rcases h with h | h
  · obtain ⟨d₁, d₂, hd, h1, h2, -, hov, he⟩ := h
    refine ⟨d₁.1, d₂.1, hd, he, ?_⟩
    rw [sign_of_curl D' o d₁ h1, sign_of_curl D' o d₂ h2]
    revert hov
    cases D'.isOver d₁ <;> cases D'.isOver d₂ <;> simp
  · have := (addsTwoCurls_counts h).1
    omega

/-- Both crossings of the Hopf link diagram are positive for one direction of its components and
negative for the other: the face with two sides between them is a clasp, which no second move
removes. -/
theorem sign_hopf :
    hopf.sign hopfOrientation (0 : Fin 2) = 1 ∧ hopf.sign hopfOrientation (1 : Fin 2) = 1 ∧
      hopf.sign hopfOrientationNeg (0 : Fin 2) = -1 ∧
      hopf.sign hopfOrientationNeg (1 : Fin 2) = -1 ∧ ¬ (unlink 2).IsOmega2 hopf := by
  decide

/-! ### Relabellings and erasures that carry directions -/

/-- With the same direction on every dart, a relabelling that carries directions is just a
relabelling. -/
theorem isoCarrying_const_iff (D D' : PD) (b : Bool) :
    IsoCarrying D D' (fun _ => b) (fun _ => b) ↔ D.Iso D' := by
  constructor
  · rintro ⟨hl, e, r, he, ho, -⟩
    exact ⟨hl, e, r, he, ho⟩
  · rintro ⟨hl, e, r, he, ho⟩
    exact ⟨hl, e, r, he, ho, fun _ _ => rfl⟩

/-- A relabelling that carries directions is a relabelling. -/
theorem iso_of_isoCarrying {D D' : PD} {dir : D.Dart → Bool} {dir' : D'.Dart → Bool}
    (h : IsoCarrying D D' dir dir') : D.Iso D' := by
  obtain ⟨hl, e, r, he, ho, -⟩ := h
  exact ⟨hl, e, r, he, ho⟩

/-- With the same direction on every dart, a strand moved across a triangle with the directions
kept is just a strand moved across the triangle. -/
theorem flipsAtCarrying_const_iff (D D' : PD) (a b c : D.Dart) (u : Bool) :
    D.FlipsAtCarrying a b c D' (fun _ => u) (fun _ => u) ↔ D.FlipsAt a b c D' := by
  constructor
  · rintro ⟨hl, e, r, he, ho, -⟩
    exact ⟨hl, e, r, he, ho⟩
  · rintro ⟨hl, e, r, he, ho⟩
    exact ⟨hl, e, r, he, ho, fun _ _ => rfl⟩

/-- A diagram is a diagram with a strand moved across a triangle, the directions being kept,
exactly if a relabelling of the darts carries the flipped arcs to its arcs, over strands to over
strands and directions to directions, the components without crossings being as many. -/
theorem flipsAtCarrying_iff {D D' : PD} {a b c : D.Dart} {dir : D.Dart → Bool}
    {dir' : D'.Dart → Bool} :
    D.FlipsAtCarrying a b c D' dir dir' ↔ D.loops = D'.loops ∧
      ∃ (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4),
        (∀ d, D'.edge (relabel e r d) = relabel e r (D.flipEdge a b c d)) ∧
        (∀ d, D'.isOver (relabel e r d) = D.isOver d) ∧ ∀ d, dir' (relabel e r d) = dir d :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨fun h => ⟨fun d => h.1 d.1 d.2, fun d => h.2.1 d.1 d.2, fun d => h.2.2 d.1 d.2⟩,
      fun h => ⟨fun x i => h.1 (x, i), fun x i => h.2.1 (x, i), fun x i => h.2.2 (x, i)⟩⟩

/-- The half turn of the one-crossing diagram reverses the direction of its strand; no relabelling
carries the positive one-crossing diagram to the negative one. -/
theorem isoCarrying_kink :
    IsoCarrying kinkOriented.1 kinkOriented.1 kinkOriented.2.out (fun d => !kinkOriented.2.out d) ∧
      ¬ IsoCarrying kinkOriented.1 kinkNegOriented.1 kinkOriented.2.out kinkNegOriented.2.out := by
  decide

/-- The Hopf link diagram with one component reversed is the same diagram, but no relabelling
carries the directions of the one to those of the other. -/
theorem not_isoCarrying_hopf :
    hopf.Iso hopf ∧ ¬ IsoCarrying hopf hopf hopfOrientation.out hopfOrientationNeg.out := by
  decide

/-- Erasing no crossing is relabelling. -/
theorem erases_nil_iff (D D' : PD) : D'.Erases [] D ↔ D.Iso D' := by
  constructor
  · rintro ⟨f, r, hl, hf, hmem, he, ho⟩
    have hsurj : Function.Surjective f := fun b => by
      by_contra hb
      exact (List.not_mem_nil (a := b)) ((hmem b).mpr fun x hx => hb ⟨x, hx⟩)
    exact ⟨hl, Equiv.ofBijective f ⟨hf, hsurj⟩, r, he, ho⟩
  · rintro ⟨hl, e, r, he, ho⟩
    exact ⟨e, r, hl, e.injective,
      fun b => ⟨fun hb => absurd hb List.not_mem_nil,
        fun hb => absurd (e.apply_symm_apply b) (hb _)⟩,
      he, ho⟩

/-- An erasure that carries directions is an erasure. -/
theorem erases_of_erasesCarrying {D' D : PD} {cs : List D'.Crossing} {dir' : D'.Dart → Bool}
    {dir : D.Dart → Bool} (h : D'.ErasesCarrying cs D dir' dir) : D'.Erases cs D := by
  obtain ⟨f, r, h, -⟩ := h
  exact ⟨f, r, h⟩

/-- Erasing no crossing while carrying directions is relabelling while carrying directions. -/
theorem erasesCarrying_nil_iff (D D' : PD) (dir : D.Dart → Bool) (dir' : D'.Dart → Bool) :
    D'.ErasesCarrying [] D dir' dir ↔ IsoCarrying D D' dir dir' := by
  constructor
  · rintro ⟨f, r, ⟨hl, hf, hmem, he, ho⟩, hd⟩
    have hsurj : Function.Surjective f := fun b => by
      by_contra hb
      exact (List.not_mem_nil (a := b)) ((hmem b).mpr fun x hx => hb ⟨x, hx⟩)
    exact ⟨hl, Equiv.ofBijective f ⟨hf, hsurj⟩, r, he, ho, hd⟩
  · rintro ⟨hl, e, r, he, ho, hd⟩
    exact ⟨e, r, ⟨hl, e.injective,
      fun b => ⟨fun hb => absurd hb List.not_mem_nil,
        fun hb => absurd (e.apply_symm_apply b) (hb _)⟩,
      he, ho⟩, hd⟩

/-- Erasing no crossing of the Hopf link diagram does not reverse one of its components. -/
theorem not_erasesCarrying_hopf :
    hopf.Erases [] hopf ∧
      ¬ hopf.ErasesCarrying [] hopf hopfOrientation.out hopfOrientationNeg.out := by
  decide

/-! ### The oriented forms of the moves -/

/-- The round circle and the positive one-crossing diagram, with its direction, differ by the
first move in exactly two oriented forms, one for each loop of the diagram: passed
counterclockwise and entered along the under strand, or passed clockwise and entered along the
over strand. -/
theorem isOrientedReidemeisterMove_kink :
    ∀ τ, IsOrientedReidemeisterMove τ (unknotOriented true) kinkOriented ↔
      τ = .inl (true, false) ∨ τ = .inl (false, true) := by
  decide

/-- The round circle and the negative one-crossing diagram differ by the first move in the two
other oriented forms. -/
theorem isOrientedReidemeisterMove_kinkNeg :
    ∀ τ, IsOrientedReidemeisterMove τ (unknotOriented true) kinkNegOriented ↔
      τ = .inl (true, true) ∨ τ = .inl (false, false) := by
  decide

/-- The circle that is left when the curl is removed may have either direction: the code of the
one-crossing diagram, which has no component without crossings, does not determine it. -/
theorem isOrientedReidemeisterMove_unknotOriented :
    ∀ τ, IsOrientedReidemeisterMove τ (unknotOriented false) kinkOriented ↔
      IsOrientedReidemeisterMove τ (unknotOriented true) kinkOriented := by
  decide

/-- The diagram of the unknot with two crossings differs, with its direction, from the positive
one-crossing diagram by a negative curl and from the negative one by a positive curl, in one
oriented form each. -/
theorem isOrientedReidemeisterMove_twoCrossingUnknot_of_kink :
    (∀ τ, IsOrientedReidemeisterMove τ kinkOriented twoCrossingUnknotOriented ↔
        τ = .inl (false, false)) ∧
      ∀ τ, IsOrientedReidemeisterMove τ kinkNegOriented twoCrossingUnknotOriented ↔
        τ = .inl (false, true) := by
  decide

/-- The diagram of the unknot with two crossings differs from the circle by the second move in
exactly one oriented form: the two arcs run in opposite directions, and the first of the two
crossings along the upper strand is negative. -/
theorem isOrientedReidemeisterMove_twoCrossingUnknot :
    ∀ b τ, IsOrientedReidemeisterMove τ (unknotOriented b) twoCrossingUnknotOriented ↔
      τ = .inr (.inl (false, false)) := by
  decide

/-- With the direction of the strand reversed, the same diagram is an instance of another oriented
form of the second move: now the first crossing along the upper strand is positive. -/
theorem isOrientedReidemeisterMove_twoCrossingUnknot_reversed :
    ∀ τ, IsOrientedReidemeisterMove τ (unknotOriented true)
        ⟨twoCrossingUnknot, ⟨fun d => !twoCrossingUnknotOut d, by decide, by decide,
          fun i => i.elim0⟩⟩ ↔
      τ = .inr (.inl (false, true)) := by
  decide

/-- The trefoil diagram with one crossing changed differs from the negative one-crossing diagram
by a strand pushed over another along which it runs in the same direction; both remaining
oriented forms of the second move occur, at two different faces. -/
theorem isOrientedReidemeisterMove_trefoilChanged :
    ∀ τ, IsOrientedReidemeisterMove τ kinkNegOriented trefoilChangedOriented ↔
      τ = .inr (.inl (true, true)) ∨ τ = .inr (.inl (true, false)) := by
  decide

/-- Moving a strand across a crossing turns the trefoil diagram with one crossing changed into
the triangle with three curls, in the oriented form of the third move in which the top strand
crosses the bottom strand positively and the two other crossings are negative. -/
theorem isOrientedMove_threeCurls :
    IsOrientedMove (.inr (.inr (false, true, false))) trefoilChangedOriented threeCurlsOriented := by
  refine ⟨((2 : Fin 3), 1), ((1 : Fin 3), 1), ((0 : Fin 3), 1), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl,
    Equiv.refl _, fun _ => 0, ?_, ?_, ?_⟩ <;> decide

/-- The trefoil diagram with one crossing changed and the triangle with three curls differ by a
third move of this oriented form, read in either order. -/
theorem isOrientedReidemeisterMove_threeCurls :
    IsOrientedReidemeisterMove (.inr (.inr (false, true, false))) trefoilChangedOriented
        threeCurlsOriented ∧
      IsOrientedReidemeisterMove (.inr (.inr (false, true, false))) threeCurlsOriented
        trefoilChangedOriented :=
  ⟨Or.inl ⟨isOrientedMove_threeCurls, by decide⟩, Or.inr ⟨isOrientedMove_threeCurls, by decide⟩⟩

/-- The arcs of the triangle with three curls when the darts of every crossing are numbered from
the opposite end: the labels of the four darts at each crossing are rotated by a half turn. -/
def threeCurlsTurnedEdge (d : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  ((threeCurlsEdge (d.1, d.2 + 2)).1, (threeCurlsEdge (d.1, d.2 + 2)).2 + 2)

instance : Fact (Diagram.IsPlanarPairing threeCurlsTurnedEdge) := ⟨by decide⟩

/-- The triangle with three curls, with its direction, when the darts of every crossing are
numbered from the opposite end. -/
def threeCurlsTurned : Σ D : PD, D.Orientation :=
  ⟨⟨3, threeCurlsTurnedEdge, by decide, by decide, PD.overOfOdd ![false, true, true],
      PD.overOfOdd_rot _, 0⟩,
    ⟨fun d => !trefoilOut d, by decide, by decide, fun i => i.elim0⟩⟩

/-- The numbering of the darts is immaterial: the trefoil diagram with one crossing changed
differs by the same oriented third move from the triangle with three curls whose darts are
numbered from the opposite end at every crossing. -/
theorem isOrientedReidemeisterMove_threeCurlsTurned :
    IsOrientedReidemeisterMove (.inr (.inr (false, true, false))) trefoilChangedOriented
      threeCurlsTurned := by
  refine Or.inl ⟨⟨((2 : Fin 3), 1), ((1 : Fin 3), 1), ((0 : Fin 3), 1), by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, rfl, Equiv.refl _, fun _ => 2, ?_, ?_, ?_⟩, ?_⟩ <;> decide

/-- A move is undone by a move of the same oriented form: the positive one-crossing diagram and
the circle differ, in this order too, by the two forms of the first move found above.  An
oriented move is not a relabelling: no form relates the circle to itself with the other
direction, or the one-crossing diagram to itself. -/
theorem not_isOrientedReidemeisterMove :
    (∀ τ, IsOrientedReidemeisterMove τ kinkOriented (unknotOriented true) ↔
        τ = .inl (true, false) ∨ τ = .inl (false, true)) ∧
      (∀ τ, ¬ IsOrientedReidemeisterMove τ (unknotOriented true) (unknotOriented false)) ∧
      ∀ τ, ¬ IsOrientedReidemeisterMove τ kinkOriented kinkOriented := by
  decide

/-- Forgetting the directions of an oriented curl leaves a curl; it is positive exactly if the
strand passes the loop counterclockwise and goes under first, or clockwise and goes over
first. -/
theorem addsCurl_of_addsOrientedCurl {ccw firstOver : Bool} {X Y : Σ D : PD, D.Orientation}
    (h : AddsOrientedCurl ccw firstOver X Y) : AddsCurl (ccw != firstOver) X.1 Y.1 := by
  obtain ⟨d, hd, hccw, hfirst, he⟩ := h
  refine ⟨d, hd, ?_, erases_of_erasesCarrying he⟩
  have r : Y.1.isOver (Y.1.rot d) = !Y.1.isOver d := Y.1.isOver_rot d.1 d.2
  rw [hccw] at hfirst
  cases ccw
  · rw [if_neg (by simp), r] at hfirst
    rw [← hfirst]; simp
  · rw [if_pos rfl] at hfirst
    rw [hfirst]; simp

/-- Forgetting the directions of an oriented bigon leaves a bigon. -/
theorem addsBigon_of_addsOrientedBigon {parallel firstPositive : Bool}
    {X Y : Σ D : PD, D.Orientation} (h : AddsOrientedBigon parallel firstPositive X Y) :
    AddsBigon X.1 Y.1 := by
  obtain ⟨a, b, hab, h1, h2, ha, hb, -, -, he⟩ := h
  exact ⟨a, b, hab, h1, h2, by rw [ha, hb]; simp, erases_of_erasesCarrying he⟩

/-- Forgetting the directions of an oriented triangle move leaves a triangle move. -/
theorem flipsTriangle_of_flipsOrientedTriangle {tm tb mb : Bool} {X Y : Σ D : PD, D.Orientation}
    (h : FlipsOrientedTriangle tm tb mb X Y) : FlipsTriangle X.1 Y.1 := by
  obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3, ha, hc, -, -, -, hl, e, r, he, ho, -⟩ := h
  exact ⟨a, b, c, hab, hbc, hac, h1, h2, h3,
    fun h => by rw [ha, hc] at h; simpa using h.1.trans h.2, hl, e, r, he, ho⟩

/-- An oriented move of the second kind is the addition of an oriented bigon: the clause that the
genus is kept holds for every pair of diagrams. -/
theorem isOrientedMove_inr_inl_iff {parallel firstPositive : Bool}
    {X Y : Σ D : PD, D.Orientation} :
    IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y ↔
      AddsOrientedBigon parallel firstPositive X Y :=
  isOrientedMove_bigon_iff

/-- With the directions forgotten, a move of an oriented form of the first, second or third kind
is a first, second or third Reidemeister move. -/
theorem isOmega_of_isOrientedMove (X Y : Σ D : PD, D.Orientation) :
    (∀ σ, IsOrientedMove (.inl σ) X Y → X.1.IsOmega1 Y.1) ∧
      (∀ σ, IsOrientedMove (.inr (.inl σ)) X Y → X.1.IsOmega2 Y.1) ∧
      ∀ σ, IsOrientedMove (.inr (.inr σ)) X Y → X.1.IsOmega3 Y.1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ccw, firstOver⟩ h
    exact Or.inl ⟨_, addsCurl_of_addsOrientedCurl h⟩
  · rintro ⟨parallel, firstPositive⟩ h
    exact ⟨Or.inl (addsBigon_of_addsOrientedBigon h.1), h.2⟩
  · rintro ⟨tm, tb, mb⟩ h
    exact Or.inl (flipsTriangle_of_flipsOrientedTriangle h)

/-- With the directions forgotten, a move of an oriented form is a Reidemeister move. -/
theorem isReidemeisterMove_of_isOrientedMove
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} {X Y : Σ D : PD, D.Orientation}
    (h : IsOrientedMove τ X Y) : X.1.IsReidemeisterMove Y.1 := by
  rcases τ with σ | σ | σ
  · exact Or.inl ((isOmega_of_isOrientedMove X Y).1 σ h)
  · exact Or.inr (Or.inl ((isOmega_of_isOrientedMove X Y).2.1 σ h))
  · exact Or.inr (Or.inr ((isOmega_of_isOrientedMove X Y).2.2 σ h))

/-- The crossing added by an oriented first move is positive exactly if the loop is passed
counterclockwise and entered along the under strand, or passed clockwise and entered along the
over strand. -/
theorem sign_of_isOrientedMove_inl {ccw firstOver : Bool} {X Y : Σ D : PD, D.Orientation}
    (h : IsOrientedMove (.inl (ccw, firstOver)) X Y) :
    ∃ c, Y.1.Erases [c] X.1 ∧ Y.1.sign Y.2 c = if ccw != firstOver then 1 else -1 :=
  sign_of_addsCurl (addsCurl_of_addsOrientedCurl h) Y.2

/-- The two crossings added by an oriented second move have opposite local writhes. -/
theorem sign_of_isOrientedMove_inr_inl {parallel firstPositive : Bool}
    {X Y : Σ D : PD, D.Orientation} (h : IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y) :
    ∃ c₁ c₂, c₁ ≠ c₂ ∧ Y.1.Erases [c₁, c₂] X.1 ∧ Y.1.sign Y.2 c₁ + Y.1.sign Y.2 c₂ = 0 := by
  obtain ⟨⟨a, b, hab, h1, h2, ha, hb, -, -, he⟩, -⟩ := h
  exact ⟨a.1, b.1, hab, erases_of_erasesCarrying he,
    sign_add_sign_of_bigon Y.1 Y.2 a b h1 h2 (by rw [ha, hb]; simp)⟩

/-- With the directions forgotten, oriented diagrams that differ by a move of an oriented form of
the first, second or third kind differ by a first, second or third Reidemeister move. -/
theorem isOmega_of_isOrientedReidemeisterMove (X Y : Σ D : PD, D.Orientation) :
    (∀ σ, IsOrientedReidemeisterMove (.inl σ) X Y → X.1.IsOmega1 Y.1) ∧
      (∀ σ, IsOrientedReidemeisterMove (.inr (.inl σ)) X Y → X.1.IsOmega2 Y.1) ∧
      ∀ σ, IsOrientedReidemeisterMove (.inr (.inr σ)) X Y → X.1.IsOmega3 Y.1 := by
  refine ⟨fun σ h => ?_, fun σ h => ?_, fun σ h => ?_⟩
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact (isOmega_of_isOrientedMove X Y).1 σ h
    · exact Or.symm ((isOmega_of_isOrientedMove Y X).1 σ h)
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact (isOmega_of_isOrientedMove X Y).2.1 σ h
    · exact ⟨Or.symm ((isOmega_of_isOrientedMove Y X).2.1 σ h).1,
        Eq.symm ((isOmega_of_isOrientedMove Y X).2.1 σ h).2⟩
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact (isOmega_of_isOrientedMove X Y).2.2 σ h
    · exact Or.symm ((isOmega_of_isOrientedMove Y X).2.2 σ h)

/-- With the directions forgotten, oriented diagrams that differ by a move of an oriented form
differ by a Reidemeister move. -/
theorem isReidemeisterMove_of_isOrientedReidemeisterMove
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} {X Y : Σ D : PD, D.Orientation}
    (h : IsOrientedReidemeisterMove τ X Y) : X.1.IsReidemeisterMove Y.1 :=
  h.elim (fun h => isReidemeisterMove_of_isOrientedMove h.1)
    fun h => isReidemeisterMove_symm (isReidemeisterMove_of_isOrientedMove h.1)

/-- The relation is symmetric: a move is undone by a move of the same oriented form. -/
theorem isOrientedReidemeisterMove_comm {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} :
    IsOrientedReidemeisterMove τ X Y ↔ IsOrientedReidemeisterMove τ Y X :=
  Or.comm

/-- Between diagrams of which the second has more crossings, the move is the one that adds the
curl or the two crossings to the first, and the components without crossings of the second are
among those of the first, with their directions. -/
theorem isOrientedReidemeisterMove_iff_of_numCrossings_lt
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} {X Y : Σ D : PD, D.Orientation}
    (hn : X.1.numCrossings < Y.1.numCrossings) :
    IsOrientedReidemeisterMove τ X Y ↔ IsOrientedMove τ X Y ∧ LoopsAmong Y X := by
  refine ⟨fun h => h.resolve_right fun ⟨h', _⟩ => ?_, Or.inl⟩
  rcases τ with σ | σ | σ
  · have := (addsCurl_counts (addsCurl_of_addsOrientedCurl (X := Y) (Y := X) h')).1
    omega
  · have := (addsBigon_counts (addsBigon_of_addsOrientedBigon (X := Y) (Y := X) h'.1)).1
    omega
  · have := (flipsTriangle_counts (flipsTriangle_of_flipsOrientedTriangle (X := Y) (Y := X) h')).1
    omega

/-- The crossing of the curl of an oriented first move is positive exactly if the loop is passed
counterclockwise and entered along the under strand, or passed clockwise and entered along the
over strand; here `Y` is the diagram with the curl. -/
theorem sign_of_isOrientedReidemeisterMove_inl {ccw firstOver : Bool}
    {X Y : Σ D : PD, D.Orientation}
    (h : IsOrientedReidemeisterMove (.inl (ccw, firstOver)) X Y)
    (hn : X.1.numCrossings < Y.1.numCrossings) :
    ∃ c, Y.1.Erases [c] X.1 ∧ Y.1.sign Y.2 c = if ccw != firstOver then 1 else -1 :=
  sign_of_isOrientedMove_inl ((isOrientedReidemeisterMove_iff_of_numCrossings_lt hn).1 h).1

/-- The two crossings of an oriented second move have opposite local writhes; here `Y` is the
diagram with the two crossings. -/
theorem sign_of_isOrientedReidemeisterMove_inr_inl {parallel firstPositive : Bool}
    {X Y : Σ D : PD, D.Orientation}
    (h : IsOrientedReidemeisterMove (.inr (.inl (parallel, firstPositive))) X Y)
    (hn : X.1.numCrossings < Y.1.numCrossings) :
    ∃ c₁ c₂, c₁ ≠ c₂ ∧ Y.1.Erases [c₁, c₂] X.1 ∧ Y.1.sign Y.2 c₁ + Y.1.sign Y.2 c₂ = 0 :=
  sign_of_isOrientedMove_inr_inl ((isOrientedReidemeisterMove_iff_of_numCrossings_lt hn).1 h).1

/-! ### The order of erasing -/

/-- The values of a pairing with the pair `a`, `b` cut out: `a` and `b` are partners, the former
partners of `a` and `b` are partners, and every other point keeps its partner. -/
theorem detach_apply {α : Type*} [DecidableEq α] {e : α → α} (he : Function.Involutive e)
    (hne : ∀ x, e x ≠ x) {a b : α} (hab : a ≠ b) (x : α) :
    detach e a b x = if x = a then b else if x = b then a else if e x = a then e b
      else if e x = b then e a else e x := by
  have he' : ∀ x, e (e x) = x := he
  unfold detach
  simp only [Equiv.swap_apply_def]
  grind

/-- Two disjoint pairs can be cut out of a pairing in either order. -/
theorem detach_detach_comm {α : Type*} [DecidableEq α] {e : α → α} (he : Function.Involutive e)
    (hne : ∀ x, e x ≠ x) {a b a' b' : α} (hab : a ≠ b) (ha'b' : a' ≠ b') (haa' : a ≠ a')
    (hab' : a ≠ b') (hba' : b ≠ a') (hbb' : b ≠ b') :
    detach (detach e a b) a' b' = detach (detach e a' b') a b := by
  have he1 : Function.Involutive (detach e a b) := swap_conj_involutive he _ _
  have hne1 : ∀ x, detach e a b x ≠ x := fun x => swap_conj_ne hne _ _ x
  have he2 : Function.Involutive (detach e a' b') := swap_conj_involutive he _ _
  have hne2 : ∀ x, detach e a' b' x ≠ x := fun x => swap_conj_ne hne _ _ x
  have inv : ∀ p q, e p = q → e q = p := fun p q h => by rw [← h, he]
  funext x
  rw [detach_apply he1 hne1 ha'b', detach_apply he2 hne2 hab]
  simp only [detach_apply he hne hab, detach_apply he hne ha'b']
  grind

/-- The strands through two crossings can be pulled straight in either order. -/
theorem straightened_swap (D : PD) (c₁ c₂ : D.Crossing) (cs : List D.Crossing) :
    D.straightened (c₁ :: c₂ :: cs) = D.straightened (c₂ :: c₁ :: cs) := by
  by_cases h : c₁ = c₂
  · rw [h]
  have he := (isStraightening D).involutive cs
  have hne := (isStraightening D).apply_ne cs
  have x : ∀ (i j : ZMod 4), ((c₁, i) : D.Dart) ≠ (c₂, j) := fun i j h' => h (congrArg Prod.fst h')
  have y : ∀ (c : D.Crossing) {i j : ZMod 4}, i ≠ j → ((c, i) : D.Dart) ≠ (c, j) :=
    fun c i j hij h' => hij (congrArg Prod.snd h')
  have inv : ∀ {e : D.Dart → D.Dart} (a b : D.Dart), Function.Involutive e →
      Function.Involutive (detach e a b) := fun a b he => swap_conj_involutive he _ _
  have ne : ∀ {e : D.Dart → D.Dart} (a b : D.Dart), (∀ x, e x ≠ x) → ∀ x, detach e a b x ≠ x :=
    fun a b hne x => swap_conj_ne hne _ _ x
  show detach (detach (detach (detach (D.straightened cs) (c₂, 0) (c₂, 2)) (c₂, 1) (c₂, 3))
      (c₁, 0) (c₁, 2)) (c₁, 1) (c₁, 3) =
    detach (detach (detach (detach (D.straightened cs) (c₁, 0) (c₁, 2)) (c₁, 1) (c₁, 3))
      (c₂, 0) (c₂, 2)) (c₂, 1) (c₂, 3)
  rw [detach_detach_comm (inv _ _ he) (ne _ _ hne) (y c₂ (by decide)) (y c₁ (by decide))
      (x _ _).symm (x _ _).symm (x _ _).symm (x _ _).symm,
    detach_detach_comm he hne (y c₂ (by decide)) (y c₁ (by decide))
      (x _ _).symm (x _ _).symm (x _ _).symm (x _ _).symm,
    detach_detach_comm (inv _ _ (inv _ _ he)) (ne _ _ (ne _ _ hne)) (y c₂ (by decide))
      (y c₁ (by decide)) (x _ _).symm (x _ _).symm (x _ _).symm (x _ _).symm,
    detach_detach_comm (inv _ _ he) (ne _ _ hne) (y c₂ (by decide)) (y c₁ (by decide))
      (x _ _).symm (x _ _).symm (x _ _).symm (x _ _).symm]

/-- The arcs after strands are pulled straight do not depend on the order of the list. -/
theorem straightened_perm (D : PD) {cs cs' : List D.Crossing} (h : cs.Perm cs') :
    D.straightened cs = D.straightened cs' := by
  induction h with
  | nil => rfl
  | cons c _ ih => exact congrArg (fun S => detach (detach S (c, 0) (c, 2)) (c, 1) (c, 3)) ih
  | swap c₁ c₂ cs => exact straightened_swap D c₂ c₁ cs
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The number of strands that close up does not depend on the order of the list. -/
theorem closedStrands_perm (D : PD) {cs cs' : List D.Crossing} (h : cs.Perm cs') :
    D.closedStrands cs = D.closedStrands cs' := by
  have h1 := (isStraightening D).numCycles_add cs
  have h2 := (isStraightening D).numCycles_add cs'
  have key : ∀ (f g : D.Dart → D.Dart) (hf : Function.Involutive f) (hg : Function.Involutive g),
      f = g → Function.Involutive.toPerm f hf = Function.Involutive.toPerm g hg := by
    intro f g hf hg hfg
    subst hfg
    rfl
  rw [key _ _ _ ((isStraightening D).involutive cs') (straightened_perm D h), h.length_eq] at h1
  omega

/-- Erasing depends only on which crossings are erased, not on the order in which they are
listed: the same relabelling serves. -/
theorem erasesVia_perm {D' D : PD} {cs cs' : List D'.Crossing} (h : cs.Perm cs')
    (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4) :
    D'.ErasesVia cs D f r ↔ D'.ErasesVia cs' D f r := by
  unfold ErasesVia
  rw [closedStrands_perm D' h, straightened_perm D' h]
  simp only [h.mem_iff]

/-- Erasing depends only on which crossings are erased. -/
theorem erases_perm {D' D : PD} {cs cs' : List D'.Crossing} (h : cs.Perm cs') :
    D'.Erases cs D ↔ D'.Erases cs' D := by
  unfold Erases
  simp only [erasesVia_perm h]

/-- Erasing while carrying directions depends only on which crossings are erased. -/
theorem erasesCarrying_perm {D' D : PD} {cs cs' : List D'.Crossing} (h : cs.Perm cs')
    (dir' : D'.Dart → Bool) (dir : D.Dart → Bool) :
    D'.ErasesCarrying cs D dir' dir ↔ D'.ErasesCarrying cs' D dir' dir := by
  unfold ErasesCarrying
  simp only [erasesVia_perm h]

/-- The two curls of a framed first move may be erased in either order: the result of erasing
crossings does not depend on the order in which they are listed. -/
theorem isFOmega1_of_erases_swap {D D' : PD} {d₁ d₂ : D'.Dart} (h : d₁.1 ≠ d₂.1)
    (h₁ : D'.edge d₁ = D'.rot d₁) (h₂ : D'.edge d₂ = D'.rot d₂)
    (h₃ : D'.edge (D'.opp (D'.rot d₁)) = D'.opp d₂) (ho : D'.isOver d₁ ≠ D'.isOver d₂)
    (he : D'.Erases [d₂.1, d₁.1] D) : D.IsFOmega1 D' :=
  Or.inl ⟨d₁, d₂, h, h₁, h₂, h₃, ho, (erases_perm (List.Perm.swap _ _ _)).mp he⟩

/-! ### The corners of a triangle -/

/-- Six transpositions of twelve different points commute: the product of the last four with the
first two is the product of all six. -/
theorem swaps_rotate {α : Type*} [DecidableEq α] {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : α}
    (h : [p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄, r₁, r₂, r₃, r₄].Nodup) :
    Equiv.swap q₁ r₃ * Equiv.swap q₂ r₄ * Equiv.swap r₁ p₃ * Equiv.swap r₂ p₄ *
        Equiv.swap p₁ q₃ * Equiv.swap p₂ q₄ =
      Equiv.swap p₁ q₃ * Equiv.swap p₂ q₄ * Equiv.swap q₁ r₃ * Equiv.swap q₂ r₄ *
        Equiv.swap r₁ p₃ * Equiv.swap r₂ p₄ := by
  have c : ∀ {x y z t : α}, [x, y, z, t].Nodup → Commute (Equiv.swap x y) (Equiv.swap z t) :=
    fun hn => (Equiv.Perm.disjoint_swap_swap hn).commute
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at h
  have n : ∀ {x y z t : α}, x ≠ y → x ≠ z → x ≠ t → y ≠ z → y ≠ t → z ≠ t →
      [x, y, z, t].Nodup := by
    intro x y z t h1 h2 h3 h4 h5 h6
    simp [h1, h2, h3, h4, h5, h6]
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩,
    ⟨d3, d4, d5, d6, d7, d8, d9, d10, d11⟩, ⟨e4, e5, e6, e7, e8, e9, e10, e11⟩,
    ⟨f5, f6, f7, f8, f9, f10, f11⟩, ⟨g6, g7, g8, g9, g10, g11⟩, ⟨i7, i8, i9, i10, i11⟩,
    ⟨j8, j9, j10, j11⟩, ⟨k9, k10, k11⟩, ⟨l10, l11⟩, m11, -⟩ := h
  have h1 : Commute (Equiv.swap p₁ q₃)
      (Equiv.swap q₁ r₃ * Equiv.swap q₂ r₄ * Equiv.swap r₁ p₃ * Equiv.swap r₂ p₄) :=
    (((c (n a6 a4 a10 (Ne.symm f6) i10 f10)).mul_right
      (c (n a6 a5 a11 (Ne.symm g6) i11 g11))).mul_right
      (c (n a6 a8 a2 i8 (Ne.symm d6) (Ne.symm d8)))).mul_right
      (c (n a6 a9 a3 i9 (Ne.symm e6) (Ne.symm e9)))
  have h2 : Commute (Equiv.swap p₂ q₄)
      (Equiv.swap q₁ r₃ * Equiv.swap q₂ r₄ * Equiv.swap r₁ p₃ * Equiv.swap r₂ p₄) :=
    (((c (n b7 b4 b10 (Ne.symm f7) j10 f10)).mul_right
      (c (n b7 b5 b11 (Ne.symm g7) j11 g11))).mul_right
      (c (n b7 b8 b2 j8 (Ne.symm d7) (Ne.symm d8)))).mul_right
      (c (n b7 b9 b3 j9 (Ne.symm e7) (Ne.symm e9)))
  rw [← h1.eq, mul_assoc (Equiv.swap p₁ q₃), ← h2.eq]
  simp only [mul_assoc]

/-- The twelve darts at three different crossings, listed crossing by crossing, are different. -/
theorem nodup_triangle_darts (D : PD) {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) :
    [D.rot a, D.opp (D.rot a), D.opp a, a, D.rot b, D.opp (D.rot b), D.opp b, b,
      D.rot c, D.opp (D.rot c), D.opp c, c].Nodup := by
  have k : ∀ i : ZMod 4, [i + 1, i + 1 + 2, i + 2, i].Nodup := by decide
  have n : ∀ x : D.Dart, [D.rot x, D.opp (D.rot x), D.opp x, x].Nodup :=
    fun x => List.Nodup.of_map Prod.snd (k x.2)
  have f : ∀ x : D.Dart, ∀ y ∈ [D.rot x, D.opp (D.rot x), D.opp x, x], y.1 = x.1 := by
    intro x y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> rfl
  have d : ∀ {x y : D.Dart}, x.1 ≠ y.1 → List.Disjoint [D.rot x, D.opp (D.rot x), D.opp x, x]
      [D.rot y, D.opp (D.rot y), D.opp y, y] :=
    fun hxy z hx hy => hxy ((f _ z hx).symm.trans (f _ z hy))
  show ([D.rot a, D.opp (D.rot a), D.opp a, a] ++ ([D.rot b, D.opp (D.rot b), D.opp b, b] ++
    [D.rot c, D.opp (D.rot c), D.opp c, c])).Nodup
  refine (n a).append ((n b).append (n c) (d hbc)) ?_
  intro z hz hz'
  rcases List.mem_append.mp hz' with h | h
  · exact d hab hz h
  · exact d hac hz h

/-- The exchange of passages at a triangle does not depend on which corner is named first. -/
theorem trianglePerm_rotate (D : PD) {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) : D.trianglePerm b c a = D.trianglePerm a b c :=
  swaps_rotate (nodup_triangle_darts D hab hbc hac)

/-- The arcs after a strand is moved across a triangle do not depend on which corner is named
first. -/
theorem flipEdge_rotate (D : PD) {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) : D.flipEdge b c a = D.flipEdge a b c := by
  unfold flipEdge
  rw [trianglePerm_rotate D hab hbc hac]

/-- A diagram with a strand moved across a triangle, the directions being kept, is the same
whichever corner of the triangle is named first. -/
theorem flipsAtCarrying_rotate (D : PD) {a b c : D.Dart} (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) {D' : PD} {dir : D.Dart → Bool} {dir' : D'.Dart → Bool}
    (h : D.FlipsAtCarrying a b c D' dir dir') : D.FlipsAtCarrying b c a D' dir dir' := by
  unfold FlipsAtCarrying at h ⊢
  rw [flipEdge_rotate D hab hbc hac]
  exact h

/-! ### All oriented forms -/

/-- Every curl added to an oriented diagram, the directions of the strands and of the components
without crossings being kept, is an oriented first move of one of the four forms. -/
theorem exists_isOrientedReidemeisterMove_of_curl {X Y : Σ D : PD, D.Orientation}
    {d : Y.1.Dart} (hd : Y.1.edge d = Y.1.rot d)
    (he : Y.1.ErasesCarrying [d.1] X.1 Y.2.out X.2.out) (hl : LoopsAmong Y X) :
    ∃ σ, IsOrientedReidemeisterMove (.inl σ) X Y :=
  ⟨(Y.2.out d, Y.1.isOver (if Y.2.out d then d else Y.1.rot d)),
    Or.inl ⟨⟨d, hd, rfl, rfl, he⟩, hl⟩⟩

/-- Every strand pushed over another in an oriented diagram, the directions of the strands and of
the components without crossings being kept, is an oriented second move of one of the four forms:
whichever of the two corners of the new face is named first, and in whichever order the two
crossings are erased. -/
theorem exists_isOrientedReidemeisterMove_of_bigon {X Y : Σ D : PD, D.Orientation}
    {a b : Y.1.Dart} (hab : a.1 ≠ b.1) (h₁ : Y.1.edge (Y.1.rot a) = b)
    (h₂ : Y.1.edge (Y.1.rot b) = a) (ho : Y.1.isOver a ≠ Y.1.isOver b)
    (he : Y.1.ErasesCarrying [a.1, b.1] X.1 Y.2.out X.2.out) (hl : LoopsAmong Y X) :
    ∃ σ, IsOrientedReidemeisterMove (.inr (.inl σ)) X Y := by
  cases ha : Y.1.isOver a
  · have hb : Y.1.isOver b = true := by
      cases hb : Y.1.isOver b
      · exact absurd (ha.trans hb.symm) ho
      · rfl
    exact ⟨(Y.2.out b != Y.2.out a, Y.1.sign Y.2 (if Y.2.out b then b.1 else a.1) == 1),
      Or.inl ⟨⟨⟨b, a, hab.symm, h₂, h₁, hb, ha, by simp, by simp,
        (erasesCarrying_perm (List.Perm.swap _ _ _) _ _).mp he⟩, sameGenus _ _⟩, hl⟩⟩
  · have hb : Y.1.isOver b = false := by
      cases hb : Y.1.isOver b
      · rfl
      · exact absurd (ha.trans hb.symm) ho
    exact ⟨(Y.2.out a != Y.2.out b, Y.1.sign Y.2 (if Y.2.out a then a.1 else b.1) == 1),
      Or.inl ⟨⟨⟨a, b, hab, h₁, h₂, ha, hb, by simp, by simp, he⟩, sameGenus _ _⟩, hl⟩⟩

/-- A strand moved across a crossing in an oriented diagram, at a triangle whose corners are
named from the top strand (it runs along the side that ends at `a` and is the upper strand at
both of its crossings), is an oriented third move of one of the eight forms. -/
theorem exists_isOrientedMove_of_top {X Y : Σ D : PD, D.Orientation} {a b c : X.1.Dart}
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : X.1.edge (X.1.rot a) = b)
    (h₂ : X.1.edge (X.1.rot b) = c) (h₃ : X.1.edge (X.1.rot c) = a) (ha : X.1.isOver a = true)
    (hc : X.1.isOver c = false)
    (hY : X.1.FlipsAtCarrying a b c Y.1 X.2.out Y.2.out) :
    ∃ σ, IsOrientedMove (.inr (.inr σ)) X Y :=
  ⟨(X.1.sign X.2 (if X.1.isOver b then a.1 else c.1) == 1,
      X.1.sign X.2 (if X.1.isOver b then c.1 else a.1) == 1, X.1.sign X.2 b.1 == 1),
    a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, by simp, by simp, by simp, hY⟩

/-- Every strand moved across a crossing in an oriented diagram, the directions of the strands
and of the components without crossings being kept, is an oriented third move of one of the eight
forms, whichever corner of the triangle is named first. -/
theorem exists_isOrientedReidemeisterMove_of_triangle {X Y : Σ D : PD, D.Orientation}
    {a b c : X.1.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : X.1.edge (X.1.rot a) = b) (h₂ : X.1.edge (X.1.rot b) = c)
    (h₃ : X.1.edge (X.1.rot c) = a)
    (hl : ¬ (X.1.isOver a = X.1.isOver b ∧ X.1.isOver b = X.1.isOver c))
    (hY : X.1.FlipsAtCarrying a b c Y.1 X.2.out Y.2.out) (hloops : LoopsAmong Y X) :
    ∃ σ, IsOrientedReidemeisterMove (.inr (.inr σ)) X Y := by
  suffices h : ∃ σ, IsOrientedMove (.inr (.inr σ)) X Y from h.imp fun _ h => Or.inl ⟨h, hloops⟩
  have r₁ := flipsAtCarrying_rotate X.1 hab hbc hac hY
  have r₂ := flipsAtCarrying_rotate X.1 hbc hac.symm hab.symm r₁
  cases ha : X.1.isOver a <;> cases hb : X.1.isOver b <;> cases hc : X.1.isOver c
  · exact absurd ⟨ha.trans hb.symm, hb.trans hc.symm⟩ hl
  · exact exists_isOrientedMove_of_top hac.symm hab hbc.symm h₃ h₁ h₂ hc hb r₂
  · exact exists_isOrientedMove_of_top hbc hac.symm hab.symm h₂ h₃ h₁ hb ha r₁
  · exact exists_isOrientedMove_of_top hbc hac.symm hab.symm h₂ h₃ h₁ hb ha r₁
  · exact exists_isOrientedMove_of_top hab hbc hac h₁ h₂ h₃ ha hc hY
  · exact exists_isOrientedMove_of_top hac.symm hab hbc.symm h₃ h₁ h₂ hc hb r₂
  · exact exists_isOrientedMove_of_top hab hbc hac h₁ h₂ h₃ ha hc hY
  · exact absurd ⟨ha.trans hb.symm, hb.trans hc.symm⟩ hl

/-- The arcs of a diagram of two closed curves, one of them with a curl.  The crossings `0` and
`1` are those of the two curves: the curve without curl passes through their darts `0` and `2`,
from the crossing `0` to the crossing `1` along one arc and back along another.  The crossing `2`
is that of the curl, whose loop joins its darts `0` and `1`.  The darts `(0, 0)`, `(2, 2)` and
`(1, 1)` are the corners of a face with three sides. -/
def pairCurlEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (1, 2)
  | (0, 1) => (2, 2)
  | (0, 2) => (1, 0)
  | (0, 3) => (1, 3)
  | (1, 0) => (0, 2)
  | (1, 1) => (2, 3)
  | (1, 2) => (0, 0)
  | (1, 3) => (0, 3)
  | (2, 0) => (2, 1)
  | (2, 1) => (2, 0)
  | (2, 2) => (0, 1)
  | (2, 3) => (1, 1)

instance : Fact (Diagram.IsPlanarPairing pairCurlEdge) := ⟨by decide⟩

/-- `pairCurlEdge` exchanges the two ends of every arc. -/
theorem pairCurlEdge_edge : ∀ d, pairCurlEdge (pairCurlEdge d) = d := by decide

/-- The two ends of an arc of `pairCurlEdge` are different darts. -/
theorem pairCurlEdge_ne : ∀ d, pairCurlEdge d ≠ d := by decide

/-- The arcs of `pairCurlEdge` after the curve without curl has been moved across the crossing of
the curl: it now passes through the loop of the curl, which runs through the darts `1` and `3` of
the crossings `0` and `1`. -/
def pairThroughCurlEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (1, 2)
  | (0, 1) => (1, 1)
  | (0, 2) => (1, 0)
  | (0, 3) => (2, 0)
  | (1, 0) => (0, 2)
  | (1, 1) => (0, 1)
  | (1, 2) => (0, 0)
  | (1, 3) => (2, 1)
  | (2, 0) => (0, 3)
  | (2, 1) => (1, 3)
  | (2, 2) => (2, 3)
  | (2, 3) => (2, 2)

instance : Fact (Diagram.IsPlanarPairing pairThroughCurlEdge) := ⟨by decide⟩

/-- `pairThroughCurlEdge` exchanges the two ends of every arc. -/
theorem pairThroughCurlEdge_edge : ∀ d, pairThroughCurlEdge (pairThroughCurlEdge d) = d := by
  decide

/-- The two ends of an arc of `pairThroughCurlEdge` are different darts. -/
theorem pairThroughCurlEdge_ne : ∀ d, pairThroughCurlEdge d ≠ d := by decide

/-- Directions on the arcs of `pairCurlEdge`, and also of `pairThroughCurlEdge`: the curve with
the curl leaves the crossing `0` at the dart `1`, runs through the loop of the curl and comes
back through the crossing `1`; the other curve leaves the crossing `0` at the dart `0` exactly if
`b` is true. -/
def pairCurlOut (b : Bool) : Fin 3 × ZMod 4 → Bool
  | (0, 0) => b
  | (0, 1) => true
  | (0, 2) => !b
  | (0, 3) => false
  | (1, 0) => b
  | (1, 1) => false
  | (1, 2) => !b
  | (1, 3) => true
  | (2, 0) => true
  | (2, 1) => false
  | (2, 2) => false
  | (2, 3) => true

/-- `pairCurlOut` gives opposite directions to the two ends of each arc of `pairCurlEdge`. -/
theorem pairCurlOut_edge (b : Bool) : ∀ d, pairCurlOut b (pairCurlEdge d) = !pairCurlOut b d := by
  cases b <;> decide

/-- `pairCurlOut` gives opposite directions to the two ends of each arc of
`pairThroughCurlEdge`. -/
theorem pairCurlOut_throughEdge (b : Bool) :
    ∀ d, pairCurlOut b (pairThroughCurlEdge d) = !pairCurlOut b d := by
  cases b <;> decide

/-- With `pairCurlOut` each strand leaves a crossing opposite to where it arrives. -/
theorem pairCurlOut_opp (b : Bool) :
    ∀ d : Fin 3 × ZMod 4, pairCurlOut b (d.1, d.2 + 2) = !pairCurlOut b d := by
  cases b <;> decide

/-- Two closed curves, one of them with a curl, with directions.  At the crossing `c` the strand
through the darts `1` and `3` is the upper one exactly if `u c` is true: at the crossings `0` and
`1` this is the curve with the curl, on its way into the loop and on its way back, and at the
crossing `2` it is the strand on its way back.  The curve without curl runs from the crossing `0`
to the crossing `1` along the side of the triangle exactly if `b` is true. -/
def pairCurl (u : Fin 3 → Bool) (b : Bool) : Σ D : PD, D.Orientation :=
  ⟨⟨3, pairCurlEdge, pairCurlEdge_edge, pairCurlEdge_ne, PD.overOfOdd u, PD.overOfOdd_rot _, 0⟩,
    ⟨pairCurlOut b, pairCurlOut_edge b, pairCurlOut_opp b, fun i => i.elim0⟩⟩

/-- The diagram `pairCurl u b` after the curve without curl has been moved across the crossing of
the curl, with the same upper strands and the same directions. -/
def pairThroughCurl (u : Fin 3 → Bool) (b : Bool) : Σ D : PD, D.Orientation :=
  ⟨⟨3, pairThroughCurlEdge, pairThroughCurlEdge_edge, pairThroughCurlEdge_ne, PD.overOfOdd u,
    PD.overOfOdd_rot _, 0⟩,
    ⟨pairCurlOut b, pairCurlOut_throughEdge b, pairCurlOut_opp b, fun i => i.elim0⟩⟩

/-- The form of an oriented third move is read off at the triangle: the signs of the three
crossings, with the corners named from the top strand. -/
theorem eq_of_flipsOrientedTriangle {X Y : Σ D : PD, D.Orientation} {σ₀ : Bool × Bool × Bool}
    (key : ∀ a : X.1.Dart,
      X.1.edge (X.1.rot (X.1.edge (X.1.rot (X.1.edge (X.1.rot a))))) = a → X.1.isOver a = true →
      X.1.isOver (X.1.edge (X.1.rot (X.1.edge (X.1.rot a)))) = false →
      (X.1.sign X.2 (if X.1.isOver (X.1.edge (X.1.rot a)) then a.1
        else (X.1.edge (X.1.rot (X.1.edge (X.1.rot a)))).1) = 1 ↔ σ₀.1 = true) ∧
      (X.1.sign X.2 (if X.1.isOver (X.1.edge (X.1.rot a))
        then (X.1.edge (X.1.rot (X.1.edge (X.1.rot a)))).1 else a.1) = 1 ↔ σ₀.2.1 = true) ∧
      (X.1.sign X.2 (X.1.edge (X.1.rot a)).1 = 1 ↔ σ₀.2.2 = true))
    {tm tb mb : Bool} (h : FlipsOrientedTriangle tm tb mb X Y) : (tm, tb, mb) = σ₀ := by
  obtain ⟨a, b, c, -, -, -, h1, h2, h3, ha, hc, htm, htb, hmb, -⟩ := h
  subst h1
  subst h2
  obtain ⟨k1, k2, k3⟩ := key a h3 ha hc
  obtain ⟨s1, s2, s3⟩ := σ₀
  have e1 : tm = s1 := Bool.eq_iff_iff.mpr (htm.trans k1)
  have e2 : tb = s2 := Bool.eq_iff_iff.mpr (htb.trans k2)
  have e3 : mb = s3 := Bool.eq_iff_iff.mpr (hmb.trans k3)
  rw [e1, e2, e3]

/-- When the curve without curl is the top strand, it crosses the two other strands with opposite
signs, and all four such forms of the oriented third move occur, each for exactly one choice of
the upper strand at the curl and of the direction of the curve: the form is determined by the
diagram. -/
theorem isOrientedReidemeisterMove_pairCurl_top :
    (∀ σ, IsOrientedReidemeisterMove (.inr (.inr σ)) (pairCurl ![false, false, false] true)
      (pairThroughCurl ![false, false, false] true) ↔ σ = (true, false, false)) ∧
    (∀ σ, IsOrientedReidemeisterMove (.inr (.inr σ)) (pairCurl ![false, false, false] false)
      (pairThroughCurl ![false, false, false] false) ↔ σ = (false, true, false)) ∧
    (∀ σ, IsOrientedReidemeisterMove (.inr (.inr σ)) (pairCurl ![false, false, true] true)
      (pairThroughCurl ![false, false, true] true) ↔ σ = (false, true, true)) ∧
    ∀ σ, IsOrientedReidemeisterMove (.inr (.inr σ)) (pairCurl ![false, false, true] false)
      (pairThroughCurl ![false, false, true] false) ↔ σ = (true, false, true) := by
  refine ⟨fun σ => ⟨fun h => h.elim (fun h => eq_of_flipsOrientedTriangle (by decide) h.1)
      (fun h => eq_of_flipsOrientedTriangle (by decide) h.1), ?_⟩,
    fun σ => ⟨fun h => h.elim (fun h => eq_of_flipsOrientedTriangle (by decide) h.1)
      (fun h => eq_of_flipsOrientedTriangle (by decide) h.1), ?_⟩,
    fun σ => ⟨fun h => h.elim (fun h => eq_of_flipsOrientedTriangle (by decide) h.1)
      (fun h => eq_of_flipsOrientedTriangle (by decide) h.1), ?_⟩,
    fun σ => ⟨fun h => h.elim (fun h => eq_of_flipsOrientedTriangle (by decide) h.1)
      (fun h => eq_of_flipsOrientedTriangle (by decide) h.1), ?_⟩⟩ <;>
  · rintro rfl
    refine Or.inl ⟨⟨((0 : Fin 3), 0), ((2 : Fin 3), 2), ((1 : Fin 3), 1), by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, rfl, Equiv.refl _, fun _ => 0, ?_, ?_, ?_⟩, ?_⟩ <;> decide

/-- When the curve without curl is the bottom strand, the two strands of the curl cross it with
opposite signs. -/
theorem isOrientedReidemeisterMove_pairCurl_bottom :
    (∀ σ, IsOrientedReidemeisterMove (.inr (.inr σ)) (pairCurl ![true, true, false] true)
      (pairThroughCurl ![true, true, false] true) ↔ σ = (false, false, true)) ∧
    ∀ σ, IsOrientedReidemeisterMove (.inr (.inr σ)) (pairCurl ![true, true, true] true)
      (pairThroughCurl ![true, true, true] true) ↔ σ = (true, true, false) := by
  refine ⟨fun σ => ⟨fun h => h.elim (fun h => eq_of_flipsOrientedTriangle (by decide) h.1)
      (fun h => eq_of_flipsOrientedTriangle (by decide) h.1), ?_⟩,
    fun σ => ⟨fun h => h.elim (fun h => eq_of_flipsOrientedTriangle (by decide) h.1)
      (fun h => eq_of_flipsOrientedTriangle (by decide) h.1), ?_⟩⟩
  · rintro rfl
    refine Or.inl ⟨⟨((2 : Fin 3), 2), ((1 : Fin 3), 1), ((0 : Fin 3), 0), by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, rfl, Equiv.refl _, fun _ => 0, ?_, ?_, ?_⟩, ?_⟩ <;> decide
  · rintro rfl
    refine Or.inl ⟨⟨((1 : Fin 3), 1), ((0 : Fin 3), 0), ((2 : Fin 3), 2), by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, rfl, Equiv.refl _, fun _ => 0, ?_, ?_, ?_⟩, ?_⟩ <;> decide

/-- When the curve without curl passes between the two strands of the curl, it crosses both with
the same sign: all three crossings are negative, or all three are positive.  Together with the
diagrams above, each of the eight oriented forms of the third move occurs. -/
theorem isOrientedReidemeisterMove_pairCurl_middle :
    (∀ σ, IsOrientedReidemeisterMove (.inr (.inr σ)) (pairCurl ![true, false, false] true)
      (pairThroughCurl ![true, false, false] true) ↔ σ = (false, false, false)) ∧
    ∀ σ, IsOrientedReidemeisterMove (.inr (.inr σ)) (pairCurl ![false, true, true] true)
      (pairThroughCurl ![false, true, true] true) ↔ σ = (true, true, true) := by
  refine ⟨fun σ => ⟨fun h => h.elim (fun h => eq_of_flipsOrientedTriangle (by decide) h.1)
      (fun h => eq_of_flipsOrientedTriangle (by decide) h.1), ?_⟩,
    fun σ => ⟨fun h => h.elim (fun h => eq_of_flipsOrientedTriangle (by decide) h.1)
      (fun h => eq_of_flipsOrientedTriangle (by decide) h.1), ?_⟩⟩
  · rintro rfl
    refine Or.inl ⟨⟨((2 : Fin 3), 2), ((1 : Fin 3), 1), ((0 : Fin 3), 0), by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, rfl, Equiv.refl _, fun _ => 0, ?_, ?_, ?_⟩, ?_⟩ <;> decide
  · rintro rfl
    refine Or.inl ⟨⟨((1 : Fin 3), 1), ((0 : Fin 3), 0), ((2 : Fin 3), 2), by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, rfl, Equiv.refl _, fun _ => 0, ?_, ?_, ?_⟩, ?_⟩ <;> decide

/-- Moving the curve without curl across the crossing of the curl is a third move, between the
diagrams without their directions, for the six choices of the upper strands at the three crossings
for which the three strands lie in three layers.  For the two other choices each of the three
strands passes over the next one, and the two diagrams differ by no third move. -/
theorem isOmega3_pairCurl (x y z : Bool) :
    (pairCurl ![x, y, z] true).1.IsOmega3 (pairThroughCurl ![x, y, z] true).1 ↔
      ¬ (x = z ∧ x ≠ y) := by
  cases x <;> cases y <;> cases z <;>
    first
    | exact ⟨fun _ => by decide, fun _ => Or.inl ⟨((0 : Fin 3), 0), ((2 : Fin 3), 2),
        ((1 : Fin 3), 1), by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, rfl, Equiv.refl _, fun _ => 0, by decide, by decide⟩⟩
    | exact ⟨by decide, fun h => absurd ⟨rfl, by decide⟩ h⟩

set_option maxRecDepth 1024 in
/-- The directions are carried along by a move: when the curve without curl is reversed in the
diagram after the move only, the two diagrams differ by no oriented third move, of any form. -/
theorem not_isOrientedReidemeisterMove_pairThroughCurl_reversed :
    ∀ σ, ¬ IsOrientedReidemeisterMove (.inr (.inr σ)) (pairCurl ![true, false, false] true)
      (pairThroughCurl ![true, false, false] false) := by
  decide

/-- An oriented first move keeps the directions of the other strands: the two closed curves, one
with a curl, differ by a first move, in one oriented form, from the Hopf link diagram whose two
crossings are positive, and by no oriented move from the Hopf link diagram with one component
reversed. -/
theorem isOrientedReidemeisterMove_pairCurl_hopf :
    (∀ τ, IsOrientedReidemeisterMove τ ⟨hopf, hopfOrientation⟩
        (pairCurl ![true, false, false] false) ↔ τ = .inl (true, true)) ∧
      ∀ τ, ¬ IsOrientedReidemeisterMove τ ⟨hopf, hopfOrientationNeg⟩
        (pairCurl ![true, false, false] false) := by
  decide +kernel

/-! ### Undoing a third move -/

/-- Six transpositions of twelve different points, given as the values of an injective map: their
product exchanges the two points of each of them, and applying it twice changes nothing. -/
theorem swaps_apply_of_injective {α : Type*} [DecidableEq α] {f : Fin 12 → α}
    (hf : Function.Injective f) (π : Equiv.Perm α)
    (hπ : π = Equiv.swap (f 0) (f 6) * Equiv.swap (f 1) (f 7) * Equiv.swap (f 4) (f 10) *
      Equiv.swap (f 5) (f 11) * Equiv.swap (f 8) (f 2) * Equiv.swap (f 9) (f 3)) :
    π (f 0) = f 6 ∧ π (f 1) = f 7 ∧ π (f 4) = f 10 ∧ π (f 5) = f 11 ∧ π (f 8) = f 2 ∧
      π (f 9) = f 3 ∧ ∀ x, π (π x) = x := by
  subst hπ
  have key : ∀ k : Fin 12,
      (Equiv.swap (f 0) (f 6) * Equiv.swap (f 1) (f 7) * Equiv.swap (f 4) (f 10) *
        Equiv.swap (f 5) (f 11) * Equiv.swap (f 8) (f 2) * Equiv.swap (f 9) (f 3)) (f k) =
      f ((Equiv.swap 0 6 * Equiv.swap 1 7 * Equiv.swap 4 10 * Equiv.swap 5 11 * Equiv.swap 8 2 *
        Equiv.swap 9 3 : Equiv.Perm (Fin 12)) k) := by
    intro k
    simp only [Equiv.Perm.mul_apply, hf.swap_apply]
  have m : ∀ k : Fin 12,
      (Equiv.swap 0 6 * Equiv.swap 1 7 * Equiv.swap 4 10 * Equiv.swap 5 11 * Equiv.swap 8 2 *
        Equiv.swap 9 3 : Equiv.Perm (Fin 12))
      ((Equiv.swap 0 6 * Equiv.swap 1 7 * Equiv.swap 4 10 * Equiv.swap 5 11 * Equiv.swap 8 2 *
        Equiv.swap 9 3 : Equiv.Perm (Fin 12)) k) = k := by decide
  refine ⟨key 0, key 1, key 4, key 5, key 8, key 9, fun x => ?_⟩
  by_cases hx : ∃ k, f k = x
  · obtain ⟨k, rfl⟩ := hx
    rw [key, key, m]
  · have hne : ∀ k, x ≠ f k := fun k e => hx ⟨k, e.symm⟩
    have e : (Equiv.swap (f 0) (f 6) * Equiv.swap (f 1) (f 7) * Equiv.swap (f 4) (f 10) *
        Equiv.swap (f 5) (f 11) * Equiv.swap (f 8) (f 2) * Equiv.swap (f 9) (f 3)) x = x := by
      simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (hne 9) (hne 3),
        Equiv.swap_apply_of_ne_of_ne (hne 8) (hne 2),
        Equiv.swap_apply_of_ne_of_ne (hne 5) (hne 11),
        Equiv.swap_apply_of_ne_of_ne (hne 4) (hne 10),
        Equiv.swap_apply_of_ne_of_ne (hne 1) (hne 7),
        Equiv.swap_apply_of_ne_of_ne (hne 0) (hne 6)]
    rw [e, e]

/-- The exchange of passages at a triangle with corners at three different crossings exchanges, on
each side of the triangle, the two darts of the side with the darts across the crossings at its
ends, and applying it twice changes nothing. -/
theorem trianglePerm_apply (D : PD) {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) :
    D.trianglePerm a b c (D.rot a) = D.opp b ∧ D.trianglePerm a b c (D.opp (D.rot a)) = b ∧
      D.trianglePerm a b c (D.rot b) = D.opp c ∧ D.trianglePerm a b c (D.opp (D.rot b)) = c ∧
      D.trianglePerm a b c (D.rot c) = D.opp a ∧ D.trianglePerm a b c (D.opp (D.rot c)) = a ∧
      ∀ x, D.trianglePerm a b c (D.trianglePerm a b c x) = x :=
  swaps_apply_of_injective (List.nodup_iff_injective_get.mp (nodup_triangle_darts D hab hbc hac))
    _ rfl

/-- The exchange of passages at a triangle is also the exchange at the triangle whose corners are
the darts across the three crossings. -/
theorem trianglePerm_opp (D : PD) {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) : D.trianglePerm (D.opp a) (D.opp b) (D.opp c) = D.trianglePerm a b c := by
  have ro : ∀ d : D.Dart, D.rot (D.opp d) = D.opp (D.rot d) := fun d =>
    Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 + 1 = i + 1 + 2) d.2)
  have oo : ∀ d : D.Dart, D.opp (D.opp d) = d := fun d =>
    Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 + 2 = i) d.2)
  have hx : ∀ {x y : D.Dart}, x.1 ≠ y.1 → x ≠ y := fun h e => h (congrArg Prod.fst e)
  have h31 : ∀ d : D.Dart, D.opp (D.rot d) ≠ D.rot d := fun d e =>
    (by decide : ∀ i : ZMod 4, i + 1 + 2 ≠ i + 1) d.2 (congrArg Prod.snd e)
  have h02 : ∀ d : D.Dart, d ≠ D.opp d := fun d e =>
    (by decide : ∀ i : ZMod 4, i ≠ i + 2) d.2 (congrArg Prod.snd e)
  have n : ∀ {x y z t : D.Dart}, x ≠ y → x ≠ z → x ≠ t → y ≠ z → y ≠ t → z ≠ t →
      Commute (Equiv.swap x y) (Equiv.swap z t) := by
    intro x y z t h1 h2 h3 h4 h5 h6
    exact (Equiv.Perm.disjoint_swap_swap (by simp [h1, h2, h3, h4, h5, h6])).commute
  have c₁ : Commute (Equiv.swap (D.opp (D.rot a)) b) (Equiv.swap (D.rot a) (D.opp b)) :=
    n (hx hab) (h31 a) (hx hab) (hx hab.symm) (h02 b) (hx hab)
  have c₂ : Commute (Equiv.swap (D.opp (D.rot b)) c) (Equiv.swap (D.rot b) (D.opp c)) :=
    n (hx hbc) (h31 b) (hx hbc) (hx hbc.symm) (h02 c) (hx hbc)
  have c₃ : Commute (Equiv.swap (D.opp (D.rot c)) a) (Equiv.swap (D.rot c) (D.opp a)) :=
    n (hx hac.symm) (h31 c) (hx hac.symm) (hx hac) (h02 a) (hx hac.symm)
  unfold trianglePerm
  rw [ro a, ro b, ro c, oo a, oo b, oo c, oo (D.rot a), oo (D.rot b), oo (D.rot c)]
  rw [c₁.eq, mul_assoc _ (Equiv.swap (D.opp (D.rot b)) c), c₂.eq, ← mul_assoc,
    mul_assoc _ (Equiv.swap (D.opp (D.rot c)) a), c₃.eq, ← mul_assoc]

/-- A flipped triangle can be flipped back: when a relabelling of the darts carries the arcs of a
diagram with a strand moved across a triangle to the arcs of a second diagram, the darts across
the three crossings from the old corners are the corners of a triangle of the second diagram, and
moving the strand back across it gives the arcs of the first diagram again, by the inverse
relabelling. -/
theorem flipEdge_symm {D D' : PD} {a b c : D.Dart} (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : ∀ d, D'.edge (relabel e r d) = relabel e r (D.flipEdge a b c d)) :
    D'.edge (D'.rot (relabel e r (D.opp a))) = relabel e r (D.opp b) ∧
      D'.edge (D'.rot (relabel e r (D.opp b))) = relabel e r (D.opp c) ∧
      D'.edge (D'.rot (relabel e r (D.opp c))) = relabel e r (D.opp a) ∧
      ∀ d', D.edge ((relabel e r).symm d') = (relabel e r).symm
        (D'.flipEdge (relabel e r (D.opp a)) (relabel e r (D.opp b)) (relabel e r (D.opp c))
          d') := by
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, inv⟩ := trianglePerm_apply D hab hbc hac
  have sym : ∀ x, (D.trianglePerm a b c).symm x = D.trianglePerm a b c x := fun x => by
    rw [Equiv.symm_apply_eq, inv]
  have fe : ∀ d, D.flipEdge a b c d =
      D.trianglePerm a b c (D.edge (D.trianglePerm a b c d)) := fun d => by
    show D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)) = _
    rw [sym]
  have ro : ∀ d : D.Dart, D.rot (D.opp d) = D.opp (D.rot d) := fun d =>
    Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 + 1 = i + 1 + 2) d.2)
  have eb : D.edge b = D.rot a := by rw [← h₁, D.edge_edge]
  have ec : D.edge c = D.rot b := by rw [← h₂, D.edge_edge]
  have ea : D.edge a = D.rot c := by rw [← h₃, D.edge_edge]
  have s₁ : D.flipEdge a b c (D.rot (D.opp a)) = D.opp b := by
    rw [ro, fe, v₂, eb, v₁]
  have s₂ : D.flipEdge a b c (D.rot (D.opp b)) = D.opp c := by
    rw [ro, fe, v₄, ec, v₃]
  have s₃ : D.flipEdge a b c (D.rot (D.opp c)) = D.opp a := by
    rw [ro, fe, v₆, ea, v₅]
  refine ⟨?_, ?_, ?_, fun d' => ?_⟩
  · rw [rot_relabel, h, s₁]
  · rw [rot_relabel, h, s₂]
  · rw [rot_relabel, h, s₃]
  · have hr' : ∀ x : D'.Dart, (relabel e r).symm (D'.rot x) = D.rot ((relabel e r).symm x) :=
      fun x => by rw [Equiv.symm_apply_eq, ← rot_relabel, Equiv.apply_symm_apply]
    have ho' : ∀ x : D'.Dart, (relabel e r).symm (D'.opp x) = D.opp ((relabel e r).symm x) :=
      fun x => by rw [Equiv.symm_apply_eq, ← opp_relabel, Equiv.apply_symm_apply]
    have hE : ∀ x : D'.Dart, D.flipEdge a b c ((relabel e r).symm x) =
        (relabel e r).symm (D'.edge x) := fun x => by
      rw [Equiv.eq_symm_apply, ← h, Equiv.apply_symm_apply]
    have conj : ∀ x, (relabel e r).symm (D'.trianglePerm (relabel e r (D.opp a))
        (relabel e r (D.opp b)) (relabel e r (D.opp c)) x) =
          D.trianglePerm a b c ((relabel e r).symm x) := by
      intro x
      rw [← trianglePerm_opp D hab hbc hac]
      unfold trianglePerm
      simp only [Equiv.Perm.mul_apply, ← (relabel e r).symm.injective.swap_apply, hr', ho',
        Equiv.symm_apply_apply]
    show D.edge ((relabel e r).symm d') = (relabel e r).symm
      (D'.trianglePerm (relabel e r (D.opp a)) (relabel e r (D.opp b)) (relabel e r (D.opp c))
        (D'.edge ((D'.trianglePerm (relabel e r (D.opp a)) (relabel e r (D.opp b))
          (relabel e r (D.opp c))).symm d')))
    rw [conj, ← hE, fe, inv, ← conj, Equiv.apply_symm_apply]

/-- The strand through a dart and through the dart across the crossing is the same. -/
theorem isOver_opp (D : PD) (d : D.Dart) : D.isOver (D.opp d) = D.isOver d := by
  have h₁ := D.isOver_rot d.1 d.2
  have h₂ := D.isOver_rot d.1 (d.2 + 1)
  rw [h₁, Bool.not_not, add_assoc] at h₂
  exact h₂

/-- A strand moved across a crossing can be moved back: the diagram with the triangle flipped has
a triangle again, whose strands lie in the same three layers, and flipping it gives the first
diagram. -/
theorem flipsTriangle_symm {D D' : PD} (h : FlipsTriangle D D') : FlipsTriangle D' D := by
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hl, hf⟩ := h
  obtain ⟨hloops, e, r, he, ho⟩ := flipsAt_iff.1 hf
  obtain ⟨s₁, s₂, s₃, back⟩ := flipEdge_symm hab hbc hac h₁ h₂ h₃ he
  have ov : ∀ d : D.Dart, D'.isOver (relabel e r (D.opp d)) = D.isOver d := fun d =>
    (ho (D.opp d)).trans (isOver_opp D d)
  refine ⟨relabel e r (D.opp a), relabel e r (D.opp b), relabel e r (D.opp c),
    fun h => hab (e.injective h), fun h => hbc (e.injective h), fun h => hac (e.injective h),
    s₁, s₂, s₃, ?_, hloops.symm, e.symm, fun y => -r (e.symm y), fun y j => ?_, fun y j => ?_⟩
  · rw [ov, ov, ov]
    exact hl
  · have h := back (y, j)
    rw [relabel_symm_apply, relabel_symm_apply] at h
    exact h
  · have h := ho ((relabel e r).symm (y, j))
    rw [Equiv.apply_symm_apply, relabel_symm_apply] at h
    exact h.symm

/-- The third move is the flip of a triangle in one direction: the reverse of a flip is a flip,
so that the two directions in the definition of the move say the same. -/
theorem isOmega3_iff_flipsTriangle {D D' : PD} : D.IsOmega3 D' ↔ FlipsTriangle D D' :=
  ⟨fun h => h.elim id flipsTriangle_symm, Or.inl⟩

/-- No third move applies to the standard diagrams of the trefoils, in either direction: at each
of their faces with three sides every strand passes over the next one, so that the three strands
do not lie in three layers. -/
theorem not_isOmega3_trefoil (D : PD) :
    ¬ trefoilLeft.IsOmega3 D ∧ ¬ D.IsOmega3 trefoilLeft ∧
      ¬ trefoilRight.IsOmega3 D ∧ ¬ D.IsOmega3 trefoilRight :=
  ⟨fun h => not_flipsTriangle_trefoilLeft D (isOmega3_iff_flipsTriangle.mp h),
    fun h => not_flipsTriangle_trefoilLeft D (isOmega3_iff_flipsTriangle.mp (Or.symm h)),
    fun h => not_flipsTriangle_trefoilRight D (isOmega3_iff_flipsTriangle.mp h),
    fun h => not_flipsTriangle_trefoilRight D (isOmega3_iff_flipsTriangle.mp (Or.symm h))⟩

/-- Every Reidemeister move on the standard diagram of the trefoil adds crossings: the diagram
has no curl, at its faces with two sides the strands alternate, and its triangles cannot be
flipped. -/
theorem numCrossings_lt_of_isReidemeisterMove_trefoil {D : PD}
    (h : trefoilLeft.IsReidemeisterMove D) : 3 < D.numCrossings := by
  rcases h with (⟨p, h⟩ | ⟨p, h⟩) | (h | h) | h
  · have := (addsCurl_counts h).1
    have h3 : trefoilLeft.numCrossings = 3 := rfl
    omega
  · obtain ⟨d, hd, -, -⟩ := h
    exfalso
    revert d
    decide
  · have := (addsBigon_counts h).1
    have h3 : trefoilLeft.numCrossings = 3 := rfl
    omega
  · obtain ⟨a, b, -, rfl, hb, hab, -⟩ := h
    exfalso
    revert a
    decide
  · exact absurd h (not_isOmega3_trefoil D).1

/-- Nor does an oriented third move of any form apply to the trefoil, whatever the directions. -/
theorem not_isOrientedReidemeisterMove_trefoil (σ : Bool × Bool × Bool)
    (o : trefoilLeft.Orientation) (Y : Σ D : PD, D.Orientation) :
    ¬ IsOrientedReidemeisterMove (.inr (.inr σ)) ⟨trefoilLeft, o⟩ Y := fun h =>
  (not_isOmega3_trefoil Y.1).1 ((isOmega_of_isOrientedReidemeisterMove _ _).2.2 σ h)

/-- An oriented third move is undone by an oriented third move of the same form: in the diagram
with the strand moved across the crossing the three strands bound a triangle again, in the same
three layers, with the same directions and the same three signs. -/
theorem isOrientedMove_triangle_symm {σ : Bool × Bool × Bool} {X Y : Σ D : PD, D.Orientation}
    (h : IsOrientedMove (.inr (.inr σ)) X Y) : IsOrientedMove (.inr (.inr σ)) Y X := by
  obtain ⟨tm, tb, mb⟩ := σ
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, htm, htb, hmb, hl, e, r, he, ho, hd⟩ := h
  have he' : ∀ d, Y.1.edge (relabel e r d) = relabel e r (X.1.flipEdge a b c d) :=
    fun d => he d.1 d.2
  obtain ⟨s₁, s₂, s₃, back⟩ := flipEdge_symm hab hbc hac h₁ h₂ h₃ he'
  have hd' : ∀ d : X.1.Dart, Y.2.out (relabel e r d) = X.2.out d := fun d => hd d.1 d.2
  have ho' : ∀ d : X.1.Dart, Y.1.isOver (relabel e r d) = X.1.isOver d := fun d => ho d.1 d.2
  have ov : ∀ d : X.1.Dart, Y.1.isOver (relabel e r (X.1.opp d)) = X.1.isOver d := fun d =>
    (ho' (X.1.opp d)).trans (isOver_opp X.1 d)
  have hr : ∀ d : X.1.Dart, Y.1.rot (relabel e r d) = relabel e r (X.1.rot d) :=
    rot_relabel e r
  have sg : ∀ d : X.1.Dart, Y.1.sign Y.2 (e d.1) = X.1.sign X.2 d.1 := fun d => by
    have h := sign_eq_at Y.1 Y.2 (relabel e r d)
    rw [hr, hd', hd', ho'] at h
    exact h.trans (sign_eq_at X.1 X.2 d).symm
  refine ⟨relabel e r (X.1.opp a), relabel e r (X.1.opp b), relabel e r (X.1.opp c),
    fun h => hab (e.injective h), fun h => hbc (e.injective h), fun h => hac (e.injective h),
    s₁, s₂, s₃, (ov a).trans ha, (ov c).trans hc, ?_, ?_, ?_, hl.symm, e.symm,
    fun y => -r (e.symm y), fun y j => ?_, fun y j => ?_, fun c' i => ?_⟩
  · rw [ov b, htm]
    cases X.1.isOver b
    · exact (congrArg (· = 1) (sg c)).to_iff.symm
    · exact (congrArg (· = 1) (sg a)).to_iff.symm
  · rw [ov b, htb]
    cases X.1.isOver b
    · exact (congrArg (· = 1) (sg a)).to_iff.symm
    · exact (congrArg (· = 1) (sg c)).to_iff.symm
  · rw [hmb]
    exact (congrArg (· = 1) (sg b)).to_iff.symm
  · have h := back (y, j)
    rw [relabel_symm_apply, relabel_symm_apply] at h
    exact h
  · have h := ho' ((relabel e r).symm (y, j))
    rw [Equiv.apply_symm_apply, relabel_symm_apply] at h
    exact h.symm
  · have h := hd (e.symm c') (i + -r (e.symm c'))
    rw [Equiv.apply_symm_apply, neg_add_cancel_right] at h
    exact h.symm

/-- For the third move nothing is gained by reading the move in both directions: two oriented
diagrams differ by a third move of a given form exactly if the second is the first with a strand
moved across the triangle of this form, and the components without crossings of the second are
among those of the first, with their directions; there are equally many of them, so that each
direction occurs equally often in the two diagrams. -/
theorem isOrientedReidemeisterMove_triangle_iff {σ : Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} :
    IsOrientedReidemeisterMove (.inr (.inr σ)) X Y ↔
      IsOrientedMove (.inr (.inr σ)) X Y ∧ LoopsAmong Y X :=
  ⟨fun h => h.elim id fun h => ⟨isOrientedMove_triangle_symm h.1,
    h.2.symm_of_loops_eq (le_antisymm (isOrientedMove_triangle_symm h.1).loops_le h.1.loops_le)⟩,
    Or.inl⟩

/-- Of the eight oriented forms of the third move two are starlike and six are braidlike.  In a
move of the form `(tm, tb, mb)` the three sides of the triangle that is flipped run the same way
round the triangle, so that the three strands point alternately into the triangle and out of it,
exactly if the middle strand crosses the top and the bottom strand with one sign and these two
cross each other with the opposite sign: these are the forms `(true, false, true)` and
`(false, true, false)`.  For the other six forms two of the sides run against each other, as for
three strands of a braid. -/
theorem isOrientedReidemeisterMove_starlike_iff {tm tb mb : Bool} {X Y : Σ D : PD, D.Orientation}
    (h : IsOrientedReidemeisterMove (.inr (.inr (tm, tb, mb))) X Y) :
    ∃ a b c : X.1.Dart, X.1.edge (X.1.rot a) = b ∧ X.1.edge (X.1.rot b) = c ∧
      X.1.edge (X.1.rot c) = a ∧ X.1.FlipsAtCarrying a b c Y.1 X.2.out Y.2.out ∧
      ((X.2.out (X.1.rot a) = X.2.out (X.1.rot b) ∧ X.2.out (X.1.rot b) = X.2.out (X.1.rot c)) ↔
        (tm = mb ∧ tb ≠ tm)) := by
  obtain ⟨a, b, c, -, -, -, h₁, h₂, h₃, ha, hc, htm, htb, hmb, hY⟩ :=
    (isOrientedReidemeisterMove_triangle_iff.1 h).1
  refine ⟨a, b, c, h₁, h₂, h₃, hY, ?_⟩
  have key : ∀ p : Bool, (if p then (1 : ℤ) else -1) = 1 ↔ p = true := by decide
  have ea : X.2.out a = !X.2.out (X.1.rot c) := by rw [← h₃]; exact X.2.out_edge _
  have eb : X.2.out b = !X.2.out (X.1.rot a) := by rw [← h₁]; exact X.2.out_edge _
  have ec : X.2.out c = !X.2.out (X.1.rot b) := by rw [← h₂]; exact X.2.out_edge _
  have ra : X.1.isOver (X.1.rot a) = !X.1.isOver a := X.1.isOver_rot a.1 a.2
  have rb : X.1.isOver (X.1.rot b) = !X.1.isOver b := X.1.isOver_rot b.1 b.2
  have rc : X.1.isOver (X.1.rot c) = !X.1.isOver c := X.1.isOver_rot c.1 c.2
  have sa := (congrArg (· = 1) (sign_eq_at X.1 X.2 a)).to_iff.trans (key _)
  have sb := (congrArg (· = 1) (sign_eq_at X.1 X.2 b)).to_iff.trans (key _)
  have sc := (congrArg (· = 1) (sign_eq_at X.1 X.2 c)).to_iff.trans (key _)
  rw [ea, ra, ha] at sa
  rw [eb, rb] at sb
  rw [ec, rc, hc] at sc
  replace hmb := hmb.trans sb
  clear sb ea eb ec ra rb rc ha hc h₁ h₂ h₃ hY h key
  generalize X.2.out (X.1.rot a) = u at *
  generalize X.2.out (X.1.rot b) = v at *
  generalize X.2.out (X.1.rot c) = w at *
  cases hq : X.1.isOver b
  · rw [hq] at htm htb hmb
    replace htm := htm.trans sc
    replace htb := htb.trans sa
    clear sa sc hq
    revert tm tb mb u v w
    decide
  · rw [hq] at htm htb hmb
    replace htm := htm.trans sa
    replace htb := htb.trans sc
    clear sa sc hq
    revert tm tb mb u v w
    decide

/-! ### The labelling is immaterial -/

/-- Cutting a pair out of a pairing does not depend on which of its two points is named first. -/
theorem detach_symm {α : Type*} [DecidableEq α] {e : α → α} (he : Function.Involutive e)
    (hne : ∀ x, e x ≠ x) {a b : α} (hab : a ≠ b) : detach e a b = detach e b a := by
  funext x
  rw [detach_apply he hne hab, detach_apply he hne hab.symm]
  grind

/-- Cutting a pair out of a pairing commutes with a bijection. -/
theorem detach_conj {α β : Type*} [DecidableEq α] [DecidableEq β] (φ : α ≃ β) (e : α → α)
    (a b : α) : detach (φ ∘ e ∘ φ.symm) (φ a) (φ b) = φ ∘ detach e a b ∘ φ.symm := by
  funext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  simp only [detach, Function.comp, Equiv.symm_apply_apply, φ.injective.swap_apply]

/-- Pulling the two strands straight at a crossing does not depend on which of its four darts
carries the label `0`. -/
theorem straighten_rotate {D : PD} {s : D.Dart → D.Dart} (hs : Function.Involutive s)
    (hne : ∀ x, s x ≠ x) (c : D.Crossing) (ρ : ZMod 4) :
    detach (detach s (c, 0 + ρ) (c, 2 + ρ)) (c, 1 + ρ) (c, 3 + ρ) =
      detach (detach s (c, 0) (c, 2)) (c, 1) (c, 3) := by
  have y : ∀ {i j : ZMod 4}, i ≠ j → ((c, i) : D.Dart) ≠ (c, j) :=
    fun hij h' => hij (congrArg Prod.snd h')
  have hs' : ∀ a b, Function.Involutive (detach s a b) := fun a b => swap_conj_involutive hs _ _
  have hne' : ∀ a b x, detach s a b x ≠ x := fun a b x => swap_conj_ne hne _ _ x
  have hρ : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 := by
    revert ρ
    decide
  rcases hρ with rfl | rfl | rfl | rfl
  · rfl
  · show detach (detach s (c, 1) (c, 3)) (c, 2) (c, 0) = _
    rw [detach_symm (hs' _ _) (hne' _ _) (y (by decide)),
      detach_detach_comm hs hne (y (by decide)) (y (by decide)) (y (by decide)) (y (by decide))
        (y (by decide)) (y (by decide))]
  · show detach (detach s (c, 2) (c, 0)) (c, 3) (c, 1) = _
    rw [detach_symm hs hne (a := (c, 2)) (b := (c, 0)) (y (by decide)),
      detach_symm (hs' _ _) (hne' _ _) (y (by decide))]
  · show detach (detach s (c, 3) (c, 1)) (c, 0) (c, 2) = _
    rw [detach_symm hs hne (a := (c, 3)) (b := (c, 1)) (y (by decide)),
      detach_detach_comm hs hne (y (by decide)) (y (by decide)) (y (by decide)) (y (by decide))
        (y (by decide)) (y (by decide))]

/-- A relabelling carries the arcs with strands pulled straight to the arcs with the
corresponding strands pulled straight. -/
theorem straightened_map {D D₁ : PD} {e : D.Crossing ≃ D₁.Crossing} {r : D.Crossing → ZMod 4}
    (h : D.IsIsoVia D₁ e r) (cs : List D.Crossing) :
    D₁.straightened (cs.map e) = h.dartEquiv ∘ D.straightened cs ∘ h.dartEquiv.symm := by
  induction cs with
  | nil =>
    funext y
    obtain ⟨x, rfl⟩ := h.dartEquiv.surjective y
    show D₁.edge (h.dartEquiv x) = h.dartEquiv (D.edge (h.dartEquiv.symm (h.dartEquiv x)))
    rw [Equiv.symm_apply_apply, h.edge_dartEquiv]
  | cons c cs ih =>
    show detach (detach (D₁.straightened (cs.map e)) (e c, 0) (e c, 2)) (e c, 1) (e c, 3) =
      h.dartEquiv ∘ detach (detach (D.straightened cs) (c, 0) (c, 2)) (c, 1) (c, 3) ∘
        h.dartEquiv.symm
    rw [← detach_conj, ← detach_conj, ← ih]
    exact (straighten_rotate ((isStraightening D₁).involutive _)
      ((isStraightening D₁).apply_ne _) (e c) (r c)).symm

/-- A relabelling does not change the number of strands that close up. -/
theorem closedStrands_map {D D₁ : PD} {e : D.Crossing ≃ D₁.Crossing} {r : D.Crossing → ZMod 4}
    (h : D.IsIsoVia D₁ e r) (cs : List D.Crossing) :
    D₁.closedStrands (cs.map e) = D.closedStrands cs := by
  have h₁ := (isStraightening D).numCycles_add cs
  have h₂ := (isStraightening D₁).numCycles_add (cs.map e)
  have c₁ : numCycles (D.oppPerm * D.edgePerm) = numCycles (D₁.oppPerm * D₁.edgePerm) :=
    numCycles_eq_of_conj h.dartEquiv _ _ fun d => by
      change D₁.opp (D₁.edge (h.dartEquiv d)) = h.dartEquiv (D.opp (D.edge d))
      rw [h.edge_dartEquiv, h.opp_dartEquiv]
  have c₂ : numCycles (D.oppPerm * Function.Involutive.toPerm (D.straightened cs)
        ((isStraightening D).involutive cs)) =
      numCycles (D₁.oppPerm * Function.Involutive.toPerm (D₁.straightened (cs.map e))
        ((isStraightening D₁).involutive (cs.map e))) :=
    numCycles_eq_of_conj h.dartEquiv _ _ fun d => by
      change D₁.opp (D₁.straightened (cs.map e) (h.dartEquiv d)) =
        h.dartEquiv (D.opp (D.straightened cs d))
      rw [straightened_map h cs]
      simp only [Function.comp, Equiv.symm_apply_apply]
      rw [h.opp_dartEquiv]
  rw [List.length_map] at h₂
  omega

/-- Erasing is compatible with a relabelling of the larger diagram: the corresponding crossings
are erased, and the relabellings are composed. -/
theorem erasesVia_map {D' D'₁ D : PD} {e : D'.Crossing ≃ D'₁.Crossing}
    {r₀ : D'.Crossing → ZMod 4} (h : D'.IsIsoVia D'₁ e r₀) {cs : List D'.Crossing}
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (hv : D'.ErasesVia cs D f r) :
    D'₁.ErasesVia (cs.map e) D (e ∘ f) fun x => r x + r₀ (f x) := by
  obtain ⟨hl, hf, hcs, hedge, hover⟩ := hv
  have e₁ : ∀ x i, ((e (f x), i + (r x + r₀ (f x))) : D'₁.Dart) = h.dartEquiv (f x, i + r x) :=
    fun x i => Prod.ext rfl (add_assoc _ _ _).symm
  refine ⟨?_, e.injective.comp hf, fun b => ?_, fun x i => ?_, fun x i => ?_⟩
  · rw [closedStrands_map h, ← h.loops_eq]
    exact hl
  · rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩ x hx
      exact (hcs a).1 ha x (e.injective hx)
    · intro hb
      exact ⟨e.symm b, (hcs _).2 fun x hx => hb x (by
        show e (f x) = b
        rw [hx, e.apply_symm_apply]), e.apply_symm_apply b⟩
  · show D'₁.straightened (cs.map e) (e (f x), i + (r x + r₀ (f x))) = _
    rw [straightened_map h cs, e₁]
    simp only [Function.comp, Equiv.symm_apply_apply]
    rw [hedge x i]
    exact Prod.ext rfl (add_assoc _ _ _)
  · show D'₁.isOver (e (f x), i + (r x + r₀ (f x))) = _
    rw [e₁, h.isOver_dartEquiv, hover x i]

/-- Erasing is compatible with a relabelling of the smaller diagram. -/
theorem erasesVia_of_isIsoVia {D' D D₁ : PD} {e : D.Crossing ≃ D₁.Crossing}
    {r₀ : D.Crossing → ZMod 4} (h : D.IsIsoVia D₁ e r₀) {cs : List D'.Crossing}
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (hv : D'.ErasesVia cs D f r) :
    D'.ErasesVia cs D₁ (f ∘ e.symm) fun y => r (e.symm y) - r₀ (e.symm y) := by
  obtain ⟨hl, hf, hcs, hedge, hover⟩ := hv
  refine ⟨?_, hf.comp e.symm.injective, fun b => ?_, fun y i => ?_, fun y i => ?_⟩
  · rw [← h.loops_eq]
    exact hl
  · rw [hcs b]
    constructor
    · intro hb y
      exact hb (e.symm y)
    · intro hb x
      have := hb (e x)
      rwa [Function.comp, e.symm_apply_apply] at this
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hi : ((e x, i) : D₁.Dart) = h.dartEquiv (x, i - r₀ x) :=
      Prod.ext rfl (sub_add_cancel _ _).symm
    have h₁ := hedge x (i - r₀ x)
    show D'.straightened cs (f (e.symm (e x)), i + (r (e.symm (e x)) - r₀ (e.symm (e x)))) = _
    rw [hi, h.edge_dartEquiv]
    simp only [e.symm_apply_apply, IsIsoVia.dartEquiv_apply, Function.comp]
    rw [show i + (r x - r₀ x) = i - r₀ x + r x by ring, h₁]
    exact Prod.ext rfl (by ring)
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hi : ((e x, i) : D₁.Dart) = h.dartEquiv (x, i - r₀ x) :=
      Prod.ext rfl (sub_add_cancel _ _).symm
    show D'.isOver (f (e.symm (e x)), i + (r (e.symm (e x)) - r₀ (e.symm (e x)))) = _
    rw [hi, h.isOver_dartEquiv, ← hover x (i - r₀ x), e.symm_apply_apply]
    exact congrArg D'.isOver (Prod.ext rfl (by ring))

/-- The result of erasing crossings is unique up to a relabelling. -/
theorem iso_of_erasesVia {D' D D₁ : PD} {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} {f₁ : D₁.Crossing → D'.Crossing} {r₁ : D₁.Crossing → ZMod 4}
    (h : D'.ErasesVia cs D f r) (h₁ : D'.ErasesVia cs D₁ f₁ r₁) : D.Iso D₁ := by
  obtain ⟨hl, hf, hcs, hedge, hover⟩ := h
  obtain ⟨hl₁, hf₁, hcs₁, hedge₁, hover₁⟩ := h₁
  have hex : ∀ x : D.Crossing, ∃ y : D₁.Crossing, f₁ y = f x := by
    intro x
    by_contra hcon
    exact (hcs (f x)).1 ((hcs₁ (f x)).2 fun y hy => hcon ⟨y, hy⟩) x rfl
  have hex' : ∀ y : D₁.Crossing, ∃ x : D.Crossing, f x = f₁ y := by
    intro y
    by_contra hcon
    exact (hcs₁ (f₁ y)).1 ((hcs (f₁ y)).2 fun x hx => hcon ⟨x, hx⟩) y rfl
  choose g hg using hex
  choose g' hg' using hex'
  refine (iso_iff D D₁).2 ⟨⟨g, g', fun x => hf ((hg' _).trans (hg x)),
    fun y => hf₁ ((hg _).trans (hg' y))⟩, fun x => r x - r₁ (g x), hl.trans hl₁.symm,
    fun x i => ?_, fun x i => ?_⟩
  · have e1 : ((f₁ (g x), i + (r x - r₁ (g x)) + r₁ (g x)) : D'.Dart) = (f x, i + r x) :=
      Prod.ext (hg x) (by rw [add_assoc, sub_add_cancel])
    have h2 := hedge₁ (g x) (i + (r x - r₁ (g x)))
    rw [e1, hedge x i] at h2
    have h5 : (D₁.edge (g x, i + (r x - r₁ (g x)))).1 = g (D.edge (x, i)).1 :=
      hf₁ ((Prod.mk.inj h2).1.symm.trans (hg _).symm)
    have h4 : (D.edge (x, i)).2 + r (D.edge (x, i)).1 =
        (D₁.edge (g x, i + (r x - r₁ (g x)))).2 + r₁ (g (D.edge (x, i)).1) := by
      rw [← h5]
      exact (Prod.mk.inj h2).2
    refine Prod.ext h5 ?_
    show (D₁.edge (g x, i + (r x - r₁ (g x)))).2 =
      (D.edge (x, i)).2 + (r (D.edge (x, i)).1 - r₁ (g (D.edge (x, i)).1))
    exact (eq_sub_of_add_eq h4.symm).trans (add_sub_assoc _ _ _)
  · have e1 : ((f₁ (g x), i + (r x - r₁ (g x)) + r₁ (g x)) : D'.Dart) = (f x, i + r x) :=
      Prod.ext (hg x) (by rw [add_assoc, sub_add_cancel])
    have h2 := hover₁ (g x) (i + (r x - r₁ (g x)))
    rw [e1, hover x i] at h2
    exact h2.symm

/-- The result of erasing crossings is unique up to a relabelling. -/
theorem iso_of_erases {D' D D₁ : PD} {cs : List D'.Crossing} (h : D'.Erases cs D)
    (h₁ : D'.Erases cs D₁) : D.Iso D₁ := by
  obtain ⟨f, r, h⟩ := h
  obtain ⟨f₁, r₁, h₁⟩ := h₁
  exact iso_of_erasesVia h h₁

/-- Erasing does not depend on the labelling of either diagram. -/
theorem erases_of_iso {D' D'₁ D D₁ : PD} {e : D'.Crossing ≃ D'₁.Crossing}
    {r₀ : D'.Crossing → ZMod 4} (h' : D'.IsIsoVia D'₁ e r₀) (h : D.Iso D₁)
    {cs : List D'.Crossing} (he : D'.Erases cs D) : D'₁.Erases (cs.map e) D₁ := by
  obtain ⟨f, r, hv⟩ := he
  obtain ⟨e₁, r₁, h₁⟩ := (iso_iff _ _).mp h
  exact ⟨_, _, erasesVia_of_isIsoVia h₁ (erasesVia_map h' hv)⟩

/-- Adding a curl does not depend on the labelling of either diagram. -/
theorem addsCurl_of_iso {positive : Bool} {D D₁ D' D'₁ : PD} (h : D.Iso D₁) (h' : D'.Iso D'₁)
    (hc : AddsCurl positive D D') : AddsCurl positive D₁ D'₁ := by
  obtain ⟨d, hd, hov, he⟩ := hc
  obtain ⟨e, r₀, hv⟩ := (iso_iff _ _).mp h'
  refine ⟨hv.dartEquiv d, ?_, ?_, erases_of_iso hv h he⟩
  · rw [hv.edge_dartEquiv, hd, hv.rot_dartEquiv]
  · rw [hv.isOver_dartEquiv, hov]

/-- Adding a bigon does not depend on the labelling of either diagram. -/
theorem addsBigon_of_iso {D D₁ D' D'₁ : PD} (h : D.Iso D₁) (h' : D'.Iso D'₁)
    (hb : AddsBigon D D') : AddsBigon D₁ D'₁ := by
  obtain ⟨a, b, hab, h₁, h₂, hov, he⟩ := hb
  obtain ⟨e, r₀, hv⟩ := (iso_iff _ _).mp h'
  refine ⟨hv.dartEquiv a, hv.dartEquiv b, fun h => hab (e.injective h), ?_, ?_, ?_,
    erases_of_iso hv h he⟩
  · rw [hv.rot_dartEquiv, hv.edge_dartEquiv, h₁]
  · rw [hv.rot_dartEquiv, hv.edge_dartEquiv, h₂]
  · rw [hv.isOver_dartEquiv, hv.isOver_dartEquiv]
    exact hov

/-- Adding two curls does not depend on the labelling of either diagram. -/
theorem addsTwoCurls_of_iso {D D₁ D' D'₁ : PD} (h : D.Iso D₁) (h' : D'.Iso D'₁)
    (hc : AddsTwoCurls D D') : AddsTwoCurls D₁ D'₁ := by
  obtain ⟨d₁, d₂, hd, h₁, h₂, h₃, hov, he⟩ := hc
  obtain ⟨e, r₀, hv⟩ := (iso_iff _ _).mp h'
  refine ⟨hv.dartEquiv d₁, hv.dartEquiv d₂, fun h => hd (e.injective h), ?_, ?_, ?_, ?_,
    erases_of_iso hv h he⟩
  · rw [hv.edge_dartEquiv, h₁, hv.rot_dartEquiv]
  · rw [hv.edge_dartEquiv, h₂, hv.rot_dartEquiv]
  · rw [hv.rot_dartEquiv, hv.opp_dartEquiv, hv.edge_dartEquiv, h₃, hv.opp_dartEquiv]
  · rw [hv.isOver_dartEquiv, hv.isOver_dartEquiv]
    exact hov

/-- A relabelling carries the exchange of passages at a triangle to the exchange at the
corresponding triangle. -/
theorem trianglePerm_dartEquiv {D D₁ : PD} {e : D.Crossing ≃ D₁.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D₁ e r) (a b c x : D.Dart) :
    D₁.trianglePerm (h.dartEquiv a) (h.dartEquiv b) (h.dartEquiv c) (h.dartEquiv x) =
      h.dartEquiv (D.trianglePerm a b c x) := by
  unfold trianglePerm
  simp only [Equiv.Perm.mul_apply, h.rot_dartEquiv, h.opp_dartEquiv,
    h.dartEquiv.injective.swap_apply]

/-- A relabelling of a diagram carries the arcs after a strand is moved across a triangle to the
arcs after the strand is moved across the corresponding triangle. -/
theorem flipEdge_dartEquiv {D D₁ : PD} {e : D.Crossing ≃ D₁.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D₁ e r) (a b c x : D.Dart) :
    D₁.flipEdge (h.dartEquiv a) (h.dartEquiv b) (h.dartEquiv c) (h.dartEquiv x) =
      h.dartEquiv (D.flipEdge a b c x) := by
  have hs : ∀ x, (D₁.trianglePerm (h.dartEquiv a) (h.dartEquiv b) (h.dartEquiv c)).symm
      (h.dartEquiv x) = h.dartEquiv ((D.trianglePerm a b c).symm x) := fun x => by
    rw [Equiv.symm_apply_eq, trianglePerm_dartEquiv, Equiv.apply_symm_apply]
  unfold flipEdge
  rw [hs, h.edge_dartEquiv, trianglePerm_dartEquiv]

/-- A strand moved across a triangle with the directions kept does not depend on the labelling of
either diagram: relabellings of the two diagrams that carry the directions take the move to the
move at the corresponding triangle. -/
theorem flipsAtCarrying_of_isIsoVia {D D₁ D' D'₁ : PD} {e : D.Crossing ≃ D₁.Crossing}
    {r : D.Crossing → ZMod 4} (hv : D.IsIsoVia D₁ e r) {e' : D'.Crossing ≃ D'₁.Crossing}
    {r' : D'.Crossing → ZMod 4} (hv' : D'.IsIsoVia D'₁ e' r') {dir : D.Dart → Bool}
    {dir₁ : D₁.Dart → Bool} {dir' : D'.Dart → Bool} {dir'₁ : D'₁.Dart → Bool}
    (hd : ∀ d, dir₁ (hv.dartEquiv d) = dir d) (hd' : ∀ d, dir'₁ (hv'.dartEquiv d) = dir' d)
    {a b c : D.Dart} (h : D.FlipsAtCarrying a b c D' dir dir') :
    D₁.FlipsAtCarrying (hv.dartEquiv a) (hv.dartEquiv b) (hv.dartEquiv c) D'₁ dir₁ dir'₁ := by
  obtain ⟨hloops, ε, ρ, he, ho, hdir⟩ := flipsAtCarrying_iff.1 h
  have key : ∀ d : D₁.Dart,
      relabel (e.symm.trans (ε.trans e'))
        (fun y => -r (e.symm y) + (ρ (e.symm y) + r' (ε (e.symm y)))) d =
      hv'.dartEquiv (relabel ε ρ (hv.dartEquiv.symm d)) := fun d =>
    Prod.ext rfl (by
      show d.2 + (-r (e.symm d.1) + (ρ (e.symm d.1) + r' (ε (e.symm d.1)))) =
        d.2 - r (e.symm d.1) + ρ (e.symm d.1) + r' (ε (e.symm d.1))
      ring)
  refine flipsAtCarrying_iff.2 ⟨hv.1.symm.trans (hloops.trans hv'.1),
    e.symm.trans (ε.trans e'), fun y => -r (e.symm y) + (ρ (e.symm y) + r' (ε (e.symm y))),
    fun d => ?_, fun d => ?_, fun d => ?_⟩
  · have hflip : D.flipEdge a b c (hv.dartEquiv.symm d) = hv.dartEquiv.symm
        (D₁.flipEdge (hv.dartEquiv a) (hv.dartEquiv b) (hv.dartEquiv c) d) := by
      rw [Equiv.eq_symm_apply, ← flipEdge_dartEquiv, Equiv.apply_symm_apply]
    rw [key, key, hv'.edge_dartEquiv, he, hflip]
  · have h := hv.isOver_dartEquiv (hv.dartEquiv.symm d)
    rw [Equiv.apply_symm_apply] at h
    rw [key, hv'.isOver_dartEquiv, ho, h]
  · have h := hd (hv.dartEquiv.symm d)
    rw [Equiv.apply_symm_apply] at h
    rw [key, hd', hdir, h]

/-- Moving a strand across a crossing does not depend on the labelling of either diagram. -/
theorem flipsTriangle_of_iso {D D₁ D' D'₁ : PD} (h : D.Iso D₁) (h' : D'.Iso D'₁)
    (hf : FlipsTriangle D D') : FlipsTriangle D₁ D'₁ := by
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hl, hf⟩ := hf
  obtain ⟨e, r, hv⟩ := (iso_iff _ _).mp h
  obtain ⟨e', r', hv'⟩ := (iso_iff _ _).mp h'
  refine ⟨hv.dartEquiv a, hv.dartEquiv b, hv.dartEquiv c, fun h => hab (e.injective h),
    fun h => hbc (e.injective h), fun h => hac (e.injective h), ?_, ?_, ?_, ?_,
    (flipsAtCarrying_const_iff _ _ _ _ _ true).1 (flipsAtCarrying_of_isIsoVia hv hv'
      (fun _ => rfl) (fun _ => rfl) ((flipsAtCarrying_const_iff _ _ _ _ _ true).2 hf))⟩
  · rw [hv.rot_dartEquiv, hv.edge_dartEquiv, h₁]
  · rw [hv.rot_dartEquiv, hv.edge_dartEquiv, h₂]
  · rw [hv.rot_dartEquiv, hv.edge_dartEquiv, h₃]
  · rw [hv.isOver_dartEquiv, hv.isOver_dartEquiv, hv.isOver_dartEquiv]
    exact hl

/-- The diagram with a strand moved across a given triangle is determined up to a relabelling. -/
theorem iso_of_flipsAt {D D' D'' : PD} {a b c : D.Dart} (h : D.FlipsAt a b c D')
    (h' : D.FlipsAt a b c D'') : D'.Iso D'' := by
  obtain ⟨hl, e, r, he, ho⟩ := flipsAt_iff.1 h
  obtain ⟨hl', e', r', he', ho'⟩ := flipsAt_iff.1 h'
  have key : ∀ d : D'.Dart,
      relabel (e.symm.trans e') (fun y => -r (e.symm y) + r' (e.symm y)) d =
        relabel e' r' ((relabel e r).symm d) := fun d =>
    Prod.ext rfl (by
      show d.2 + (-r (e.symm d.1) + r' (e.symm d.1)) = d.2 - r (e.symm d.1) + r' (e.symm d.1)
      ring)
  refine ⟨hl.symm.trans hl', e.symm.trans e', fun y => -r (e.symm y) + r' (e.symm y),
    fun y j => ?_, fun y j => ?_⟩
  · have hE : D.flipEdge a b c ((relabel e r).symm (y, j)) =
        (relabel e r).symm (D'.edge (y, j)) := by
      rw [Equiv.eq_symm_apply, ← he, Equiv.apply_symm_apply]
    exact (congrArg D''.edge (key (y, j))).trans
      ((he' _).trans ((congrArg (relabel e' r') hE).trans (key _).symm))
  · have h1 := ho ((relabel e r).symm (y, j))
    rw [Equiv.apply_symm_apply] at h1
    exact (congrArg D''.isOver (key (y, j))).trans ((ho' _).trans h1.symm)

/-- Whether a diagram is another one with a curl added does not depend on the labelling of the
crossings and of the darts of the two diagrams, and the diagram with the curl at a given crossing
removed is unique up to a relabelling. -/
theorem addsCurl_iff_of_iso {positive : Bool} {D D₁ D' D'₁ : PD} (h : D.Iso D₁)
    (h' : D'.Iso D'₁) :
    (AddsCurl positive D D' ↔ AddsCurl positive D₁ D'₁) ∧
      ∀ (c : D'.Crossing) (D₂ : PD), D'.Erases [c] D → D'.Erases [c] D₂ → D.Iso D₂ :=
  ⟨⟨addsCurl_of_iso h h', addsCurl_of_iso h.symm h'.symm⟩, fun _ _ => iso_of_erases⟩

/-- The first move does not depend on the labelling of the crossings and of the darts. -/
theorem isOmega1_iff_of_iso {D D₁ D' D'₁ : PD} (h : D.Iso D₁) (h' : D'.Iso D'₁) :
    D.IsOmega1 D' ↔ D₁.IsOmega1 D'₁ := by
  have key : ∀ {E E₁ E' E'₁ : PD}, E.Iso E₁ → E'.Iso E'₁ → E.IsOmega1 E' → E₁.IsOmega1 E'₁ := by
    intro E E₁ E' E'₁ h h' hm
    rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact Or.inl ⟨p, addsCurl_of_iso h h' hp⟩
    · exact Or.inr ⟨p, addsCurl_of_iso h' h hp⟩
  exact ⟨key h h', key h.symm h'.symm⟩

/-- The second move does not depend on the labelling of the crossings and of the darts, and the
diagram with the two crossings of a given bigon removed is unique up to a relabelling. -/
theorem isOmega2_iff_of_iso {D D₁ D' D'₁ : PD} (h : D.Iso D₁) (h' : D'.Iso D'₁) :
    (D.IsOmega2 D' ↔ D₁.IsOmega2 D'₁) ∧
      ∀ (c₁ c₂ : D'.Crossing) (D₂ : PD), D'.Erases [c₁, c₂] D → D'.Erases [c₁, c₂] D₂ →
        D.Iso D₂ := by
  have key : ∀ {E E₁ E' E'₁ : PD}, E.Iso E₁ → E'.Iso E'₁ → E.IsOmega2 E' → E₁.IsOmega2 E'₁ :=
    fun h h' hm => ⟨hm.1.imp (addsBigon_of_iso h h') (addsBigon_of_iso h' h), sameGenus _ _⟩
  exact ⟨⟨key h h', key h.symm h'.symm⟩, fun _ _ _ => iso_of_erases⟩

/-- The third move does not depend on the labelling of the crossings and of the darts. -/
theorem isOmega3_iff_of_iso {D D₁ D' D'₁ : PD} (h : D.Iso D₁) (h' : D'.Iso D'₁) :
    D.IsOmega3 D' ↔ D₁.IsOmega3 D'₁ :=
  ⟨fun hm => hm.imp (flipsTriangle_of_iso h h') (flipsTriangle_of_iso h' h),
    fun hm => hm.imp (flipsTriangle_of_iso h.symm h'.symm) (flipsTriangle_of_iso h'.symm h.symm)⟩

/-- The framed first move does not depend on the labelling of the crossings and of the darts. -/
theorem isFOmega1_iff_of_iso {D D₁ D' D'₁ : PD} (h : D.Iso D₁) (h' : D'.Iso D'₁) :
    D.IsFOmega1 D' ↔ D₁.IsFOmega1 D'₁ :=
  ⟨fun hm => hm.imp (addsTwoCurls_of_iso h h') (addsTwoCurls_of_iso h' h),
    fun hm => hm.imp (addsTwoCurls_of_iso h.symm h'.symm) (addsTwoCurls_of_iso h'.symm h.symm)⟩

/-- The labelling of the crossings and of their darts is immaterial: two diagrams differ by a
Reidemeister move exactly if relabelled copies of them do. -/
theorem isReidemeisterMove_iff_of_iso {D D₁ D' D'₁ : PD} (h : D.Iso D₁) (h' : D'.Iso D'₁) :
    D.IsReidemeisterMove D' ↔ D₁.IsReidemeisterMove D'₁ := by
  unfold IsReidemeisterMove
  rw [isOmega1_iff_of_iso h h', (isOmega2_iff_of_iso h h').1, isOmega3_iff_of_iso h h']

/-- A relabelling that carries directions can be inverted. -/
theorem isoCarrying_symm {D D' : PD} {dir : D.Dart → Bool} {dir' : D'.Dart → Bool}
    (h : IsoCarrying D D' dir dir') : IsoCarrying D' D dir' dir := by
  obtain ⟨hl, e, r, he, ho, hd⟩ := h
  have hv : D.IsIsoVia D' e r := ⟨hl, he, ho⟩
  refine ⟨hv.symm.1, e.symm, _, hv.symm.2.1, hv.symm.2.2, fun c' i => ?_⟩
  have h := hd (e.symm c') (i + -r (e.symm c'))
  rw [Equiv.apply_symm_apply, neg_add_cancel_right] at h
  exact h.symm

/-- Relabellings that carry directions can be composed. -/
theorem isoCarrying_trans {D D' D'' : PD} {dir : D.Dart → Bool} {dir' : D'.Dart → Bool}
    {dir'' : D''.Dart → Bool} (h : IsoCarrying D D' dir dir')
    (h' : IsoCarrying D' D'' dir' dir'') : IsoCarrying D D'' dir dir'' := by
  obtain ⟨hl, e, r, he, ho, hd⟩ := h
  obtain ⟨hl', e', r', he', ho', hd'⟩ := h'
  have hv : D.IsIsoVia D' e r := ⟨hl, he, ho⟩
  have hv' : D'.IsIsoVia D'' e' r' := ⟨hl', he', ho'⟩
  refine ⟨(hv.trans hv').1, e.trans e', _, (hv.trans hv').2.1, (hv.trans hv').2.2,
    fun c i => ?_⟩
  have h := hd' (e c) (i + r c)
  rw [hd c i, add_assoc] at h
  exact h

/-- A relabelling that carries directions keeps the local writhes of the crossings. -/
theorem sign_of_isIsoVia {D D₁ : PD} {e : D.Crossing ≃ D₁.Crossing} {r : D.Crossing → ZMod 4}
    (h : D.IsIsoVia D₁ e r) (o : D.Orientation) (o₁ : D₁.Orientation)
    (hd : ∀ d, o₁.out (h.dartEquiv d) = o.out d) (d : D.Dart) :
    D₁.sign o₁ (h.dartEquiv d).1 = D.sign o d.1 := by
  rw [sign_eq_at D₁ o₁ (h.dartEquiv d), sign_eq_at D o d, h.rot_dartEquiv, hd, hd,
    h.isOver_dartEquiv]

/-- Erasing while carrying directions does not depend on the labelling of either diagram. -/
theorem erasesCarrying_of_isoCarrying {D' D'₁ D D₁ : PD} {e : D'.Crossing ≃ D'₁.Crossing}
    {r₀ : D'.Crossing → ZMod 4} (h' : D'.IsIsoVia D'₁ e r₀) {dir' : D'.Dart → Bool}
    {dir'₁ : D'₁.Dart → Bool} (hd' : ∀ d, dir'₁ (h'.dartEquiv d) = dir' d)
    {dir : D.Dart → Bool} {dir₁ : D₁.Dart → Bool} (h : IsoCarrying D D₁ dir dir₁)
    {cs : List D'.Crossing} (he : D'.ErasesCarrying cs D dir' dir) :
    D'₁.ErasesCarrying (cs.map e) D₁ dir'₁ dir₁ := by
  obtain ⟨f, r, hv, hdir⟩ := he
  obtain ⟨hl, e₁, r₁, he₁, ho₁, hd₁⟩ := h
  have h₁ : D.IsIsoVia D₁ e₁ r₁ := ⟨hl, he₁, ho₁⟩
  refine ⟨_, _, erasesVia_of_isIsoVia h₁ (erasesVia_map h' hv), fun y i => ?_⟩
  obtain ⟨x, rfl⟩ := e₁.surjective y
  have k₁ := hd₁ x (i - r₁ x)
  rw [sub_add_cancel] at k₁
  have k₂ := hdir x (i - r₁ x)
  have k₃ := hd' (f x, i - r₁ x + r x)
  rw [k₁, ← k₂, ← k₃]
  show dir'₁ (e (f (e₁.symm (e₁ x))), i + (r (e₁.symm (e₁ x)) + r₀ (f (e₁.symm (e₁ x))) -
    r₁ (e₁.symm (e₁ x)))) = dir'₁ (e (f x), i - r₁ x + r x + r₀ (f x))
  rw [e₁.symm_apply_apply]
  exact congrArg dir'₁ (Prod.ext rfl (by ring))

/-- The oriented forms of the moves do not depend on the labelling of the crossings and of the
darts: two oriented diagrams differ by an oriented move of a given form exactly if copies of them
relabelled with their directions do. -/
theorem isOrientedMove_iff_of_isoCarrying {σ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    {X X₁ Y Y₁ : Σ D : PD, D.Orientation} (h : IsoCarrying X.1 X₁.1 X.2.out X₁.2.out)
    (h' : IsoCarrying Y.1 Y₁.1 Y.2.out Y₁.2.out) :
    IsOrientedMove σ X Y ↔ IsOrientedMove σ X₁ Y₁ := by
  have key : ∀ {σ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
      {X X₁ Y Y₁ : Σ D : PD, D.Orientation}, IsoCarrying X.1 X₁.1 X.2.out X₁.2.out →
      IsoCarrying Y.1 Y₁.1 Y.2.out Y₁.2.out → IsOrientedMove σ X Y → IsOrientedMove σ X₁ Y₁ := by
    intro σ X X₁ Y Y₁ h h' hm
    obtain ⟨hl', e', r', he', ho', hd'⟩ := id h'
    have hv' : Y.1.IsIsoVia Y₁.1 e' r' := ⟨hl', he', ho'⟩
    have hdY : ∀ d, Y₁.2.out (hv'.dartEquiv d) = Y.2.out d := fun d => hd' d.1 d.2
    obtain ⟨hl, e, r, he, ho, hd⟩ := id h
    have hv : X.1.IsIsoVia X₁.1 e r := ⟨hl, he, ho⟩
    have hdX : ∀ d, X₁.2.out (hv.dartEquiv d) = X.2.out d := fun d => hd d.1 d.2
    rcases σ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
    · obtain ⟨d, hd, hc, hf, hE⟩ := hm
      refine ⟨hv'.dartEquiv d, ?_, ?_, ?_, erasesCarrying_of_isoCarrying hv' hdY h hE⟩
      · rw [hv'.edge_dartEquiv, hd, hv'.rot_dartEquiv]
      · rw [hdY, hc]
      · rw [hdY, hv'.rot_dartEquiv, ← hf]
        cases Y.2.out d
        · exact hv'.isOver_dartEquiv _
        · exact hv'.isOver_dartEquiv _
    · obtain ⟨⟨a, b, hab, h₁, h₂, ha, hb, hp, hfp, hE⟩, -⟩ := hm
      refine ⟨⟨hv'.dartEquiv a, hv'.dartEquiv b, fun h => hab (e'.injective h), ?_, ?_, ?_, ?_,
        ?_, ?_, erasesCarrying_of_isoCarrying hv' hdY h hE⟩, sameGenus _ _⟩
      · rw [hv'.rot_dartEquiv, hv'.edge_dartEquiv, h₁]
      · rw [hv'.rot_dartEquiv, hv'.edge_dartEquiv, h₂]
      · rw [hv'.isOver_dartEquiv, ha]
      · rw [hv'.isOver_dartEquiv, hb]
      · rw [hdY, hdY]
        exact hp
      · rw [hfp, hdY]
        cases Y.2.out a
        · exact (congrArg (· = 1) (sign_of_isIsoVia hv' Y.2 Y₁.2 hdY b)).to_iff.symm
        · exact (congrArg (· = 1) (sign_of_isIsoVia hv' Y.2 Y₁.2 hdY a)).to_iff.symm
    · obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, htm, htb, hmb, hI⟩ := hm
      refine ⟨hv.dartEquiv a, hv.dartEquiv b, hv.dartEquiv c, fun h => hab (e.injective h),
        fun h => hbc (e.injective h), fun h => hac (e.injective h), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, flipsAtCarrying_of_isIsoVia hv hv' hdX hdY hI⟩
      · rw [hv.rot_dartEquiv, hv.edge_dartEquiv, h₁]
      · rw [hv.rot_dartEquiv, hv.edge_dartEquiv, h₂]
      · rw [hv.rot_dartEquiv, hv.edge_dartEquiv, h₃]
      · rw [hv.isOver_dartEquiv, ha]
      · rw [hv.isOver_dartEquiv, hc]
      · rw [htm, hv.isOver_dartEquiv]
        cases X.1.isOver b
        · exact (congrArg (· = 1) (sign_of_isIsoVia hv X.2 X₁.2 hdX c)).to_iff.symm
        · exact (congrArg (· = 1) (sign_of_isIsoVia hv X.2 X₁.2 hdX a)).to_iff.symm
      · rw [htb, hv.isOver_dartEquiv]
        cases X.1.isOver b
        · exact (congrArg (· = 1) (sign_of_isIsoVia hv X.2 X₁.2 hdX a)).to_iff.symm
        · exact (congrArg (· = 1) (sign_of_isIsoVia hv X.2 X₁.2 hdX c)).to_iff.symm
      · rw [hmb]
        exact (congrArg (· = 1) (sign_of_isIsoVia hv X.2 X₁.2 hdX b)).to_iff.symm
  exact ⟨key h h', key (isoCarrying_symm h) (isoCarrying_symm h')⟩

/-- Whether two oriented diagrams differ by a move of a given oriented form does not depend on
the labelling of the crossings and of the darts: it is the same for two relabelled diagrams in
which the components without crossings have the directions that they had. -/
theorem isOrientedReidemeisterMove_iff_of_isoCarrying
    {σ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} {X X₁ Y Y₁ : Σ D : PD, D.Orientation}
    (h : IsoCarrying X.1 X₁.1 X.2.out X₁.2.out) (h' : IsoCarrying Y.1 Y₁.1 Y.2.out Y₁.2.out)
    (hl : LoopsAmong X X₁) (hl' : LoopsAmong Y Y₁) :
    IsOrientedReidemeisterMove σ X Y ↔ IsOrientedReidemeisterMove σ X₁ Y₁ := by
  have hr : LoopsAmong X₁ X := hl.symm_of_loops_eq h.1.symm
  have hr' : LoopsAmong Y₁ Y := hl'.symm_of_loops_eq h'.1.symm
  exact or_congr
    (and_congr (isOrientedMove_iff_of_isoCarrying h h')
      ⟨fun k => (hr'.trans k).trans hl, fun k => (hl'.trans k).trans hr⟩)
    (and_congr (isOrientedMove_iff_of_isoCarrying h' h)
      ⟨fun k => (hr.trans k).trans hl', fun k => (hl.trans k).trans hr'⟩)

/-! ### The kind of a move, and moves on the diagrams with two crossings -/

/-- The kind of a Reidemeister move is read off the numbers of crossings: a move to a diagram
with one crossing more is a first move, with two crossings more a second move, and with equally
many crossings a third move. -/
theorem isReidemeisterMove_iff_of_numCrossings (D D' : PD) :
    (D'.numCrossings = D.numCrossings + 1 → (D.IsReidemeisterMove D' ↔ D.IsOmega1 D')) ∧
      (D'.numCrossings = D.numCrossings + 2 → (D.IsReidemeisterMove D' ↔ D.IsOmega2 D')) ∧
      (D'.numCrossings = D.numCrossings → (D.IsReidemeisterMove D' ↔ D.IsOmega3 D')) := by
  refine ⟨fun hn => ⟨?_, Or.inl⟩, fun hn => ⟨?_, fun h => Or.inr (Or.inl h)⟩,
    fun hn => ⟨?_, fun h => Or.inr (Or.inr h)⟩⟩
  · rintro (h | h | h)
    · exact h
    · have := (isOmega2_counts h).2
      omega
    · have := (isOmega3_counts h).2
      omega
  · rintro (h | h | h)
    · have := (isOmega1_counts h).2
      omega
    · exact h
    · have := (isOmega3_counts h).2
      omega
  · rintro (h | h | h)
    · have := (isOmega1_counts h).2
      omega
    · have := (isOmega2_counts h).2
      omega
    · exact h

/-- The two round circles are one move away from the diagram in which one circle lies across the
other, but not from the Hopf link diagram, which has the same arcs and differs only in the over
strand at one crossing. -/
theorem isReidemeisterMove_unlink_two :
    (unlink 2).IsReidemeisterMove splitPair ∧ ¬ (unlink 2).IsReidemeisterMove hopf := by
  decide

/-- The diagram with two opposite curls on a circle is one move away from each of the two
diagrams with one curl, as these are from the round circle: the framed first move from the round
circle to it is a sequence of two first moves. -/
theorem isReidemeisterMove_twoCrossingUnknot :
    kink.IsReidemeisterMove twoCrossingUnknot ∧ kinkNeg.IsReidemeisterMove twoCrossingUnknot ∧
      unknot.IsReidemeisterMove kink ∧ unknot.IsReidemeisterMove kinkNeg := by
  decide

/-- Every Reidemeister move on the Hopf link diagram adds crossings: the diagram has no curl,
at its two faces with two sides the strands alternate, and a third move needs three
crossings. -/
theorem numCrossings_lt_of_isReidemeisterMove_hopf {D : PD} (h : hopf.IsReidemeisterMove D) :
    2 < D.numCrossings := by
  have h2 : hopf.numCrossings = 2 := rfl
  have three : ∀ {X Y : PD}, FlipsTriangle X Y → 3 ≤ X.numCrossings := by
    rintro X Y ⟨a, b, c, hab, hbc, hac, -⟩
    have ha := a.1.2
    have hb := b.1.2
    have hc := c.1.2
    have h1 := Fin.val_ne_of_ne hab
    have h2 := Fin.val_ne_of_ne hbc
    have h3 := Fin.val_ne_of_ne hac
    omega
  rcases h with (⟨p, h⟩ | ⟨p, h⟩) | (h | h) | h | h
  · have := (addsCurl_counts h).1
    omega
  · obtain ⟨d, hd, -, -⟩ := h
    exfalso
    revert d
    decide
  · have := (addsBigon_counts h).1
    omega
  · obtain ⟨a, b, -, rfl, hb, hab, -⟩ := h
    exfalso
    revert a
    decide
  · have := three h
    omega
  · have := three h
    have := (flipsTriangle_counts h).1
    omega

/-! ### Reversing a circle without crossings -/

/-- The positive one-crossing diagram beside `n` circles without crossings: the figure eight
with the directions `kinkOut`, so that the loop through the darts `0` and `1` is passed
counterclockwise and the loop through the darts `2` and `3` clockwise, and the circles with the
directions `dir`. -/
def kinkBeside (n : ℕ) (dir : Fin n → Bool) : Σ D : PD, D.Orientation :=
  ⟨⟨1, kinkEdge, kinkEdge_edge, kinkEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, n⟩,
    ⟨kinkOut, (by decide : ∀ d, kinkOut (kinkEdge d) = !kinkOut d),
      (by decide : ∀ d : Fin 1 × ZMod 4, kinkOut (d.1, d.2 + 2) = !kinkOut d), dir⟩⟩

/-- Pulling the strand straight through the crossing of the figure eight closes it up, whatever
circles lie beside it. -/
theorem closedStrands_kinkBeside (n : ℕ) (dir : Fin n → Bool) :
    (kinkBeside n dir).1.closedStrands [(0 : Fin 1)] = 1 :=
  closedStrands_kink

/-- The figure eight beside `n` circles is the diagram of `n + 1` circles with a curl added to
one of them, at either of its two loops: the one passed counterclockwise, which the strand enters
along the under strand, or the one passed clockwise, which it enters along the over strand. -/
theorem addsOrientedCurl_kinkBeside (n : ℕ) (dir : Fin n → Bool) (dir' : Fin (n + 1) → Bool)
    (ccw : Bool) :
    AddsOrientedCurl ccw (!ccw) ⟨unlink (n + 1), unlinkOrientation (n + 1) dir'⟩
      (kinkBeside n dir) := by
  refine ⟨((0 : Fin 1), if ccw then 0 else 2), ?_, ?_, ?_, fun x => x.elim0, fun x => x.elim0,
    ⟨?_, fun x => x.elim0, ?_, fun x => x.elim0, fun x => x.elim0⟩, fun x => x.elim0⟩
  · show kinkEdge ((0 : Fin 1), if ccw then 0 else 2) = ((0 : Fin 1), (if ccw then 0 else 2) + 1)
    revert ccw; decide
  · show kinkOut ((0 : Fin 1), if ccw then 0 else 2) = ccw
    revert ccw; decide
  · show PD.overOfOdd (fun _ : Fin 1 => true)
      (if kinkOut ((0 : Fin 1), if ccw then 0 else 2) then ((0 : Fin 1), if ccw then 0 else 2)
        else ((0 : Fin 1), (if ccw then 0 else 2) + 1)) = !ccw
    revert ccw; decide
  · show n + 1 = n + (kinkBeside n dir).1.closedStrands [(0 : Fin 1)]
    rw [closedStrands_kinkBeside]
  · intro b
    have hb : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hb
    exact ⟨fun _ x => x.elim0, fun _ => List.mem_singleton_self _⟩

/-- Reversing the round circle is the composite of two first moves through the one-crossing
diagram, which has no component without crossings: a curl is added to the circle, which becomes
a figure eight, and then the other loop of the figure eight, the old circle, is removed as a
curl.  The two loops are passed in opposite senses, so the two moves have the oriented forms
`(ccw, !ccw)` and `(!ccw, ccw)`, whichever loop is added.  So the direction of the circle to
which a curl is added is not kept by moves; the circles away from a move keep theirs
(`not_isOrientedReidemeisterMove_reverse_bystander`). -/
theorem isOrientedReidemeisterMove_reverse_circle :
    ∀ ccw, IsOrientedReidemeisterMove (.inl (ccw, !ccw)) (unknotOriented true) kinkOriented ∧
      IsOrientedReidemeisterMove (.inl (!ccw, ccw)) kinkOriented (unknotOriented false) := by
  decide

/-- The same beside any number of other circles, which keep their directions in both moves: in
the crossingless diagram of `n + 1` circles with the directions `dir`, the circle `i` is reversed
by two first moves through the figure eight beside the `n` other circles. -/
theorem isOrientedReidemeisterMove_reverse_circle_unlink (n : ℕ) (dir : Fin (n + 1) → Bool)
    (i : Fin (n + 1)) (ccw : Bool) :
    IsOrientedReidemeisterMove (.inl (ccw, !ccw))
        ⟨unlink (n + 1), unlinkOrientation (n + 1) dir⟩
        (kinkBeside n fun j => dir (i.succAbove j)) ∧
      IsOrientedReidemeisterMove (.inl (!ccw, ccw)) (kinkBeside n fun j => dir (i.succAbove j))
        ⟨unlink (n + 1), unlinkOrientation (n + 1) (Function.update dir i (!dir i))⟩ :=
  ⟨Or.inl ⟨addsOrientedCurl_kinkBeside n _ dir ccw,
      loopsAmong_of_injective (Y := kinkBeside n fun j => dir (i.succAbove j))
        (X := ⟨unlink (n + 1), unlinkOrientation (n + 1) dir⟩) i.succAbove
        Fin.succAbove_right_injective fun _ => rfl⟩,
    Or.inr ⟨by
      have h := addsOrientedCurl_kinkBeside n (fun j => dir (i.succAbove j))
        (Function.update dir i (!dir i)) (!ccw)
      rw [Bool.not_not] at h
      exact h,
      loopsAmong_of_injective (Y := kinkBeside n fun j => dir (i.succAbove j))
        (X := ⟨unlink (n + 1), unlinkOrientation (n + 1) (Function.update dir i (!dir i))⟩)
        i.succAbove Fin.succAbove_right_injective
        fun j => Function.update_of_ne (Fin.succAbove_ne i j) _ _⟩⟩

/-- Two diagrams that differ by a curl and by the direction of a circle away from the curl are
related by three first moves, in each of which every circle away from the move keeps its
direction: from two circles with the directions `true`, `true`, the second circle is reversed
through the figure eight beside the first, and then a curl is added to the first circle, which
gives the figure eight beside a circle with the direction `false`. -/
theorem isOrientedReidemeisterMove_reverse_bystander :
    IsOrientedReidemeisterMove (.inl (true, false))
        ⟨unlink 2, unlinkOrientation 2 ![true, true]⟩ (kinkBeside 1 fun _ => true) ∧
      IsOrientedReidemeisterMove (.inl (false, true)) (kinkBeside 1 fun _ => true)
        ⟨unlink 2, unlinkOrientation 2 ![true, false]⟩ ∧
      IsOrientedReidemeisterMove (.inl (true, false))
        ⟨unlink 2, unlinkOrientation 2 ![true, false]⟩ (kinkBeside 1 fun _ => false) := by
  decide

/-- A move keeps the direction of a circle away from it.  The two circles with the directions
`true`, `true` and the figure eight beside a circle with the direction `false` differ by no
oriented move of any form, although their codes with the directions at the crossings differ by a
curl in the two forms of the first move: the circle beside the figure eight would be one of the
two circles reversed.  With the direction `true` on that circle the two diagrams do differ by the
first move, in these two forms. -/
theorem not_isOrientedReidemeisterMove_reverse_bystander :
    (∀ τ, ¬ IsOrientedReidemeisterMove τ ⟨unlink 2, unlinkOrientation 2 ![true, true]⟩
        (kinkBeside 1 fun _ => false)) ∧
      (∀ τ, IsOrientedMove τ ⟨unlink 2, unlinkOrientation 2 ![true, true]⟩
        (kinkBeside 1 fun _ => false) ↔ τ = .inl (true, false) ∨ τ = .inl (false, true)) ∧
      ∀ τ, IsOrientedReidemeisterMove τ ⟨unlink 2, unlinkOrientation 2 ![true, true]⟩
        (kinkBeside 1 fun _ => true) ↔ τ = .inl (true, false) ∨ τ = .inl (false, true) :=
  ⟨by decide, by decide, by decide⟩

/-- A relabelling alone may reverse components without crossings, which `IsoCarrying` does not
compare; an oriented move does not: the two circles with the directions `true`, `false` and the
two circles with the directions `true`, `true` are relabellings of each other, and only the first
pair differs by a first move from the figure eight beside a circle with the direction `false`. -/
theorem isOrientedReidemeisterMove_not_iff_of_isoCarrying :
    IsoCarrying (unlink 2) (unlink 2) (unlinkOrientation 2 ![true, false]).out
        (unlinkOrientation 2 ![true, true]).out ∧
      IsOrientedReidemeisterMove (.inl (true, false))
        ⟨unlink 2, unlinkOrientation 2 ![true, false]⟩ (kinkBeside 1 fun _ => false) ∧
      ¬ IsOrientedReidemeisterMove (.inl (true, false))
        ⟨unlink 2, unlinkOrientation 2 ![true, true]⟩ (kinkBeside 1 fun _ => false) := by
  decide

/-- When a curl is added to one of two circles, the circle that is left has the direction of one
of the two: either of them may be the one that carries the curl. -/
theorem isOrientedReidemeisterMove_kinkBeside_iff :
    ∀ b b' c : Bool, IsOrientedReidemeisterMove (.inl (true, false))
        ⟨unlink 2, unlinkOrientation 2 ![b, b']⟩ (kinkBeside 1 fun _ => c) ↔ c = b ∨ c = b' := by
  decide

/-- The components without crossings of one oriented diagram are among those of another, with
their directions, exactly if they can be matched with different components without crossings of
the other diagram that have the same directions. -/
theorem loopsAmong_iff_exists_matching {X Y : Σ D : PD, D.Orientation} :
    LoopsAmong Y X ↔ ∃ g : Fin Y.1.loops → Fin X.1.loops,
      Function.Injective g ∧ ∀ j, X.2.loopDir (g j) = Y.2.loopDir j :=
  loopsAmong_iff_exists_injective

/-- In an oriented move the diagram with fewer components without crossings has them among those
of the other diagram, with their directions; so every such component of the one keeps its
direction in the other. -/
theorem exists_matching_of_isOrientedReidemeisterMove
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} {X Y : Σ D : PD, D.Orientation}
    (h : IsOrientedReidemeisterMove τ X Y) (hle : Y.1.loops ≤ X.1.loops) :
    ∃ g : Fin Y.1.loops → Fin X.1.loops,
      Function.Injective g ∧ ∀ j, X.2.loopDir (g j) = Y.2.loopDir j := by
  refine loopsAmong_iff_exists_injective.1 (h.elim And.right fun h => ?_)
  exact h.2.symm_of_loops_eq (le_antisymm hle h.1.loops_le)

/-- The arcs of two one-crossing diagrams side by side: each crossing is joined to itself. -/
def kinkPairEdge (d : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 :=
  (d.1, (kinkEdge (0, d.2)).2)

instance : Fact (Diagram.IsPlanarPairing kinkPairEdge) := ⟨by decide⟩

/-- Two positive one-crossing diagrams side by side, each with the directions `kinkOut`. -/
def kinkPair : Σ D : PD, D.Orientation :=
  ⟨⟨2, kinkPairEdge, by decide, by decide, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩,
    ⟨fun d => kinkOut (0, d.2), by decide, by decide, fun i => i.elim0⟩⟩

/-- The same beside a component with a crossing: the circle next to a figure eight is reversed by
adding a curl to it and removing the other loop, in the same two oriented forms, while the
figure eight keeps its directions. -/
theorem isOrientedReidemeisterMove_reverse_circle_beside_kink :
    ∀ b ccw, IsOrientedReidemeisterMove (.inl (ccw, !ccw)) (kinkBeside 1 fun _ => b) kinkPair ∧
      IsOrientedReidemeisterMove (.inl (!ccw, ccw)) kinkPair (kinkBeside 1 fun _ => !b) := by
  decide

/-- In every oriented diagram the direction of any component without crossings is reversed by two
first moves: a curl is added to the component, the new loop being passed in the sense `ccw`, and
the other loop of the figure eight so obtained is removed.  The diagram `K` in between has one
crossing more and one component without crossings less; the other components without crossings
have in `K` the directions that they have in the given diagram, and the directions at the
crossings are carried by the two moves. -/
theorem exists_isOrientedReidemeisterMove_reverse_circle (D : PD) (o : D.Orientation)
    (i : Fin D.loops) (ccw : Bool) :
    ∃ (K : PD) (oK : K.Orientation) (h : K.loops + 1 = D.loops),
      K.numCrossings = D.numCrossings + 1 ∧
      (∀ j : Fin K.loops,
        oK.loopDir j = o.loopDir (Fin.cast h ((Fin.cast h.symm i).succAbove j))) ∧
      IsOrientedReidemeisterMove (.inl (ccw, !ccw)) ⟨D, o⟩ ⟨K, oK⟩ ∧
      IsOrientedReidemeisterMove (.inl (!ccw, ccw)) ⟨K, oK⟩
        ⟨D, ⟨o.out, o.out_edge, o.out_opp, Function.update o.loopDir i (!o.loopDir i)⟩⟩ :=
  exists_isOrientedReidemeisterMove_reverse_loop D o i ccw

/-! ### A sequence of moves between two diagrams of the trefoil -/

/-- The arcs of the standard diagram of the trefoil with a curl added on one arc, the loop lying
in a face with three sides: the fourth crossing is that of the curl. -/
def trefoilCurlEdge : Fin 4 × ZMod 4 → Fin 4 × ZMod 4
  | (0, 0) => (3, 3)
  | (0, 1) => (1, 2)
  | (0, 2) => (2, 1)
  | (0, 3) => (2, 0)
  | (1, 0) => (2, 3)
  | (1, 1) => (2, 2)
  | (1, 2) => (0, 1)
  | (1, 3) => (3, 2)
  | (2, 0) => (0, 3)
  | (2, 1) => (0, 2)
  | (2, 2) => (1, 1)
  | (2, 3) => (1, 0)
  | (3, 0) => (3, 1)
  | (3, 1) => (3, 0)
  | (3, 2) => (1, 3)
  | (3, 3) => (0, 0)

instance : Fact (Diagram.IsPlanarPairing trefoilCurlEdge) := ⟨by decide⟩

/-- The left-handed trefoil with a curl added, positive or negative. -/
def trefoilCurl (positive : Bool) : PD :=
  ⟨4, trefoilCurlEdge, by decide, by decide, PD.overOfOdd ![true, true, true, positive],
    PD.overOfOdd_rot _, 0⟩

/-- The arcs of a diagram with four crossings whose faces have two, two and four times three
sides, as the standard diagram of the figure-eight knot. -/
def trefoilFourEdge : Fin 4 × ZMod 4 → Fin 4 × ZMod 4
  | (0, 0) => (1, 3)
  | (0, 1) => (2, 3)
  | (0, 2) => (3, 1)
  | (0, 3) => (1, 0)
  | (1, 0) => (0, 3)
  | (1, 1) => (3, 0)
  | (1, 2) => (2, 0)
  | (1, 3) => (0, 0)
  | (2, 0) => (1, 2)
  | (2, 1) => (3, 3)
  | (2, 2) => (3, 2)
  | (2, 3) => (0, 1)
  | (3, 0) => (1, 1)
  | (3, 1) => (0, 2)
  | (3, 2) => (2, 2)
  | (3, 3) => (2, 1)

instance : Fact (Diagram.IsPlanarPairing trefoilFourEdge) := ⟨by decide⟩

/-- A diagram of the left-handed trefoil with four crossings, without curls. -/
def trefoilFour : PD :=
  ⟨4, trefoilFourEdge, by decide, by decide, PD.overOfOdd ![true, true, true, false],
    PD.overOfOdd_rot _, 0⟩

/-- The curl of `trefoilCurl positive` has the sign `positive`, and not the other one: the
standard diagram of the trefoil and `trefoilCurl positive` differ by a first move. -/
theorem isOmega1_trefoilCurl :
    ∀ positive, AddsCurl positive trefoilLeft (trefoilCurl positive) ∧
      ¬ AddsCurl (!positive) trefoilLeft (trefoilCurl positive) ∧
      trefoilLeft.IsOmega1 (trefoilCurl positive) := by
  decide

/-- An arc of the trefoil is moved across the crossing of the negative curl. -/
theorem flipsTriangle_trefoilCurl : FlipsTriangle (trefoilCurl false) trefoilFour := by
  refine ⟨((0 : Fin 4), 0), ((1 : Fin 4), 2), ((3 : Fin 4), 2), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, rfl, Equiv.refl _, fun _ => 0, ?_, ?_⟩ <;> decide

/-- At each face with three sides of the trefoil with a positive curl every strand passes over
the next one: no triangle can be flipped. -/
theorem not_flipsTriangle_trefoilCurl (D : PD) : ¬ FlipsTriangle (trefoilCurl true) D := by
  rintro ⟨a, b, c, -, -, -, rfl, rfl, h₃, h, -⟩
  revert a
  decide

/-- The sign of the curl decides whether the third move applies next to it.  The arc of the
trefoil that runs past the curl bounds, with the two arcs at the crossing of the curl, a face
with three sides.  For the negative curl the three strands lie in three layers, and moving the
arc across the crossing of the curl gives `trefoilFour`, in both directions; for the positive
curl no third move applies at all. -/
theorem isOmega3_trefoilCurl :
    (trefoilCurl false).IsOmega3 trefoilFour ∧ trefoilFour.IsOmega3 (trefoilCurl false) ∧
      ∀ D, ¬ (trefoilCurl true).IsOmega3 D :=
  ⟨Or.inl flipsTriangle_trefoilCurl, Or.inr flipsTriangle_trefoilCurl,
    fun D h => not_flipsTriangle_trefoilCurl D (isOmega3_iff_flipsTriangle.mp h)⟩

/-- No single Reidemeister move lowers the number of crossings of `trefoilFour`: the diagram has
no curl, and at neither of its two faces with two sides is one strand on top at both crossings. -/
theorem numCrossings_le_of_isReidemeisterMove_trefoilFour {D : PD}
    (h : D.IsReidemeisterMove trefoilFour) : 4 ≤ D.numCrossings := by
  have h4 : trefoilFour.numCrossings = 4 := rfl
  rcases h with (⟨p, h⟩ | ⟨p, h⟩) | h | h
  · obtain ⟨d, hd, -, -⟩ := h
    exfalso
    revert d
    decide
  · have := (addsCurl_counts h).1
    omega
  · rcases isOmega2_iff_addsBigon.mp h with h | h
    · obtain ⟨a, b, -, rfl, hb, hab, -⟩ := h
      exfalso
      revert a
      decide
    · have := (addsBigon_counts h).1
      omega
  · have := (isOmega3_counts h).2
    omega

/-- A sequence of Reidemeister moves between two diagrams of the trefoil, as in the exercise of
the source: the standard diagram and a diagram with four crossings.  A first move adds a negative
curl to the standard diagram, and a third move carries an arc of the trefoil across the crossing
of the curl.  One move does not suffice. -/
theorem isReidemeisterMove_trefoilFour :
    trefoilLeft.IsReidemeisterMove (trefoilCurl false) ∧
      (trefoilCurl false).IsReidemeisterMove trefoilFour ∧
      ¬ trefoilLeft.IsReidemeisterMove trefoilFour :=
  ⟨Or.inl (isOmega1_trefoilCurl false).2.2, Or.inr (Or.inr isOmega3_trefoilCurl.1),
    fun h => absurd (numCrossings_le_of_isReidemeisterMove_trefoilFour h) (by decide)⟩

end Reidemeister

end PD

end Diagram
