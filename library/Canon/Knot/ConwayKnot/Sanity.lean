/-
Tests of the Conway knot and the Kinoshita–Terasaka knot.
-/
import Canon.Knot.ConwayKnot
import Canon.Knot.SphereMirror.Sanity
import Canon.LinkPoly.Conway
import Canon.LinkPoly.Conway.Sanity
import Canon.Diagram.KnotDiagram
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Diagram.Presents.Sanity
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Khovanov.Mutation.DiscMutation
import Canon.Lemmas.Knot.ConwayKnotMutant
import Canon.Lemmas.Knot.OrderThreeColourings.Invariant
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.TwistKnotJones
import Canon.Lemmas.MelvinMorton.ConwayDiagram

/-!
# Tests of the Conway knot and the Kinoshita–Terasaka knot

* The two diagrams are knot diagrams with eleven crossings and writhe `-1`, and their planar
  diagram notations are the two lists of eleven symbols.
* Both have Conway polynomial `1`, so Alexander polynomial `1`.
* They differ by turning over a disc that holds five crossings.
* Both knots exist; being one of them is a property of the isotopy class.
* They are mutants, and every diagram of either has Conway polynomial `1`.
* The Kinoshita–Terasaka knot is ribbon: a band on a diagram of it leaves the trivial link of two
  components.
* The colourings by the quandle of the elements of order three of `PSL(2, 7)` tell the two knots
  apart: every diagram of the Conway knot has at least `448`, every diagram of the
  Kinoshita–Terasaka knot at most `392`.  So no knot is both.
* Each knot has, in one of its directions, a diagram with its list of eleven symbols.
* The value of the Jones polynomial at `t ^ (1 / 2) = 2` in `ℤ/101` is `87` on both and `39` on
  their mirror images: neither is the unknot, and no mirror image of one is one of them.
* The groups of both have non-abelian colourings by matrices over `ℤ/7`; the direction is free.
-/

namespace Knot.ConwayKnotSanity

open scoped Manifold

open Diagram LinkPoly

/-- The directions of the darts of the diagram of the Conway knot along the numbering of its
edges: the lower strand leaves every crossing at the dart `2`. -/
def conwayOut (d : conwayKnotDiagram.Dart) : Bool :=
  decide (d.2 = 2 ∨ d.2 = (![3, 1, 3, 3, 3, 1, 1, 1, 3, 1, 3] : Fin 11 → ZMod 4) d.1)

/-- The directions of the darts of the diagram of the Kinoshita–Terasaka knot. -/
def kinoshitaTerasakaOut (d : kinoshitaTerasakaDiagram.Dart) : Bool :=
  decide (d.2 = 2 ∨ d.2 = (![1, 3, 1, 3, 3, 1, 3, 1, 3, 1, 3] : Fin 11 → ZMod 4) d.1)

/-- The orientation of the diagram of the Conway knot. -/
def conwayOrientation : conwayKnotDiagram.Orientation :=
  ⟨conwayOut, by decide +kernel, by decide +kernel, fun k => k.elim0⟩

/-- The orientation of the diagram of the Kinoshita–Terasaka knot. -/
def kinoshitaTerasakaOrientation : kinoshitaTerasakaDiagram.Orientation :=
  ⟨kinoshitaTerasakaOut, by decide +kernel, by decide +kernel, fun k => k.elim0⟩

/-! ### The diagrams -/

/-- Both diagrams are knot diagrams with eleven crossings, five positive and six negative. -/
theorem knotDiagrams :
    (conwayKnotDiagram.IsKnotDiagram ∧ conwayKnotDiagram.numCrossings = 11 ∧
      conwayKnotDiagram.writhe conwayOrientation = -1) ∧
    kinoshitaTerasakaDiagram.IsKnotDiagram ∧ kinoshitaTerasakaDiagram.numCrossings = 11 ∧
      kinoshitaTerasakaDiagram.writhe kinoshitaTerasakaOrientation = -1 := by
  decide +kernel

/-- The numbers of the edges at the darts of the diagram of the Conway knot. -/
def conwayNumber (d : conwayKnotDiagram.Dart) : ℕ :=
  (![![1, 6, 2, 7], ![3, 13, 4, 12], ![5, 22, 6, 1], ![7, 2, 8, 3], ![8, 17, 9, 18],
    ![10, 16, 11, 15], ![11, 5, 12, 4], ![14, 20, 15, 19], ![16, 21, 17, 22], ![18, 14, 19, 13],
    ![20, 9, 21, 10]] : Fin 11 → Fin 4 → ℕ) d.1 d.2

/-- The numbers of the edges at the darts of the diagram of the Kinoshita–Terasaka knot. -/
def kinoshitaTerasakaNumber (d : kinoshitaTerasakaDiagram.Dart) : ℕ :=
  (![![1, 9, 2, 8], ![2, 17, 3, 18], ![4, 16, 5, 15], ![5, 10, 6, 11], ![7, 12, 8, 13],
    ![9, 1, 10, 22], ![11, 6, 12, 7], ![14, 20, 15, 19], ![16, 21, 17, 22], ![18, 14, 19, 13],
    ![20, 3, 21, 4]] : Fin 11 → Fin 4 → ℕ) d.1 d.2

/-- A diagram whose coefficients are `1, 0, 0, …` has Conway polynomial `1`. -/
theorem conway_eq_one_of_coeff (D : PD) (o : D.Orientation)
    (h : ∀ k ≤ D.numCrossings, conway.coeff D o k = ([1] : List ℤ).getD k 0) :
    conway D o = 1 := by
  rw [LinkPoly.ConwaySanity.conway_eq_sum_of_coeff _ _ [1] h,
    Finset.sum_eq_single 0 (fun k _ hk => ?_)
      (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h)]
  · simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp

set_option maxHeartbeats 1000000 in
/-- Both diagrams have Conway polynomial `1`. -/
theorem conway_eq_one :
    conway conwayKnotDiagram conwayOrientation = 1 ∧
      conway kinoshitaTerasakaDiagram kinoshitaTerasakaOrientation = 1 :=
  ⟨conway_eq_one_of_coeff _ _ (by decide +kernel), conway_eq_one_of_coeff _ _ (by decide +kernel)⟩

/-! ### The mutation -/

/-- The crossings of the disc that is turned over. -/
def inDisc (c : Fin 11) : Bool := decide (c ∈ [0, 1, 2, 3, 6])

/-- The shift of the darts at a crossing under the turn. -/
def dartShift : Fin 11 → ZMod 4 := ![1, 3, 1, 1, 0, 0, 3, 0, 0, 0, 0]

/-- The correspondence of the crossings under the turn. -/
def crossingTurn : Fin 11 ≃ Fin 11 where
  toFun := (![6, 0, 3, 4, 1, 2, 5, 7, 8, 9, 10] : Fin 11 → Fin 11)
  invFun := (![1, 4, 5, 2, 3, 6, 0, 7, 8, 9, 10] : Fin 11 → Fin 11)
  left_inv c := by revert c; decide +kernel
  right_inv c := by revert c; decide +kernel

/-- The correspondence of the darts under the turn. -/
def dartTurn : conwayKnotDiagram.Dart ≃ kinoshitaTerasakaDiagram.Dart where
  toFun d := (crossingTurn d.1,
    if inDisc d.1 then dartShift d.1 - d.2 else d.2 + dartShift d.1)
  invFun d := (crossingTurn.symm d.1,
    if inDisc (crossingTurn.symm d.1) then dartShift (crossingTurn.symm d.1) - d.2
    else d.2 - dartShift (crossingTurn.symm d.1))
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The inner ends of the four arcs through the circle of the disc. -/
def innerPoint : ZMod 4 → conwayKnotDiagram.Dart :=
  (![(1, 1), (6, 0), (2, 1), (3, 2)] : Fin 4 → Fin 11 × ZMod 4)

/-- The outer ends of the four arcs through the circle of the disc. -/
def outerPoint : ZMod 4 → conwayKnotDiagram.Dart :=
  (![(9, 3), (5, 2), (8, 3), (4, 0)] : Fin 4 → Fin 11 × ZMod 4)

/-- A checkerboard colouring of the diagram of the Conway knot. -/
def chequer (d : conwayKnotDiagram.Dart) : Bool :=
  (![10, 10, 10, 10, 5, 5, 10, 5, 5, 5, 5] : Fin 11 → ℕ) d.1 |>.testBit (ZMod.val d.2)

/-- The diagram of the Kinoshita–Terasaka knot is that of the Conway knot with a disc of five
crossings turned over. -/
def discMutation : PD.DiscMutation conwayKnotDiagram kinoshitaTerasakaDiagram where
  crossing := crossingTurn
  dart := dartTurn
  inside := inDisc
  innerEnd := innerPoint
  outerEnd := outerPoint
  perm k := 3 - k
  reverses := true
  axis := Or.inr ⟨rfl, Or.inr rfl⟩
  dart_fst := by decide +kernel
  dart_rot := by decide +kernel
  isOver_dart := by decide +kernel
  innerEnd_injective := by unfold Function.Injective; decide +kernel
  inside_innerEnd := by decide +kernel
  inside_outerEnd := by decide +kernel
  edge_innerEnd := by decide +kernel
  edge_crossing := by decide +kernel
  edge_dart_innerEnd := by decide +kernel
  edge_dart := by decide +kernel
  exists_colouring := ⟨chequer, by decide +kernel, by decide +kernel, by decide +kernel⟩
  sameFace k := Or.inl (by revert k; decide +kernel)
  sameFace_dart k := Or.inl (by revert k; decide +kernel)
  loops_eq := rfl

/-! ### The knots -/

/-- A Conway knot exists. -/
theorem exists_isConwayKnot :
    ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsConwayKnot K := by
  obtain ⟨k, L, hL⟩ := PD.exists_isDiagramOf conwayKnotDiagram conwayOrientation
  obtain rfl : k = 1 := hL.numComponents_eq.symm.trans knotDiagrams.1.1.2
  exact ⟨L.toSphere, conwayOrientation, hL.toSphere⟩

/-- A Kinoshita–Terasaka knot exists. -/
theorem exists_isKinoshitaTerasakaKnot :
    ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsKinoshitaTerasakaKnot K := by
  obtain ⟨k, L, hL⟩ := PD.exists_isDiagramOf kinoshitaTerasakaDiagram kinoshitaTerasakaOrientation
  obtain rfl : k = 1 := hL.numComponents_eq.symm.trans knotDiagrams.2.1.2
  exact ⟨L.toSphere, kinoshitaTerasakaOrientation, hL.toSphere⟩

/-- Being one of the two knots is a property of the isotopy class. -/
theorem of_isotopic {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsotopicB K') :
    (IsConwayKnot K → IsConwayKnot K') ∧
      (IsKinoshitaTerasakaKnot K → IsKinoshitaTerasakaKnot K') :=
  ⟨fun ⟨o, ho⟩ => ⟨o, ho.of_isotopic h⟩, fun ⟨o, ho⟩ => ⟨o, ho.of_isotopic h⟩⟩

/-- The arcs of the diagram of the Conway knot, dart by dart. -/
def conwayTable : List (ℕ × ℕ) :=
  [(2, 3), (2, 2), (3, 1), (3, 0), (3, 3), (9, 3), (6, 3), (6, 2), (6, 1), (8, 3), (0, 1), (0, 0),
    (0, 3), (0, 2), (4, 0), (1, 0), (3, 2), (8, 2), (10, 1), (9, 0), (10, 3), (8, 0), (6, 0),
    (7, 2), (5, 2), (2, 0), (1, 3), (1, 2), (9, 1), (10, 0), (5, 3), (9, 2), (5, 1), (10, 2),
    (4, 1), (2, 1), (4, 3), (7, 0), (7, 3), (1, 1), (7, 1), (4, 2), (8, 1), (5, 0)]

/-- The arcs of the diagram of the Kinoshita–Terasaka knot, dart by dart. -/
def kinoshitaTerasakaTable : List (ℕ × ℕ) :=
  [(5, 1), (5, 0), (1, 0), (4, 2), (0, 2), (8, 2), (10, 1), (9, 0), (10, 3), (8, 0), (3, 0),
    (7, 2), (2, 2), (5, 2), (6, 1), (6, 0), (6, 3), (6, 2), (0, 3), (9, 3), (0, 1), (0, 0), (3, 1),
    (8, 3), (3, 3), (3, 2), (4, 1), (4, 0), (9, 1), (10, 0), (2, 3), (9, 2), (2, 1), (10, 2),
    (1, 1), (5, 3), (1, 3), (7, 0), (7, 3), (4, 3), (7, 1), (1, 2), (8, 1), (2, 0)]

/-- The directions of the darts of the diagram of the Conway knot, dart by dart. -/
def conwayOutTable : List Bool :=
  (List.finRange 44).map fun j => conwayOut (⟨j.val / 4, by change _ < 11; omega⟩, (j.val % 4 : ℕ))

/-- The directions of the darts of the diagram of the Kinoshita–Terasaka knot, dart by dart. -/
def kinoshitaTerasakaOutTable : List Bool :=
  (List.finRange 44).map fun j =>
    kinoshitaTerasakaOut (⟨j.val / 4, by change _ < 11; omega⟩, (j.val % 4 : ℕ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The values of the Jones polynomial on the two diagrams and on their mirror images. -/
theorem jonesAt_values :
    (∀ o, jonesAt TwistKnotJones.two conwayKnotDiagram o = 87) ∧
    (∀ o, jonesAt TwistKnotJones.two kinoshitaTerasakaDiagram o = 87) ∧
    (∀ o, jonesAt TwistKnotJones.two conwayKnotDiagram.mirror o = 39) ∧
    ∀ o, jonesAt TwistKnotJones.two kinoshitaTerasakaDiagram.mirror o = 39 :=
  ⟨jonesAt_eq_of_natTables _ _ conwayTable conwayOutTable 87 (by decide +kernel),
    jonesAt_eq_of_natTables _ _ kinoshitaTerasakaTable kinoshitaTerasakaOutTable 87
      (by decide +kernel),
    jonesAt_eq_of_natTables _ _ conwayTable conwayOutTable 39 (by decide +kernel),
    jonesAt_eq_of_natTables _ _ kinoshitaTerasakaTable kinoshitaTerasakaOutTable 39
      (by decide +kernel)⟩

/-- The unknot is neither of the two knots. -/
theorem not_unknot :
    ¬ IsConwayKnot unknot.toSphere ∧ ¬ IsKinoshitaTerasakaKnot unknot.toSphere := by
  constructor <;> rintro ⟨o, ho⟩ <;>
    have h := TwistKnotJones.jonesAt_of_isDiagramOfSphere_unknot ho
  · rw [jonesAt_values.1 o] at h
    exact absurd h (by decide)
  · rw [jonesAt_values.2.1 o] at h
    exact absurd h (by decide)

/-- The mirror image of a Conway knot is neither a Conway knot nor a Kinoshita–Terasaka knot. -/
theorem not_mirror {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsConwayKnot K) :
    ¬ IsConwayKnot K.sphereMirror ∧ ¬ IsKinoshitaTerasakaKnot K.sphereMirror := by
  obtain ⟨o, L, hK, hL⟩ := h
  have hm : K.sphereMirror.IsotopicB L.mirror.toSphere := by
    rw [SphereMirrorSanity.toSphere_mirror]
    exact SphereMirrorSanity.sphereMirror_isotopic hK
  obtain ⟨o', -, hL'⟩ :=
    (PD.PresentsSanity.isDiagramOf_mirror_reverse_reindex _ o L hL).1
  have hs := hL'.toSphere.of_isotopic hm.symm
  constructor <;> rintro ⟨o'', ho''⟩ <;>
    have h := jonesAt_eq_of_isDiagramOfSphere TwistKnotJones.two ho'' hs
  · rw [jonesAt_values.1 o'', jonesAt_values.2.2.1 o'] at h
    exact absurd h (by decide)
  · rw [jonesAt_values.2.1 o'', jonesAt_values.2.2.1 o'] at h
    exact absurd h (by decide)

/-- Every diagram of a Conway knot, in whatever direction, has the value `87`. -/
theorem jonesAt_of_isConwayKnot
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsConwayKnot K) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) :
    jonesAt TwistKnotJones.two P o = 87 := by
  obtain ⟨o', ho'⟩ := h
  rw [jonesAt_eq_of_isDiagramOfSphere TwistKnotJones.two hP ho', jonesAt_values.1 o']

/-- Every diagram of a Kinoshita–Terasaka knot, in whatever direction, has the value `87`. -/
theorem jonesAt_of_isKinoshitaTerasakaKnot
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsKinoshitaTerasakaKnot K) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) :
    jonesAt TwistKnotJones.two P o = 87 := by
  obtain ⟨o', ho'⟩ := h
  rw [jonesAt_eq_of_isDiagramOfSphere TwistKnotJones.two hP ho', jonesAt_values.2.1 o']

/-- A Conway knot and a Kinoshita–Terasaka knot are mutants, for one of the two directions of the
second. -/
theorem isMutant {C KT : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hC : IsConwayKnot C) (hKT : IsKinoshitaTerasakaKnot KT) :
    C.IsMutant KT ∨ C.IsMutant KT.reverse :=
  hC.isMutant_or_isMutant_reverse hKT

set_option maxHeartbeats 1000000 in
/-- In the opposite direction the two diagrams still have Conway polynomial `1`. -/
theorem conway_reverse_eq_one :
    conway conwayKnotDiagram (LinkPoly.ConwaySanity.reverseOrientation conwayOrientation) = 1 ∧
      conway kinoshitaTerasakaDiagram
        (LinkPoly.ConwaySanity.reverseOrientation kinoshitaTerasakaOrientation) = 1 :=
  ⟨conway_eq_one_of_coeff _ _ (by decide +kernel), conway_eq_one_of_coeff _ _ (by decide +kernel)⟩

/-- Every diagram of a Conway knot or of a Kinoshita–Terasaka knot has Conway polynomial `1`, so
these knots have Alexander polynomial `1`. -/
theorem conway_of_isConwayKnot_or
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsConwayKnot K ∨ IsKinoshitaTerasakaKnot K) {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K) : conway P o = 1 := by
  have key : ∀ (D : PD) (o₀ : D.Orientation), D.numComponentsB = 1 → conway D o₀ = 1 →
      conway D (LinkPoly.ConwaySanity.reverseOrientation o₀) = 1 →
      (∃ o₁, D.IsDiagramOfSphere o₁ K) → conway P o = 1 := by
    rintro D o₀ h1 he he' ⟨o₁, L, hL, hD⟩
    rw [LinkPoly.conway_eq_of_isDiagramOf (hP.isDiagramOf hL) hD]
    rcases D.out_eq_or_ne_of_numComponents_eq_one h1 o₁ o₀ with e | e
    · rw [LinkPoly.ConwaySanity.conway_congr _ o₁ o₀ (funext e), he]
    · rw [LinkPoly.ConwaySanity.conway_congr _ o₁ (LinkPoly.ConwaySanity.reverseOrientation o₀)
        (funext fun d => Bool.eq_not.2 (e d)), he']
  rcases h with h | h
  · exact key _ _ knotDiagrams.1.1.2 conway_eq_one.1 conway_reverse_eq_one.1 h
  · exact key _ _ knotDiagrams.2.1.2 conway_eq_one.2 conway_reverse_eq_one.2 h

/-- The direction is not part of either notion. -/
theorem reverse {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    (IsConwayKnot K → IsConwayKnot K.reverse) ∧
      (IsKinoshitaTerasakaKnot K → IsKinoshitaTerasakaKnot K.reverse) := by
  constructor <;> rintro ⟨o, ho⟩ <;>
    exact ⟨⟨fun d => !o.out d, fun d => by rw [o.out_edge], fun d => by rw [o.out_opp],
        o.loopDir⟩,
      ho.reverse fun _ => rfl⟩

/-- Every diagram of a Conway knot has at least `448` colourings by the elements of order three of
`PSL(2, 7)`, as many as eight for each colour of one arc. -/
theorem numQuandleColourings_of_isConwayKnot
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsConwayKnot K) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) :
    448 ≤ P.numQuandleColourings OrderThree.inversion :=
  h.eight_mul_le_numQuandleColourings hP

/-- Every diagram of a Kinoshita–Terasaka knot has at most `392` colourings by the elements of
order three of `PSL(2, 7)`, seven for each colour of one arc: fewer than the Conway knot. -/
theorem numQuandleColourings_of_isKinoshitaTerasakaKnot
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsKinoshitaTerasakaKnot K) {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K) :
    P.numQuandleColourings OrderThree.inversion ≤ 392 :=
  h.numQuandleColourings_le_seven_mul hP

/-- No knot is both the Conway knot and the Kinoshita–Terasaka knot: the diagram of the first has
more colourings by the quandle of the elements of order three of `PSL(2, 7)`. -/
theorem not_isKinoshitaTerasakaKnot
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsConwayKnot K) : ¬ IsKinoshitaTerasakaKnot K := fun h' => by
  obtain ⟨o, ho⟩ := h
  have h1 := numQuandleColourings_of_isConwayKnot ⟨o, ho⟩ ho
  have h2 := numQuandleColourings_of_isKinoshitaTerasakaKnot h' ho
  omega

/-! ### A band that shows the Kinoshita–Terasaka knot to be a ribbon knot -/

/-- The arcs of the diagram of the Kinoshita–Terasaka knot with a band added between the arcs at
the darts `(1, 1)` and `(5, 0)`: the two arcs are cut and joined the other way. -/
def bandedArcs : Fin 11 → Fin 4 → Fin 11 × ZMod 4 :=
  ![![(5, 1), (1, 1), (1, 0), (4, 2)],
    ![(0, 2), (0, 1), (10, 1), (9, 0)],
    ![(10, 3), (8, 0), (3, 0), (7, 2)],
    ![(2, 2), (5, 2), (6, 1), (6, 0)],
    ![(6, 3), (6, 2), (0, 3), (9, 3)],
    ![(8, 2), (0, 0), (3, 1), (8, 3)],
    ![(3, 3), (3, 2), (4, 1), (4, 0)],
    ![(9, 1), (10, 0), (2, 3), (9, 2)],
    ![(2, 1), (10, 2), (5, 0), (5, 3)],
    ![(1, 3), (7, 0), (7, 3), (4, 3)],
    ![(7, 1), (1, 2), (8, 1), (2, 0)]]

/-- The diagram of the Kinoshita–Terasaka knot with the band added. -/
abbrev bandedDiagram : PD :=
  haveI : Fact (IsPlanarPairing fun d : Fin 11 × ZMod 4 => bandedArcs d.1 d.2) :=
    ⟨by decide +kernel⟩
  ⟨11, fun d => bandedArcs d.1 d.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs of the diagram after 1 move on the banded diagram. -/
def ribbonNineArcs : Fin 9 → Fin 4 → Fin 9 × ZMod 4 :=
  ![![(8, 3), (6, 0), (1, 0), (5, 2)],
    ![(0, 2), (3, 2), (4, 1), (4, 0)],
    ![(4, 3), (4, 2), (7, 0), (7, 3)],
    ![(6, 2), (8, 1), (1, 1), (6, 3)],
    ![(1, 3), (1, 2), (2, 1), (2, 0)],
    ![(7, 1), (8, 0), (0, 3), (7, 2)],
    ![(0, 1), (8, 2), (3, 0), (3, 3)],
    ![(2, 2), (5, 0), (5, 3), (2, 3)],
    ![(5, 1), (3, 1), (6, 1), (0, 0)]]

/-- The diagram after 1 move on the banded diagram. -/
abbrev ribbonNine : PD :=
  haveI : Fact (IsPlanarPairing fun d : Fin 9 × ZMod 4 => ribbonNineArcs d.1 d.2) :=
    ⟨by decide +kernel⟩
  ⟨9, fun d => ribbonNineArcs d.1 d.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs of the diagram after 2 moves on the banded diagram. -/
def ribbonSevenArcs : Fin 7 → Fin 4 → Fin 7 × ZMod 4 :=
  ![![(6, 3), (5, 0), (1, 0), (4, 2)],
    ![(0, 2), (2, 2), (3, 1), (3, 0)],
    ![(5, 2), (6, 1), (1, 1), (5, 3)],
    ![(1, 3), (1, 2), (4, 0), (4, 3)],
    ![(3, 2), (6, 0), (0, 3), (3, 3)],
    ![(0, 1), (6, 2), (2, 0), (2, 3)],
    ![(4, 1), (2, 1), (5, 1), (0, 0)]]

/-- The diagram after 2 moves on the banded diagram. -/
abbrev ribbonSeven : PD :=
  haveI : Fact (IsPlanarPairing fun d : Fin 7 × ZMod 4 => ribbonSevenArcs d.1 d.2) :=
    ⟨by decide +kernel⟩
  ⟨7, fun d => ribbonSevenArcs d.1 d.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs of the diagram after 3 moves on the banded diagram. -/
def ribbonFiveArcs : Fin 5 → Fin 4 → Fin 5 × ZMod 4 :=
  ![![(4, 3), (1, 1), (1, 0), (3, 2)],
    ![(0, 2), (0, 1), (2, 1), (2, 0)],
    ![(1, 3), (1, 2), (3, 0), (3, 3)],
    ![(2, 2), (4, 0), (0, 3), (2, 3)],
    ![(3, 1), (4, 2), (4, 1), (0, 0)]]

/-- The diagram after 3 moves on the banded diagram. -/
abbrev ribbonFive : PD :=
  haveI : Fact (IsPlanarPairing fun d : Fin 5 × ZMod 4 => ribbonFiveArcs d.1 d.2) :=
    ⟨by decide +kernel⟩
  ⟨5, fun d => ribbonFiveArcs d.1 d.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs of the diagram after 4 moves on the banded diagram. -/
def ribbonThreeArcs : Fin 3 → Fin 4 → Fin 3 × ZMod 4 :=
  ![![(1, 2), (2, 3), (1, 0), (1, 3)],
    ![(0, 2), (2, 0), (0, 0), (0, 3)],
    ![(1, 1), (2, 2), (2, 1), (0, 1)]]

/-- The diagram after 4 moves on the banded diagram. -/
abbrev ribbonThree : PD :=
  haveI : Fact (IsPlanarPairing fun d : Fin 3 × ZMod 4 => ribbonThreeArcs d.1 d.2) :=
    ⟨by decide +kernel⟩
  ⟨3, fun d => ribbonThreeArcs d.1 d.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs of the diagram after 5 moves on the banded diagram. -/
def ribbonOneArcs : Fin 1 → Fin 4 → Fin 1 × ZMod 4 :=
  ![![(0, 3), (0, 2), (0, 1), (0, 0)]]

/-- The diagram after 5 moves on the banded diagram. -/
abbrev ribbonOne : PD :=
  haveI : Fact (IsPlanarPairing fun d : Fin 1 × ZMod 4 => ribbonOneArcs d.1 d.2) :=
    ⟨by decide +kernel⟩
  ⟨1, fun d => ribbonOneArcs d.1 d.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 1⟩

/-- The Kinoshita–Terasaka knot is a ribbon knot, so slice, and the band shows it: the band joins
two arcs of one face of its diagram, oriented as a band of an orientable surface must be, and
leaves a diagram of the trivial link of two components. -/
theorem kinoshitaTerasaka_ribbon :
    kinoshitaTerasakaDiagram.edge = (fun d => kinoshitaTerasakaArcs d.1 d.2) ∧
    (∀ d : Fin 11 × ZMod 4, bandedArcs d.1 d.2 =
      detach (fun d => kinoshitaTerasakaArcs d.1 d.2) (1, 1) (kinoshitaTerasakaArcs 5 0) d) ∧
    (∃ n : Fin 44, (fun d : Fin 11 × ZMod 4 =>
      ((kinoshitaTerasakaArcs d.1 d.2).1, (kinoshitaTerasakaArcs d.1 d.2).2 + 1))^[n]
        (1, 1) = (5, 0)) ∧
    kinoshitaTerasakaOrientation.out ((1 : Fin 11), 1) =
      kinoshitaTerasakaOrientation.out ((5 : Fin 11), 0) ∧
    bandedDiagram.numComponentsB = 2 ∧
    bandedDiagram.ReidemeisterEquivalent (Example.unlink 2) := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine .head (b := ribbonNine) (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨((0 : Fin 11), 1), ((1 : Fin 11), 0), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, (![2, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 9 → Fin 11), fun _ => 0,
    by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := ribbonSeven) (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨((2 : Fin 9), 2), ((7 : Fin 9), 3), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, (![0, 1, 3, 4, 5, 6, 8] : Fin 7 → Fin 9), fun _ => 0,
    by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := ribbonFive) (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨((2 : Fin 7), 3), ((5 : Fin 7), 2), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, (![0, 1, 3, 4, 6] : Fin 5 → Fin 7), fun _ => 0,
    by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := ribbonThree) (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨((0 : Fin 5), 1), ((1 : Fin 5), 0), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, (![2, 3, 4] : Fin 3 → Fin 5), fun _ => 0,
    by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := ribbonOne) (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨((0 : Fin 3), 2), ((1 : Fin 3), 3), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, (![2] : Fin 1 → Fin 3), fun _ => 0,
    by decide +kernel⟩, PD.sameGenus _ _⟩))) ?_
  refine .head (b := (Example.unlink 2)) (Or.inr (Or.inl (Or.inr ⟨false, ((0 : Fin 1), 1), by decide +kernel, by decide +kernel, (fun c => c.elim0), fun _ => 0,
    by decide +kernel⟩))) .refl

/-- The Kinoshita–Terasaka knot is ribbon: on some diagram of it a band joins two arcs of one
face with opposite directions and leaves a diagram of the trivial link of two components, with
the same crossings. -/
theorem band_of_isKinoshitaTerasakaKnot
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsKinoshitaTerasakaKnot K) :
    ∃ (P : PD) (o : P.Orientation) (B : PD) (e : P.Dart ≃ B.Dart) (a b : P.Dart),
      P.IsDiagramOfSphere o K ∧ o.out a = o.out b ∧
      (∃ n, (fun d => P.rot (P.edge d))^[n] a = b) ∧
      (∀ d, B.edge (e d) = e (detach P.edge a (P.edge b) d)) ∧
      (∀ d, B.rot (e d) = e (P.rot d) ∧ B.isOver (e d) = P.isOver d) ∧ B.loops = P.loops ∧
      B.numComponentsB = 2 ∧ B.ReidemeisterEquivalent (Example.unlink 2) := by
  obtain ⟨-, hband, ⟨n, hn⟩, hout, htwo, hunlink⟩ := kinoshitaTerasaka_ribbon
  obtain ⟨o, ho⟩ := h
  refine ⟨kinoshitaTerasakaDiagram, o, bandedDiagram, Equiv.refl _, ((1 : Fin 11), 1),
    ((5 : Fin 11), 0), ho, ?_, ⟨n, hn⟩, hband, fun d => ⟨rfl, rfl⟩, rfl, htwo, hunlink⟩
  rcases kinoshitaTerasakaDiagram.out_eq_or_ne_of_numComponents_eq_one knotDiagrams.2.1.2 o
    kinoshitaTerasakaOrientation with e | e
  · rw [e, e, hout]
  · have e' : ∀ d, o.out d = !kinoshitaTerasakaOrientation.out d := fun d => Bool.eq_not.2 (e d)
    rw [e', e', hout]

/-! ### Meridians in a finite group -/

/-- The diagram of the Conway knot has a colouring of its arcs by matrices
over `ℤ/7` that satisfies the relations between meridians and whose values do not all commute. -/
theorem conway_representation :
    let out : Fin 11 × ZMod 4 → Bool :=
      fun d => decide (d.2 = 0 ∨ d.2 = ![1, 3, 1, 1, 1, 3, 3, 3, 1, 3, 1] d.1)
    let arc : Fin 11 → Fin 4 → Fin 11 :=
      ![![0, 8, 10, 8], ![10, 4, 9, 4], ![9, 0, 8, 0], ![8, 10, 7, 10], ![7, 2, 6, 2],
        ![6, 3, 5, 3], ![5, 9, 4, 9], ![4, 1, 3, 1], ![3, 0, 2, 0], ![2, 4, 1, 4], ![1, 6, 0, 6]]
    let m : Fin 11 → Matrix (Fin 2) (Fin 2) (ZMod 7) :=
      ![!![0, 1; 6, 1], !![3, 6; 0, 5], !![6, 1; 4, 2], !![1, 1; 6, 0], !![6, 6; 3, 2],
        !![0, 1; 6, 1], !![2, 3; 6, 6], !![2, 5; 5, 6], !![3, 0; 1, 5], !![5, 4; 0, 3],
        !![4, 2; 4, 4]]
    let g : Fin 11 × ZMod 4 → Matrix (Fin 2) (Fin 2) (ZMod 7) := fun d => m (arc d.1 d.2)
    (∀ d, out (conwayKnotDiagram.edge d) = !out d) ∧
      (∀ d, g (conwayKnotDiagram.edge d) = g d) ∧
      (∀ d, conwayKnotDiagram.isOver d = true → g (conwayKnotDiagram.opp d) = g d) ∧
      (∀ d, conwayKnotDiagram.isOver d = false →
        if out (conwayKnotDiagram.rot d) then
          g (conwayKnotDiagram.rot d) * g d =
            g (conwayKnotDiagram.opp d) * g (conwayKnotDiagram.rot d)
        else g d * g (conwayKnotDiagram.rot d) =
          g (conwayKnotDiagram.rot d) * g (conwayKnotDiagram.opp d)) ∧
      g (0, 0) * g (7, 1) ≠ g (7, 1) * g (0, 0) := by
  decide +kernel

/-- The diagram of the Kinoshita–Terasaka knot has a colouring of its arcs by matrices
over `ℤ/7` that satisfies the relations between meridians and whose values do not all commute. -/
theorem kinoshitaTerasaka_representation :
    let out : Fin 11 × ZMod 4 → Bool :=
      fun d => decide (d.2 = 0 ∨ d.2 = ![3, 1, 3, 1, 1, 3, 1, 3, 1, 3, 1] d.1)
    let arc : Fin 11 → Fin 4 → Fin 11 :=
      ![![0, 6, 10, 6], ![10, 2, 9, 2], ![9, 3, 8, 3], ![8, 5, 7, 5], ![7, 4, 6, 4],
        ![6, 0, 5, 0], ![5, 7, 4, 7], ![4, 1, 3, 1], ![3, 0, 2, 0], ![2, 4, 1, 4], ![1, 9, 0, 9]]
    let m : Fin 11 → Matrix (Fin 2) (Fin 2) (ZMod 7) :=
      ![!![0, 1; 6, 1], !![3, 6; 0, 5], !![6, 1; 4, 2], !![1, 1; 6, 0], !![6, 6; 3, 2],
        !![2, 5; 5, 6], !![4, 2; 4, 4], !![5, 4; 0, 3], !![0, 1; 6, 1], !![2, 3; 6, 6],
        !![2, 5; 5, 6]]
    let g : Fin 11 × ZMod 4 → Matrix (Fin 2) (Fin 2) (ZMod 7) := fun d => m (arc d.1 d.2)
    (∀ d, out (kinoshitaTerasakaDiagram.edge d) = !out d) ∧
      (∀ d, g (kinoshitaTerasakaDiagram.edge d) = g d) ∧
      (∀ d, kinoshitaTerasakaDiagram.isOver d = true →
        g (kinoshitaTerasakaDiagram.opp d) = g d) ∧
      (∀ d, kinoshitaTerasakaDiagram.isOver d = false →
        if out (kinoshitaTerasakaDiagram.rot d) then
          g (kinoshitaTerasakaDiagram.rot d) * g d =
            g (kinoshitaTerasakaDiagram.opp d) * g (kinoshitaTerasakaDiagram.rot d)
        else g d * g (kinoshitaTerasakaDiagram.rot d) =
          g (kinoshitaTerasakaDiagram.rot d) * g (kinoshitaTerasakaDiagram.opp d)) ∧
      g (0, 0) * g (7, 1) ≠ g (7, 1) * g (0, 0) := by
  decide +kernel

end Knot.ConwayKnotSanity
