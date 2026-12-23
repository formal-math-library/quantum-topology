/-
Tests for oriented tangle diagrams in a disk.
-/
import Canon.BarNatan.LinkCode
import Canon.BarNatan.OrientedTangle
import Canon.BarNatan.OrientedTangleDiagram
import Canon.Lemmas.BarNatan.ActOriented
import Canon.Lemmas.BarNatan.StrandPair
import Canon.Lemmas.BarNatan.TangleActAssoc
import Canon.Lemmas.BarNatan.TangleActRadial
import Canon.Lemmas.BarNatan.TangleActRegions
import Canon.Lemmas.BarNatan.TangleComposite
import Canon.Lemmas.BarNatan.TangleMove
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.Presents

/-!
# Tests for oriented tangle diagrams in a disk

The tests use the pictures of the moves together with a single crossing, the two trefoils, the
Hopf link and the Hopf link with one closed curve reversed, the figure-eight knot, closed curves
without crossings alone, side by side, nested and beside a strand, a closed curve with one
crossing beside a strand, and curls on either side of a strand.

* The record: the directions are those of strands (as many ends are labelled in as out; a
  single crossing is directed exactly by the strings with opposite symbols at opposite ends,
  and three arcs exactly by the strings with opposite symbols at the ends of each arc, the
  string being read counterclockwise; a knot diagram and a closed curve each have exactly two
  directions, and the string fixes the directions of the strands from the ends).
* Signs: the values at a crossing in all positions, on the pictures of the moves and on the
  knots; a crossing change and the reversal of one strand change the sign.
* Signs on a picture in the plane: where a crossing of the record is drawn by two branches of a
  plane diagram, its sign is the local writhe of the plane diagram there; the trefoil given by a
  record and given by the projection of a curve has the same three signs.
* Records of one diagram: renumbering crossings, darts, closed curves and regions; what tells
  records apart (signs, directions, the side on the left of a closed curve, the regions).
* Placing diagrams into holes: results exist, are unique up to the record and are the records
  of the composite diagram; they are computed for a half turn (of a curl, of a crossing, of the
  picture of the second move), for closing up a strand, for a closed curve beside a strand, for
  two curls on a strand and for the two crossings of the picture of the second move, which give
  the picture back; the radial diagrams act as identities, and two stages amount to one.
* Moves and oriented tangles: the pictures of the third move are not records of one diagram; a
  single move changes the numbers of negative and of positive crossings by at most one; records
  of one diagram draw the same oriented tangle, two diagrams draw the same oriented tangle iff
  they are joined by moves and changes of the record, and placing diagrams into holes is an
  operation on oriented tangles.  The other tests of the moves and of oriented tangles are in
  `Canon/BarNatan/OrientedTangle/Sanity.lean`.
-/

namespace BarNatan.OrientedTangleDiagramSanity

open BarNatan

/-! ### Diagrams used in the tests -/

/-- A strand across a disk, directed from the end `0` to the end `1`. -/
def strand : OrientedTangleDiagram [true, false] where
  toTangleDiagram := TangleDiagram.strand
  start := Sum.elim ![true, false] (fun y => y.1.elim0)
  start_pair := by decide
  start_opp := fun c => c.elim0
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The curl, directed from the end `0` to the end `1`: the strand arrives at the crossing at
the dart `0`, leaves at the dart `2`, comes back at the dart `1` and leaves at the dart `3`. -/
def kink (b : Bool) : OrientedTangleDiagram [true, false] where
  toTangleDiagram := TangleDiagram.kink b
  start := Sum.elim ![true, false] (fun y => ![false, false, true, true] y.2)
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The picture of the second move with both strands directed away from the base point: the
first strand runs from the end `0` to the end `3`, the second from the end `1` to the end `2`. -/
def bigon : OrientedTangleDiagram [true, true, false, false] where
  toTangleDiagram := TangleDiagram.bigon
  start := Sum.elim ![true, true, false, false]
    (fun y => ![![false, false, true, true], ![false, false, true, true]] y.1 y.2)
  start_pair := by decide
  start_opp := by decide
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- Two strands across a disk with four ends that cross once, the end `p` being joined to the
dart `p` of the crossing: the strand between the ends `0` and `2` is directed away from the end
`0` iff `a`, the strand between the ends `1` and `3` away from the end `1` iff `c`, and the
second strand passes over iff `o`. -/
def crossing (o a c : Bool) : OrientedTangleDiagram [a, c, !a, !c] where
  toTangleDiagram := TangleDiagram.ofTable 4 1 ![4, 5, 6, 7, 0, 1, 2, 3] (fun _ => o) 4
    ![0, 1, 2, 3, 3, 0, 1, 2] 3
  start := OrientedTangleDiagram.tableStart 4 1 ![a, c, !a, !c, !a, !c, a, c]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- Two strands across a disk with four ends that cross once, without directions: the end `p` is
joined to the dart `p` of the crossing, and the strand between the ends `1` and `3` passes over
iff `o`. -/
def crossingCode (o : Bool) : TangleDiagram 4 :=
  TangleDiagram.ofTable 4 1 ![4, 5, 6, 7, 0, 1, 2, 3] (fun _ => o) 4 ![0, 1, 2, 3, 3, 0, 1, 2] 3

/-- Three arcs without crossings in a disk with six ends, joining the ends `0` and `1`, the ends
`2` and `5`, and the ends `3` and `4`; the base point lies in the region `1`, between the first
two arcs. -/
def threeArcs : TangleDiagram 6 :=
  TangleDiagram.ofTable 6 0 ![1, 0, 5, 4, 3, 2] Fin.elim0 4 ![0, 1, 2, 3, 2, 1] 1

/-- The standard diagram of the trefoil with three crossings, drawn and directed as the closure
of a braid with two strands that run upwards: at every crossing the strands arrive at the darts
`0` and `3` and leave at the darts `1` and `2`, and the strand through the darts `1` and `3`
passes over iff `b`.  So `trefoil true` is the right-handed trefoil and `trefoil false` the
left-handed one. -/
def trefoil (b : Bool) : OrientedTangleDiagram [] where
  toTangleDiagram := TangleDiagram.ofTable 0 3 ![9, 4, 7, 10, 1, 8, 11, 2, 5, 0, 3, 6]
    (fun _ => b) 5 ![0, 1, 2, 3, 2, 1, 4, 3, 4, 1, 0, 3] 3
  start := OrientedTangleDiagram.tableStart 0 3
    ![false, true, true, false, false, true, true, false, false, true, true, false]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := fun q => q.elim0
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- Two closed curves that cross twice, each passing over the other once: the first curve runs
through the darts `0` and `2` of both crossings, the second through the darts `1` and `3`. -/
def hopfCode : TangleDiagram 0 :=
  TangleDiagram.ofTable 0 2 ![6, 5, 4, 7, 2, 1, 0, 3] ![false, true] 4 ![0, 1, 2, 3, 3, 2, 1, 0] 0

/-- The Hopf link: the two closed curves of `hopfCode`, directed so that both crossings are
positive. -/
def hopf : OrientedTangleDiagram [] where
  toTangleDiagram := hopfCode
  start := Sum.elim (fun q => q.elim0)
    (fun y => ![![false, false, true, true], ![false, true, true, false]] y.1 y.2)
  start_pair := by decide
  start_opp := by decide
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The Hopf link with its second closed curve reversed: both crossings are negative. -/
def hopfRev : OrientedTangleDiagram [] where
  toTangleDiagram := hopfCode
  start := Sum.elim (fun q => q.elim0)
    (fun y => ![![false, true, true, false], ![false, false, true, true]] y.1 y.2)
  start_pair := by decide
  start_opp := by decide
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The standard diagram of the figure-eight knot with four crossings, with one of its two
directions. -/
def figureEight : OrientedTangleDiagram [] where
  toTangleDiagram := TangleDiagram.ofTable 0 4
    ![11, 12, 7, 6, 15, 8, 3, 2, 5, 14, 13, 0, 1, 10, 9, 4] (fun _ => true) 6
    ![0, 1, 2, 3, 2, 4, 0, 3, 0, 4, 5, 1, 2, 1, 5, 4] 3
  start := OrientedTangleDiagram.tableStart 0 4 ![false, true, true, false, false, true, true,
    false, false, false, true, true, false, false, true, true]
  start_pair := by decide
  start_opp := by decide
  start_outer := fun q => q.elim0
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The wiring diagram without marked points that consists of `n` closed curves. -/
def loopsArcs (n : ℕ) : ArcDiagram (Fin 0) (fun _ => 4) 0 where
  pair := id
  pair_pair := fun _ => rfl
  pair_ne := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  loops := n

/-- The diagram without ends and without crossings that consists of one closed curve: the
region `0` is the outside, where the boundary of the disk lies, and the region `1` the
inside. -/
def circleCode : TangleDiagram 0 where
  numCrossings := 0
  arcs := loopsArcs 1
  oddOver := Fin.elim0
  regions := 2
  region := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  base := fun _ => 0
  sides := fun _ => s(0, 1)
  isRegions := by
    unfold BarNatan.ArcDiagram.IsRegions
    decide +kernel

/-- The closed curve without crossings, run through counterclockwise if `ccw` is true, so that
its inside, the region `1`, lies on its left, and clockwise otherwise. -/
def circle (ccw : Bool) : OrientedTangleDiagram [] where
  toTangleDiagram := circleCode
  start := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  start_pair := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  start_opp := fun c => c.elim0
  start_outer := fun q => q.elim0
  left := fun _ => (if ccw then 1 else 0 : Fin 2)
  left_mem := fun _ => by
    show _ ∈ s((0 : Fin 2), 1)
    cases ccw <;> decide

/-- Two closed curves without crossings.  If `nested` is false they lie side by side: the
region `0` is the outside, where the boundary of the disk lies, and the regions `1` and `2` are
the insides of the two curves.  If `nested` is true the second curve lies inside the first: the
region `1` lies between the two curves and the region `2` inside both. -/
def circlesCode (nested : Bool) : TangleDiagram 0 where
  numCrossings := 0
  arcs := loopsArcs 2
  oddOver := Fin.elim0
  regions := 3
  region := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  base := fun _ => 0
  sides := ![s(0, 1), s(if nested then 1 else 0, 2)]
  isRegions := by
    unfold BarNatan.ArcDiagram.IsRegions
    revert nested
    decide +kernel

/-- Two closed curves without crossings, side by side or the second inside the first, both run
through counterclockwise: the inside of each lies on its left. -/
def circles (nested : Bool) : OrientedTangleDiagram [] where
  toTangleDiagram := circlesCode nested
  start := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  start_pair := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  start_opp := fun c => c.elim0
  start_outer := fun q => q.elim0
  left := (![1, 2] : Fin 2 → Fin 3)
  left_mem := by
    show ∀ l : Fin 2, (![1, 2] : Fin 2 → Fin 3) l ∈
      (![s(0, 1), s(if nested then 1 else 0, 2)] : Fin 2 → Sym2 (Fin 3)) l
    revert nested
    decide

/-- A strand across the disk and a closed curve without crossings in the region `r` beside it;
the regions `0` and `1` are those of the strand and the region `2` is the inside of the closed
curve. -/
def strandCircleCode (r : Fin 2) : TangleDiagram 2 where
  numCrossings := 0
  arcs := { pair := fun x => Sum.elim (fun q => Sum.inl (Fin.rev q)) (fun y => y.1.elim0) x,
            loops := 1 }
  oddOver := Fin.elim0
  regions := 3
  region := fun x => Sum.elim (fun q => Fin.castSucc q) (fun y => y.1.elim0) x
  base := fun _ => 1
  sides := fun _ => s(Fin.castSucc r, 2)
  isRegions := by
    unfold BarNatan.ArcDiagram.IsRegions
    revert r
    decide +kernel

/-- A strand across the disk, directed from the end `0` to the end `1`, and a closed curve in
the region `r` beside it, run through counterclockwise iff `ccw`. -/
def strandCircle (r : Fin 2) (ccw : Bool) : OrientedTangleDiagram [true, false] where
  toTangleDiagram := strandCircleCode r
  start := fun x => Sum.elim ![true, false] (fun y => y.1.elim0) x
  start_pair := by
    revert r
    decide
  start_opp := fun c => c.elim0
  start_outer := by
    revert r
    decide
  left := fun _ => (if ccw then 2 else Fin.castSucc r : Fin 3)
  left_mem := fun _ => by
    show _ ∈ s(Fin.castSucc r, (2 : Fin 3))
    revert r ccw
    decide

/-- A strand across the disk, directed from the end `0` to the end `1`, and beside it, in the
region `r`, a closed curve that crosses itself once: its two loops join the darts `0` and `1`
and the darts `2` and `3` of the crossing.  The regions `0` and `1` are those of the strand, and
the regions `2` and `3` are the insides of the two loops. -/
def strandCurl (r : Fin 2) : OrientedTangleDiagram [true, false] where
  toTangleDiagram := TangleDiagram.ofTable 2 1 ![1, 0, 3, 2, 5, 4] (fun _ => true) 4
    ![0, 1, Fin.castLE (by decide) r, 2, Fin.castLE (by decide) r, 3] 1 (by decide) (by decide)
    (by
      unfold BarNatan.ArcDiagram.IsRegions
      revert r
      decide +kernel)
  start := OrientedTangleDiagram.tableStart 2 1 ![true, false, true, false, false, true]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-! ### The record -/

/-- The string `↑↓↓↓↑↑` is the string of an oriented tangle diagram: three strands around a
triangle, of which one enters the disk at the end `0` and the two others at the ends `4` and
`5`. -/
theorem nonempty_example :
    Nonempty (OrientedTangleDiagram [true, false, false, false, true, true]) :=
  ⟨OrientedTangleDiagram.triangle 1 true false false⟩

/-- In the directed curl the arc from the end `0` arrives at the dart `0`, and the strand leaves
the crossing at the opposite dart `2`; it comes back at the dart `1` and leaves at the dart `3`,
towards the end `1`. -/
theorem kink_start (b : Bool) : (OrientedTangleDiagram.kink b true).start (Sum.inl 0) = true ∧
    (OrientedTangleDiagram.kink b true).start (Sum.inr ⟨(0 : Fin 1), (0 : Fin 4)⟩) = false ∧
    (OrientedTangleDiagram.kink b true).start (Sum.inr ⟨(0 : Fin 1), (2 : Fin 4)⟩) = true ∧
    (OrientedTangleDiagram.kink b true).start (Sum.inr ⟨(0 : Fin 1), (1 : Fin 4)⟩) = false ∧
    (OrientedTangleDiagram.kink b true).start (Sum.inr ⟨(0 : Fin 1), (3 : Fin 4)⟩) = true ∧
    (OrientedTangleDiagram.kink b true).start (Sum.inl 1) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every arc has exactly one end at which it starts, so the arcs pair the marked points at
which an arc starts with the others. -/
theorem card_start {s : List Bool} (T : OrientedTangleDiagram s) :
    (Finset.univ.filter fun x => T.start x = true).card =
      (Finset.univ.filter fun x => T.start x = false).card := by
  refine Finset.card_bij (fun x _ => T.arcs.pair x) (fun x hx => ?_) (fun x _ y _ h => ?_)
    (fun y hy => ⟨T.arcs.pair y, ?_, T.arcs.pair_pair y⟩)
  · rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, by rw [T.start_pair, hx.2]; rfl⟩
  · rw [← T.arcs.pair_pair x, h, T.arcs.pair_pair]
  · rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, by rw [T.start_pair, hy.2]; rfl⟩

/-- At every crossing two strands arrive and two leave, so a strand leaves at exactly half of the
darts. -/
theorem card_start_dart {s : List Bool} (T : OrientedTangleDiagram s) :
    (Finset.univ.filter fun y : Σ _ : Fin T.numCrossings, Fin 4 =>
      T.start (Sum.inr y) = true).card =
    (Finset.univ.filter fun y : Σ _ : Fin T.numCrossings, Fin 4 =>
      T.start (Sum.inr y) = false).card := by
  refine Finset.card_bij (fun y _ => ⟨y.1, y.2 + 2⟩) (fun y hy => ?_) (fun x _ y _ h => ?_)
    (fun y hy => ⟨⟨y.1, y.2 + 2⟩, ?_, ?_⟩)
  · rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, by rw [T.start_opp, hy.2]; rfl⟩
  · obtain ⟨c, p⟩ := x
    obtain ⟨c', p'⟩ := y
    simp only [Sigma.mk.injEq, heq_eq_eq, add_left_inj] at h
    rw [h.1, h.2]
  · rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, by rw [T.start_opp, hy.2]; rfl⟩
  · obtain ⟨c, p⟩ := y
    have h4 : ∀ q : Fin 4, q + 2 + 2 = q := by decide
    simp only [h4]

/-- Every strand enters the disk at one end and leaves it at another: as many ends are labelled
in as are labelled out. -/
theorem card_in_eq_card_out {s : List Bool} (T : OrientedTangleDiagram s) :
    (Finset.univ.filter fun q : Fin s.length => s.get q = true).card =
      (Finset.univ.filter fun q : Fin s.length => s.get q = false).card := by
  have h1 := card_start T
  have h2 := card_start_dart T
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
  rw [Finset.card_filter, Finset.card_filter] at h2
  simp only [T.start_outer] at h1
  rw [Finset.card_filter, Finset.card_filter]
  omega

/-- There is no oriented tangle diagram with two ends at both of which a strand enters, and none
whose string is `↑↑↓↑`. -/
theorem isEmpty_in_in : IsEmpty (OrientedTangleDiagram [true, true]) ∧
    IsEmpty (OrientedTangleDiagram [true, true, false, true]) :=
  ⟨⟨fun T => absurd (card_in_eq_card_out T) (by decide)⟩,
    ⟨fun T => absurd (card_in_eq_card_out T) (by decide)⟩⟩

/-- The string tells where the strands enter the disk: in every oriented tangle diagram with the
string `↑↓`, whatever it contains, the strand at the end `0` is directed into the disk and the
strand at the end `1` out of it, and the arc from the end `0` does not start at its other
end. -/
theorem start_in_out (T : OrientedTangleDiagram [true, false]) :
    T.start (Sum.inl (0 : Fin 2)) = true ∧ T.start (Sum.inl (1 : Fin 2)) = false ∧
      T.start (T.arcs.pair (Sum.inl (0 : Fin 2))) = false :=
  ⟨T.start_outer 0, T.start_outer 1, (T.start_pair _).trans (congrArg (!·) (T.start_outer 0))⟩

/-- The strands go straight through a crossing: the single crossing can be directed with a
string of four symbols iff opposite ends carry opposite symbols, so that each of the two strands
enters the disk at one of its ends and leaves it at the opposite end. -/
theorem exists_toTangleDiagram_eq_crossingCode (o s₀ s₁ s₂ s₃ : Bool) :
    (∃ T : OrientedTangleDiagram [s₀, s₁, s₂, s₃], T.toTangleDiagram = crossingCode o) ↔
      s₂ = !s₀ ∧ s₃ = !s₁ := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨D, st, h1, h2, h3, lf, h4⟩ := T
    subst hT
    have e0 := h1 (Sum.inl (0 : Fin 4))
    have e1 := h1 (Sum.inl (1 : Fin 4))
    have e2 := h1 (Sum.inl (2 : Fin 4))
    have e3 := h1 (Sum.inl (3 : Fin 4))
    have o0 := h2 (0 : Fin 1) (0 : Fin 4)
    have o1 := h2 (0 : Fin 1) (1 : Fin 4)
    have p : ∀ (o : Bool) (q : Fin 4), (crossingCode o).arcs.pair (Sum.inl q) =
        Sum.inr ⟨(0 : Fin 1), q⟩ := by
      decide +kernel
    rw [p, h3] at e0 e1 e2 e3
    have q0 : ((0 : Fin 4) + 2 : Fin 4) = 2 := rfl
    have q1 : ((1 : Fin 4) + 2 : Fin 4) = 3 := rfl
    rw [q0, e2, e0] at o0
    rw [q1, e3, e1] at o1
    exact ⟨Bool.not_inj o0, Bool.not_inj o1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨crossing o s₀ s₁, rfl⟩

/-- The directed crossings `crossing o a c` are the directions of `crossingCode o`. -/
theorem crossing_toTangleDiagram (o a c : Bool) :
    (crossing o a c).toTangleDiagram = crossingCode o :=
  rfl

/-- The string is read counterclockwise from the base point: the three arcs of `threeArcs` can
be directed with a string of six symbols iff the symbols at the two ends of each arc are
opposite.  So `↑↓↑↑↓↓` is a string of this diagram, and the same string read backwards,
`↓↓↑↑↓↑`, is not. -/
theorem exists_toTangleDiagram_eq_threeArcs (s₀ s₁ s₂ s₃ s₄ s₅ : Bool) :
    (∃ T : OrientedTangleDiagram [s₀, s₁, s₂, s₃, s₄, s₅], T.toTangleDiagram = threeArcs) ↔
      s₁ = !s₀ ∧ s₅ = !s₂ ∧ s₄ = !s₃ := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨D, st, h1, h2, h3, lf, h4⟩ := T
    subst hT
    have e0 := h1 (Sum.inl (0 : Fin 6))
    have e2 := h1 (Sum.inl (2 : Fin 6))
    have e3 := h1 (Sum.inl (3 : Fin 6))
    have p : threeArcs.arcs.pair (Sum.inl (0 : Fin 6)) = Sum.inl (1 : Fin 6) ∧
        threeArcs.arcs.pair (Sum.inl (2 : Fin 6)) = Sum.inl (5 : Fin 6) ∧
        threeArcs.arcs.pair (Sum.inl (3 : Fin 6)) = Sum.inl (4 : Fin 6) := by
      decide +kernel
    rw [p.1, h3, h3] at e0
    rw [p.2.1, h3, h3] at e2
    rw [p.2.2, h3, h3] at e3
    exact ⟨e0, e2, e3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨{ toTangleDiagram := threeArcs
             start := OrientedTangleDiagram.tableStart 6 0 ![s₀, !s₀, s₂, s₃, !s₃, !s₂]
             start_pair := by decide +revert
             start_opp := fun c => c.elim0
             start_outer := by decide +revert
             left := Fin.elim0
             left_mem := fun l => l.elim0 }, rfl⟩

/-- Forgetting the directions of the pictures in small disks gives the pictures without
directions. -/
theorem toTangleDiagram_values (b a c : Bool) (h : Equiv.Perm (Fin 3)) :
    (OrientedTangleDiagram.strand a).toTangleDiagram = TangleDiagram.strand ∧
    (OrientedTangleDiagram.kink b a).toTangleDiagram = TangleDiagram.kink b ∧
    (OrientedTangleDiagram.bigon a c).toTangleDiagram = TangleDiagram.bigon ∧
    (OrientedTangleDiagram.parallel a c).toTangleDiagram = TangleDiagram.parallel ∧
    (OrientedTangleDiagram.triangle h a b c).toTangleDiagram = TangleDiagram.triangle h ∧
    (OrientedTangleDiagram.triangle' h a b c).toTangleDiagram = TangleDiagram.triangle' h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The directions of the strands and of the closed curves -/

/-- An oriented diagram without ends with all its strands and closed curves run through
backwards. -/
def reverse (T : OrientedTangleDiagram []) : OrientedTangleDiagram [] where
  toTangleDiagram := T.toTangleDiagram
  start := fun x => !T.start x
  start_pair := fun x => by rw [T.start_pair]
  start_opp := fun c p => by rw [T.start_opp]
  start_outer := fun q => q.elim0
  left := fun l => Sym2.Mem.other' (T.left_mem l)
  left_mem := fun l => Sym2.other_mem' (T.left_mem l)

/-- Two records with the same diagram, the same directions of the strands and the same regions
on the left of the closed curves are equal. -/
theorem mk_congr {s : List Bool} {D : TangleDiagram s.length}
    {st st' : ArcEnd (Fin D.numCrossings) (fun _ => 4) s.length → Bool}
    {lf lf' : Fin D.arcs.loops → Fin D.regions} (h : st = st') (h' : lf = lf')
    {p1 p2 p3 p4 q1 q2 q3 q4} :
    OrientedTangleDiagram.mk D st p1 p2 p3 lf p4 =
      OrientedTangleDiagram.mk D st' q1 q2 q3 lf' q4 := by
  subst h h'
  rfl

/-- The strand, the curl and the picture of the second move with the directions fixed above
are the pictures between which the moves take place, directed away from the ends `0` and `1`. -/
theorem strand_eq (b : Bool) : strand = OrientedTangleDiagram.strand true ∧
    kink b = OrientedTangleDiagram.kink b true ∧ bigon = OrientedTangleDiagram.bigon true true := by
  have h1 : ∀ x : ArcEnd (Fin 0) (fun _ => 4) 2, Sum.elim ![true, false] (fun y => y.1.elim0) x =
      OrientedTangleDiagram.tableStart 2 0 ![true, false] x := by
    decide
  have h2 : ∀ x : ArcEnd (Fin 1) (fun _ => 4) 2,
      Sum.elim ![true, false] (fun y => ![false, false, true, true] y.2) x =
        OrientedTangleDiagram.tableStart 2 1 ![true, false, false, false, true, true] x := by
    decide
  have h3 : ∀ x : ArcEnd (Fin 2) (fun _ => 4) 4, Sum.elim ![true, true, false, false]
      (fun y => ![![false, false, true, true], ![false, false, true, true]] y.1 y.2) x =
        OrientedTangleDiagram.tableStart 4 2
          ![true, true, false, false, false, false, true, true, false, false, true, true] x := by
    decide
  exact ⟨mk_congr (funext h1) rfl, mk_congr (funext h2) rfl, mk_congr (funext h3) rfl⟩

/-- A knot diagram has exactly two directions: an oriented tangle diagram whose diagram is the
standard diagram of the trefoil is that diagram directed as the closure of a braid, or the same
run through backwards. -/
theorem eq_trefoil_or (b : Bool) (T : OrientedTangleDiagram [])
    (h : T.toTangleDiagram = (trefoil b).toTangleDiagram) :
    T = trefoil b ∨ T = reverse (trefoil b) := by
  obtain ⟨D, st, h1, h2, h3, lf, h4⟩ := T
  subst h
  have hl : ∀ lf' : Fin (trefoil b).arcs.loops → Fin (trefoil b).regions, lf = lf' :=
    fun lf' => funext fun l => l.elim0
  obtain ⟨t, rfl⟩ : ∃ t : Fin 12 → Bool, st = OrientedTangleDiagram.tableStart 0 3 t :=
    ⟨fun i => st ((TangleDiagram.pointEquiv 0 3).symm i), funext fun x =>
      congrArg st ((TangleDiagram.pointEquiv 0 3).symm_apply_apply x).symm⟩
  replace h1 : ∀ x : ArcEnd (Fin 3) (fun _ => 4) 0, OrientedTangleDiagram.tableStart 0 3 t
      ((trefoil true).arcs.pair x) = !OrientedTangleDiagram.tableStart 0 3 t x := h1
  replace h2 : ∀ (c : Fin 3) (p : Fin 4), OrientedTangleDiagram.tableStart 0 3 t
      (Sum.inr ⟨c, p + 2⟩) = !OrientedTangleDiagram.tableStart 0 3 t (Sum.inr ⟨c, p⟩) := h2
  have ht : t = ![t 0, t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8, t 9, t 10, t 11] := by
    funext i
    fin_cases i <;> rfl
  have key : ∀ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Bool, v9 = !v0 → v11 = !v9 → v6 = !v11 →
      v4 = !v6 → v1 = !v4 → v3 = !v1 → v10 = !v3 → v8 = !v10 → v5 = !v8 → v7 = !v5 → v2 = !v7 →
      (v0 = false ∧ v1 = true ∧ v2 = true ∧ v3 = false ∧ v4 = false ∧ v5 = true ∧ v6 = true ∧
        v7 = false ∧ v8 = false ∧ v9 = true ∧ v10 = true ∧ v11 = false) ∨
      (v0 = true ∧ v1 = false ∧ v2 = false ∧ v3 = true ∧ v4 = true ∧ v5 = false ∧ v6 = false ∧
        v7 = true ∧ v8 = true ∧ v9 = false ∧ v10 = false ∧ v11 = true) := by
    rintro v0 _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    cases v0 <;> decide
  rcases key (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 9) (t 10) (t 11)
    (h1 (Sum.inr ⟨0, 0⟩)) (h2 2 1) (h1 (Sum.inr ⟨2, 3⟩)) (h2 1 2) (h1 (Sum.inr ⟨1, 0⟩)) (h2 0 1)
    (h1 (Sum.inr ⟨0, 3⟩)) (h2 2 2) (h1 (Sum.inr ⟨2, 0⟩)) (h2 1 1) (h1 (Sum.inr ⟨1, 3⟩)) with
    ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ |
    ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  · rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] at ht
    subst ht
    obtain rfl := hl (trefoil b).left
    exact Or.inl rfl
  · rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] at ht
    subst ht
    obtain rfl := hl (reverse (trefoil b)).left
    refine Or.inr (mk_congr (s := []) (D := (trefoil b).toTangleDiagram)
      (funext fun x => ?_) rfl)
    rcases x with q | ⟨c, p⟩
    · exact q.elim0
    · cases b <;> revert c p <;> decide

/-- A closed curve without crossings has exactly two directions: the circle in a disk is run
through counterclockwise or clockwise, and these are different records. -/
theorem eq_circle_or (T : OrientedTangleDiagram []) (h : T.toTangleDiagram = circleCode) :
    (T = circle true ∨ T = circle false) ∧ circle true ≠ circle false := by
  refine ⟨?_, fun h => absurd (congrArg (fun U : OrientedTangleDiagram [] =>
    (Fintype.card (Fin U.regions), (Finset.univ.filter fun r : Fin U.regions =>
      ∃ l, U.left l = r ∧ U.base none = r).card)) h) (by decide)⟩
  obtain ⟨D, st, h1, h2, h3, lf, h4⟩ := T
  subst h
  have hst : st = fun x => x.elim Fin.elim0 fun y => y.1.elim0 :=
    funext fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0
  subst hst
  change Fin 1 → Fin 2 at lf
  change ∀ l : Fin 1, lf l ∈ s((0 : Fin 2), 1) at h4
  have h5 : lf = (fun _ => 0) ∨ lf = (fun _ => 1) := by
    have h6 := h4 0
    rw [Sym2.mem_iff] at h6
    rcases h6 with h6 | h6
    · exact Or.inl (funext fun l => by rw [Subsingleton.elim l 0, h6])
    · exact Or.inr (funext fun l => by rw [Subsingleton.elim l 0, h6])
  rcases h5 with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A closed curve beside a strand has exactly two directions, and the strand has the one that
the string prescribes: an oriented tangle diagram whose diagram is a strand and a closed curve
beside it is that diagram with the closed curve run through counterclockwise or clockwise. -/
theorem eq_strandCircle_or (r : Fin 2) (T : OrientedTangleDiagram [true, false])
    (h : T.toTangleDiagram = strandCircleCode r) :
    T = strandCircle r true ∨ T = strandCircle r false := by
  obtain ⟨D, st, h1, h2, h3, lf, h4⟩ := T
  subst h
  have hst : st = fun x => Sum.elim ![true, false] (fun y => y.1.elim0) x := funext fun x => by
    rcases x with q | y
    · rw [h3 q]
      match q with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · exact y.1.elim0
  subst hst
  change Fin 1 → Fin 3 at lf
  change ∀ l : Fin 1, lf l ∈ s(Fin.castSucc r, (2 : Fin 3)) at h4
  have h5 : lf = (fun _ => Fin.castSucc r) ∨ lf = (fun _ => 2) := by
    have h6 := h4 0
    rw [Sym2.mem_iff] at h6
    rcases h6 with h6 | h6
    · exact Or.inl (funext fun l => by rw [Subsingleton.elim l 0, h6])
    · exact Or.inr (funext fun l => by rw [Subsingleton.elim l 0, h6])
  rcases h5 with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A closed curve without crossings has exactly two directions: over a strand with a closed
curve beside it there are exactly two oriented tangle diagrams with the string `↑↓`. -/
theorem card_toTangleDiagram_eq_strandCircleCode (r : Fin 2) :
    Nat.card {T : OrientedTangleDiagram [true, false] // T.toTangleDiagram = strandCircleCode r} =
      2 := by
  refine Nat.card_eq_two_iff.2 ⟨⟨strandCircle r true, rfl⟩, ⟨strandCircle r false, rfl⟩,
    fun h => ?_, Set.eq_univ_of_forall fun T => ?_⟩
  · have h1 : strandCircle r true = strandCircle r false := congrArg Subtype.val h
    have h2 := congrArg (fun T : OrientedTangleDiagram [true, false] =>
      if h : 0 < T.arcs.loops then (T.left ⟨0, h⟩ : ℕ) else 0) h1
    clear h h1
    revert h2 r
    decide
  · rcases eq_strandCircle_or r T.1 T.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- The region on the left of a closed curve without crossings borders the curve: in every
oriented tangle diagram that is a strand with a closed curve beside it, in the region `r`, the
region on the other side of the strand is not the region on the left of the closed curve. -/
theorem left_strandCircle (r : Fin 2) (T : OrientedTangleDiagram [true, false])
    (h : T.toTangleDiagram = strandCircleCode r) (l : Fin T.arcs.loops) :
    (T.left l : ℕ) ≠ (Fin.rev r : ℕ) := by
  rcases eq_strandCircle_or r T h with rfl | rfl
  · clear h
    revert r
    decide
  · clear h
    revert r
    decide

/-- The record of the planar arc diagram that a tangle diagram is outside small disks around its
crossings. -/
def planarCode {k : ℕ} (V : TangleDiagram k) : PlanarArcCode (Fin V.numCrossings) (fun _ => 4) k :=
  .mk V.arcs V.regions V.region V.base V.sides V.isRegions

/-- The two regions that a closed curve without crossings separates are different, so the curve
has exactly two directions: the region on its left is one of the two, and the other one is a
different region. -/
theorem left_ne_other {s : List Bool} (T : OrientedTangleDiagram s) (l : Fin T.arcs.loops) :
    ¬ (T.sides l).IsDiag ∧ T.left l ∈ T.sides l ∧ Sym2.Mem.other' (T.left_mem l) ≠ T.left l :=
  ⟨(planarCode T.toTangleDiagram).not_isDiag_sides l, T.left_mem l,
    Sym2.other_eq_other' (T.left_mem l) ▸
      Sym2.other_ne ((planarCode T.toTangleDiagram).not_isDiag_sides l) (T.left_mem l)⟩

/-- The marked points of a diagram that lie on the strands from the ends in `E`, at most `m`
steps away from these ends, a step leading along an arc or through a crossing to the opposite
dart. -/
def reached {n k : ℕ} (A : ArcDiagram (Fin n) (fun _ => 4) k) (E : Finset (Fin k)) :
    ℕ → Finset (ArcEnd (Fin n) (fun _ => 4) k)
  | 0 => E.image Sum.inl
  | m + 1 => reached A E m ∪ (reached A E m).image A.pair ∪
      (reached A E m).image (Sum.map id fun y => ⟨y.1, y.2 + 2⟩)

/-- The directions of the strands are determined along the strands: two assignments of
directions that obey the laws of an oriented tangle diagram along the arcs and at the crossings
and agree at the ends in `E` agree at all marked points on the strands from these ends. -/
theorem start_eq_of_reached {n k : ℕ} {A : ArcDiagram (Fin n) (fun _ => 4) k}
    {f g : ArcEnd (Fin n) (fun _ => 4) k → Bool} (hf : ∀ x, f (A.pair x) = !f x)
    (hf' : ∀ (c : Fin n) (p : Fin 4), f (Sum.inr ⟨c, p + 2⟩) = !f (Sum.inr ⟨c, p⟩))
    (hg : ∀ x, g (A.pair x) = !g x)
    (hg' : ∀ (c : Fin n) (p : Fin 4), g (Sum.inr ⟨c, p + 2⟩) = !g (Sum.inr ⟨c, p⟩))
    (E : Finset (Fin k)) (hE : ∀ q ∈ E, f (Sum.inl q) = g (Sum.inl q)) (m : ℕ)
    (x : ArcEnd (Fin n) (fun _ => 4) k) (hx : x ∈ reached A E m) : f x = g x := by
  induction m generalizing x with
  | zero =>
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    exact hE q hq
  | succ m ih =>
    simp only [reached, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · exact ih x hx
    · rw [hf, hg, ih y hy]
    · rcases y with q | ⟨c, p⟩
      · exact ih _ hy
      · exact (hf' c p).trans ((congrArg (!·) (ih _ hy)).trans (hg' c p).symm)

/-- The string fixes the directions of an oriented tangle diagram in which every marked point
lies on a strand from an end and which has no closed curves without crossings: two records
with the same diagram without directions are then equal. -/
theorem eq_of_toTangleDiagram_eq {s : List Bool} {L M : OrientedTangleDiagram s}
    (h : L.toTangleDiagram = M.toTangleDiagram) (h0 : L.arcs.loops = 0) (m : ℕ)
    (hm : reached L.arcs Finset.univ m = Finset.univ) : L = M := by
  obtain ⟨D, st, p1, p2, p3, lf, p4⟩ := L
  obtain ⟨D', st', p1', p2', p3', lf', p4'⟩ := M
  have h : D = D' := h
  subst h
  exact mk_congr (funext fun x => start_eq_of_reached p1 p2 p1' p2' Finset.univ
    (fun q _ => (p3 q).trans (p3' q).symm) m x (hm ▸ Finset.mem_univ x))
    (funext fun l => (Fin.cast h0 l).elim0)

/-! ### Signs of crossings -/

/-- The sign of a crossing is `1` or `-1`. -/
theorem sign_eq {s : List Bool} (T : OrientedTangleDiagram s) (c : Fin T.numCrossings) :
    T.sign c = 1 ∨ T.sign c = -1 := by
  unfold OrientedTangleDiagram.sign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A crossing at which both strands are directed away from the ends `0` and `1`, towards the
darts `0` and `1`, is positive when the strand through the darts `0` and `2` is over: turning
that strand counterclockwise by a quarter turn gives the direction of the other. -/
theorem sign_crossing : (crossing false true true).sign (0 : Fin 1) = 1 ∧
    (crossing true true true).sign (0 : Fin 1) = -1 := by
  decide

/-- Changing a crossing changes its sign; so does reversing one of the two strands, while
reversing both strands does not change the sign. -/
theorem sign_crossing_symm : ∀ o a c : Bool,
    (crossing (!o) a c).sign (0 : Fin 1) = -(crossing o a c).sign (0 : Fin 1) ∧
    (crossing o (!a) c).sign (0 : Fin 1) = -(crossing o a c).sign (0 : Fin 1) ∧
    (crossing o a (!c)).sign (0 : Fin 1) = -(crossing o a c).sign (0 : Fin 1) ∧
    (crossing o (!a) (!c)).sign (0 : Fin 1) = (crossing o a c).sign (0 : Fin 1) := by
  decide

/-- The crossing of the curl whose strand passes first over and then under is positive, the
other one is negative, whichever way the strand is directed. -/
theorem sign_kink : ∀ a : Bool, (OrientedTangleDiagram.kink false a).sign (0 : Fin 1) = 1 ∧
    (OrientedTangleDiagram.kink true a).sign (0 : Fin 1) = -1 := by
  decide

/-- The two crossings of the picture of the second move have opposite signs, however the
strands are directed: the first is positive iff the two strands run the same way. -/
theorem sign_bigon : ∀ a c : Bool,
    (OrientedTangleDiagram.bigon a c).sign (0 : Fin 2) = (if a = c then 1 else -1) ∧
    (OrientedTangleDiagram.bigon a c).sign (1 : Fin 2) = (if a = c then -1 else 1) := by
  decide

/-- The numbers of negative and of positive crossings of the pictures in small disks and of a
single crossing. -/
theorem numNegative_values : ∀ a c : Bool,
    (OrientedTangleDiagram.strand a).numNegative = 0 ∧
    (OrientedTangleDiagram.kink true a).numNegative = 1 ∧
    (OrientedTangleDiagram.kink false a).numNegative = 0 ∧
    (OrientedTangleDiagram.bigon a c).numNegative = 1 ∧
    (OrientedTangleDiagram.parallel a c).numNegative = 0 ∧
    (crossing false true true).numNegative = 0 ∧ (crossing false true false).numNegative = 1 := by
  decide

/-- The numbers of positive crossings of the same diagrams. -/
theorem numPositive_values : ∀ a c : Bool,
    (OrientedTangleDiagram.strand a).numPositive = 0 ∧
    (OrientedTangleDiagram.kink true a).numPositive = 0 ∧
    (OrientedTangleDiagram.kink false a).numPositive = 1 ∧
    (OrientedTangleDiagram.bigon a c).numPositive = 1 ∧
    (OrientedTangleDiagram.parallel a c).numPositive = 0 ∧
    (crossing false true true).numPositive = 1 ∧ (crossing false true false).numPositive = 0 := by
  decide

/-- The right-handed trefoil has three positive crossings and no negative crossing, and the
left-handed trefoil has three negative crossings and no positive crossing. -/
theorem trefoil_values : (trefoil true).numPositive = 3 ∧ (trefoil true).numNegative = 0 ∧
    (trefoil false).numPositive = 0 ∧ (trefoil false).numNegative = 3 := by
  decide

/-- Both crossings of the Hopf link are positive, and both are negative when one of its two
closed curves is reversed. -/
theorem hopf_values : hopf.numPositive = 2 ∧ hopf.numNegative = 0 ∧
    hopfRev.numPositive = 0 ∧ hopfRev.numNegative = 2 := by
  decide

/-- The figure-eight knot has two positive and two negative crossings. -/
theorem figureEight_values : figureEight.sign (0 : Fin 4) = 1 ∧ figureEight.sign (1 : Fin 4) = 1 ∧
    figureEight.sign (2 : Fin 4) = -1 ∧ figureEight.sign (3 : Fin 4) = -1 ∧
    figureEight.numPositive = 2 ∧ figureEight.numNegative = 2 := by
  decide

/-- Every crossing is negative or positive. -/
theorem numNegative_add_numPositive {s : List Bool} (T : OrientedTangleDiagram s) :
    T.numNegative + T.numPositive = T.numCrossings := by
  unfold OrientedTangleDiagram.numNegative OrientedTangleDiagram.numPositive
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h : ∀ c : Fin T.numCrossings,
      ((if T.sign c = -1 then 1 else 0) + (if T.sign c = 1 then 1 else 0) : ℕ) = 1 := fun c => by
    rcases sign_eq T c with h | h <;> rw [h] <;> decide
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- The sum of the signs of the crossings is the number of positive crossings minus the number of
negative ones. -/
theorem sum_sign {s : List Bool} (T : OrientedTangleDiagram s) :
    ∑ c, T.sign c = (T.numPositive : ℤ) - T.numNegative := by
  unfold OrientedTangleDiagram.numNegative OrientedTangleDiagram.numPositive
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases sign_eq T c with h | h <;> rw [h] <;> decide

/-- Running a diagram backwards changes no sign: the numbers of negative and of positive
crossings of a diagram without ends and of the same diagram run through backwards agree. -/
theorem numNegative_reverse (T : OrientedTangleDiagram []) :
    (reverse T).numNegative = T.numNegative ∧ (reverse T).numPositive = T.numPositive := by
  have h : (reverse T).sign = T.sign := funext fun c => by
    change (if ((!T.start (Sum.inr ⟨c, 0⟩)) == !T.start (Sum.inr ⟨c, 1⟩)) != T.oddOver c
      then (1 : ℤ) else -1) = if (T.start (Sum.inr ⟨c, 0⟩) == T.start (Sum.inr ⟨c, 1⟩)) !=
        T.oddOver c then (1 : ℤ) else -1
    cases T.start (Sum.inr ⟨c, 0⟩) <;> cases T.start (Sum.inr ⟨c, 1⟩) <;> rfl
  unfold OrientedTangleDiagram.numNegative OrientedTangleDiagram.numPositive
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The moves and the signs: the first move removes one crossing, negative or positive; the
second removes one negative and one positive crossing; the third changes neither number. -/
theorem numNegative_moves : (∀ a c : Bool,
      (OrientedTangleDiagram.bigon a c).numNegative =
        (OrientedTangleDiagram.parallel a c).numNegative + 1 ∧
      (OrientedTangleDiagram.bigon a c).numPositive =
        (OrientedTangleDiagram.parallel a c).numPositive + 1) ∧
    ∀ (h : Equiv.Perm (Fin 3)) (a b c : Bool),
      (OrientedTangleDiagram.triangle h a b c).numNegative =
        (OrientedTangleDiagram.triangle' h a b c).numNegative ∧
      (OrientedTangleDiagram.triangle h a b c).numPositive =
        (OrientedTangleDiagram.triangle' h a b c).numPositive := by
  decide

/-! ### Records of one diagram -/

/-- Being records of one oriented tangle diagram is an equivalence relation. -/
theorem iso_equivalence {s : List Bool} :
    Equivalence (OrientedTangleDiagram.Iso (s := s)) :=
  ⟨OrientedTangleDiagram.Iso.refl, OrientedTangleDiagram.Iso.symm,
    OrientedTangleDiagram.Iso.trans⟩

/-- The directed curl with the darts of its crossing renumbered by a quarter turn: the strand
through the darts `1` and `3` passes over iff `b` is false. -/
def kinkRot (b a : Bool) : OrientedTangleDiagram [a, !a] where
  toTangleDiagram := TangleDiagram.ofTable 2 1 ![3, 2, 1, 0, 5, 4] (fun _ => !b) 3
    ![0, 1, 0, 1, 0, 2] 1
  start := OrientedTangleDiagram.tableStart 2 1 ![a, !a, a, !a, !a, a]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- Renumbering the darts of the crossing of the directed curl by a quarter turn gives a record
of the same oriented diagram: the other of the two strands through the crossing is then the one
through the darts `1` and `3`, and the directions and the regions are carried along. -/
theorem kink_iso_kinkRot (b a : Bool) : (OrientedTangleDiagram.kink b a).Iso (kinkRot b a) := by
  refine ⟨Equiv.refl (Fin 1), fun _ => 1, Equiv.refl (Fin 0), Equiv.refl (Fin 3), ?_⟩
  revert b a
  decide

/-- The trefoil `trefoil b` with its crossings renumbered cyclically, the darts of its crossings
`0` and `2` renumbered by a quarter turn and by a half turn, and its regions renamed. -/
def trefoilRenumbered (b : Bool) : OrientedTangleDiagram [] where
  toTangleDiagram := TangleDiagram.ofTable 0 3 ![4, 10, 9, 5, 0, 3, 8, 11, 6, 2, 1, 7]
    ![b, !b, b] 5 ![3, 1, 2, 0, 1, 3, 0, 4, 4, 0, 2, 1] 1
  start := OrientedTangleDiagram.tableStart 0 3
    ![true, false, false, true, false, false, true, true, false, true, true, false]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := fun q => q.elim0
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- A record of the trefoil with the crossings, the darts and the regions numbered differently
is a record of the same oriented diagram. -/
theorem trefoil_iso_trefoilRenumbered (b : Bool) : (trefoil b).Iso (trefoilRenumbered b) := by
  refine ⟨finRotate 3, ![1, 0, 2], Equiv.refl (Fin 0),
    (⟨![3, 0, 4, 1, 2], ![1, 3, 4, 0, 2], by decide, by decide⟩ : Fin 5 ≃ Fin 5), ?_⟩
  revert b
  decide

/-- The closed curve `circle ccw` with the names of its two regions exchanged: the region `1`
is the outside and the region `0` the inside. -/
def circleRenamed (ccw : Bool) : OrientedTangleDiagram [] where
  numCrossings := 0
  arcs := loopsArcs 1
  oddOver := Fin.elim0
  regions := 2
  region := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  base := fun _ => 1
  sides := fun _ => s(0, 1)
  isRegions := by
    unfold BarNatan.ArcDiagram.IsRegions
    decide +kernel
  start := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  start_pair := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  start_opp := fun c => c.elim0
  start_outer := fun q => q.elim0
  left := fun _ => (if ccw then 0 else 1 : Fin 2)
  left_mem := fun _ => by
    show _ ∈ s((0 : Fin 2), 1)
    cases ccw <;> decide

/-- The names of the regions do not matter: the closed curve with the names of its two regions
exchanged is a record of the same oriented diagram, the inside being on the left in both or in
neither. -/
theorem circle_iso_circleRenamed (ccw : Bool) : (circle ccw).Iso (circleRenamed ccw) := by
  refine ⟨Equiv.refl (Fin 0), Fin.elim0, Equiv.refl (Fin 1), Equiv.swap (0 : Fin 2) (1 : Fin 2), ?_⟩
  revert ccw
  decide

/-- Records of one diagram have the same number of crossings, of closed curves without
crossings and of regions. -/
theorem iso_numCrossings {s : List Bool} {T T' : OrientedTangleDiagram s} (h : T.Iso T') :
    T.numCrossings = T'.numCrossings ∧ T.arcs.loops = T'.arcs.loops ∧
      T.regions = T'.regions := by
  obtain ⟨e, r, eL, eR, -⟩ := h
  exact ⟨by simpa using Fintype.card_congr e, by simpa using Fintype.card_congr eL,
    by simpa using Fintype.card_congr eR⟩

/-- Records of one diagram have the same signs at the crossings that correspond. -/
theorem iso_sign {s : List Bool} {T T' : OrientedTangleDiagram s} (h : T.Iso T') :
    ∃ e : Fin T.numCrossings ≃ Fin T'.numCrossings, ∀ c, T'.sign (e c) = T.sign c := by
  obtain ⟨e, r, -, -, -, h2, h3, -⟩ := h
  refine ⟨e, fun c => ?_⟩
  have hq : ∀ p q : Fin 4, p + r c = q →
      T'.start (Sum.inr ⟨e c, q⟩) = T.start (Sum.inr ⟨c, p⟩) :=
    fun p q hpq => hpq ▸ h3 (Sum.inr ⟨c, p⟩)
  have e2 : T.start (Sum.inr ⟨c, 2⟩) = !T.start (Sum.inr ⟨c, 0⟩) := T.start_opp c 0
  have e3 : T.start (Sum.inr ⟨c, 3⟩) = !T.start (Sum.inr ⟨c, 1⟩) := T.start_opp c 1
  have ho := h2 c
  have ha : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  unfold OrientedTangleDiagram.sign
  rcases ha (r c) with hr | hr | hr | hr <;> rw [hr] at hq ho
  · rw [ho, hq 0 0 (by decide), hq 1 1 (by decide)]
    simp
  · rw [ho, hq 3 0 (by decide), hq 0 1 (by decide), e3]
    cases T.start (Sum.inr ⟨c, 0⟩) <;> cases T.start (Sum.inr ⟨c, 1⟩) <;>
      cases T.oddOver c <;> rfl
  · rw [ho, hq 2 0 (by decide), hq 3 1 (by decide), e2, e3]
    cases T.start (Sum.inr ⟨c, 0⟩) <;> cases T.start (Sum.inr ⟨c, 1⟩) <;>
      cases T.oddOver c <;> rfl
  · rw [ho, hq 1 0 (by decide), hq 2 1 (by decide), e2]
    cases T.start (Sum.inr ⟨c, 0⟩) <;> cases T.start (Sum.inr ⟨c, 1⟩) <;>
      cases T.oddOver c <;> rfl

/-- Records of one diagram have the same numbers of negative and of positive crossings. -/
theorem iso_numNegative {s : List Bool} {T T' : OrientedTangleDiagram s} (h : T.Iso T') :
    T.numNegative = T'.numNegative ∧ T.numPositive = T'.numPositive := by
  obtain ⟨e, he⟩ := iso_sign h
  unfold OrientedTangleDiagram.numNegative OrientedTangleDiagram.numPositive
  constructor
  · refine Finset.card_bij (fun c _ => e c) (fun c hc => ?_)
      (fun _ _ _ _ hcc => e.injective hcc) fun c' hc' => ⟨e.symm c', ?_, e.apply_symm_apply c'⟩
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, (he c).trans hc.2⟩
    · rw [Finset.mem_filter] at hc' ⊢
      exact ⟨Finset.mem_univ _, by rw [← he, e.apply_symm_apply]; exact hc'.2⟩
  · refine Finset.card_bij (fun c _ => e c) (fun c hc => ?_)
      (fun _ _ _ _ hcc => e.injective hcc) fun c' hc' => ⟨e.symm c', ?_, e.apply_symm_apply c'⟩
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, (he c).trans hc.2⟩
    · rw [Finset.mem_filter] at hc' ⊢
      exact ⟨Finset.mem_univ _, by rw [← he, e.apply_symm_apply]; exact hc'.2⟩

/-- Records of one diagram have corresponding regions at the base points of the small disks
around their crossings, which the relation does not mention: the base point of the small disk
around a crossing lies on the piece of its boundary that ends at the dart `0`, and a renumbering
of the darts by `r c` moves it to the piece that ended at the dart `-r c`. -/
theorem iso_base {s : List Bool} {T T' : OrientedTangleDiagram s} (h : T.Iso T') :
    ∃ (e : Fin T.numCrossings ≃ Fin T'.numCrossings) (r : Fin T.numCrossings → Fin 4)
      (eR : Fin T.regions ≃ Fin T'.regions),
      (∀ x, T'.region (TangleDiagram.relabel e r x) = eR (T.region x)) ∧
      ∀ c, T'.base (some (e c)) = eR (T.region (Sum.inr ⟨c, -r c⟩)) ∧
        T.base (some c) = T.region (Sum.inr ⟨c, 0⟩) := by
  obtain ⟨e, r, -, eR, -, -, -, h4, -⟩ := h
  refine ⟨e, r, eR, h4, fun c => ⟨?_, ((planarCode T.toTangleDiagram).region_base.2 c 0 rfl).symm⟩⟩
  have h1 := h4 (Sum.inr ⟨c, -r c⟩)
  have h2 : TangleDiagram.relabel e r (Sum.inr ⟨c, -r c⟩ : ArcEnd _ (fun _ => 4) s.length) =
      Sum.inr ⟨e c, 0⟩ := by
    simp [TangleDiagram.relabel]
  rw [h2] at h1
  rw [← h1]
  exact ((planarCode T'.toTangleDiagram).region_base.2 (e c) 0 rfl).symm

/-- The two directed curls, whose crossings have opposite signs, are not records of one
diagram, and neither are the right-handed and the left-handed trefoil. -/
theorem kink_not_iso (a : Bool) :
    ¬ (OrientedTangleDiagram.kink true a).Iso (OrientedTangleDiagram.kink false a) ∧
    ¬ (trefoil true).Iso (trefoil false) := by
  have key : ∀ a : Bool, (OrientedTangleDiagram.kink true a).numNegative ≠
      (OrientedTangleDiagram.kink false a).numNegative := by decide
  exact ⟨fun h => key a (iso_numNegative h).1,
    fun h => absurd (iso_numNegative h).1 (by decide)⟩

/-- Reversing one of the two closed curves of the Hopf link gives another oriented tangle
diagram: the two records have the same diagram without directions and are not records of one
oriented diagram. -/
theorem hopf_not_iso : hopf.toTangleDiagram = hopfRev.toTangleDiagram ∧ ¬ hopf.Iso hopfRev :=
  ⟨rfl, fun h => absurd (iso_numNegative h).1 (by decide)⟩

/-- The closed curve without crossings run through counterclockwise and the same curve run
through clockwise have the same diagram without directions and are not records of one oriented
diagram: the region on the left of the curve is its inside for the one and its outside, where
the boundary of the disk lies, for the other. -/
theorem circle_not_iso : (circle true).toTangleDiagram = (circle false).toTangleDiagram ∧
    ¬ (circle true).Iso (circle false) := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨e, r, eL, eR, -, -, -, -, hb, -, hl⟩ := h
  have h0 : (0 : Fin 2) = eR (0 : Fin 2) := hb
  have h1 : (0 : Fin 2) = eR (1 : Fin 2) := hl (0 : Fin 1)
  exact absurd (eR.injective (h0.symm.trans h1)) (show (0 : Fin 2) ≠ 1 by decide)

/-- Two closed curves side by side and two closed curves one inside the other have the same
arcs and are not records of one diagram: the regions tell them apart. -/
theorem circles_not_iso : (circles false).arcs = (circles true).arcs ∧
    ¬ (circles false).Iso (circles true) := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨e, r, eL, eR, -, -, -, -, hb, hs, -⟩ := h
  have h0 : (0 : Fin 3) = eR (0 : Fin 3) := hb
  have key : ∀ l : Fin 2, (0 : Fin 3) ∈ (circles true).sides (eL l) := fun l => by
    rw [hs l, h0]
    refine Sym2.mem_map.2 ⟨(0 : Fin 3), ?_, rfl⟩
    show (0 : Fin 3) ∈ (![s(0, 1), s(0, 2)] : Fin 2 → Sym2 (Fin 3)) l
    revert l
    decide
  obtain ⟨l, hl⟩ := eL.surjective (1 : Fin 2)
  have h1 := key l
  rw [hl] at h1
  exact absurd h1 (show (0 : Fin 3) ∉ s((1 : Fin 3), 2) by decide)

/-- The regions place a group of crossings that is not joined to the rest: the closed curve
with one crossing on one side of a strand and the same curve on the other side have the same
arcs, over strands and directions, and are not records of one diagram. -/
theorem strandCurl_not_iso : (strandCurl 0).arcs = (strandCurl 1).arcs ∧
    (strandCurl 0).start = (strandCurl 1).start ∧ ¬ (strandCurl 0).Iso (strandCurl 1) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  obtain ⟨e, r, eL, eR, -, -, -, hreg, -⟩ := h
  have h0 : (0 : Fin 4) = eR (0 : Fin 4) := hreg (Sum.inl (0 : Fin 2))
  have h1 : (strandCurl 1).region (Sum.inr ⟨e (0 : Fin 1), (0 : Fin 4) + r (0 : Fin 1)⟩) =
      eR (0 : Fin 4) := hreg (Sum.inr ⟨(0 : Fin 1), (0 : Fin 4)⟩)
  have key : ∀ (c : Fin 1) (q : Fin 4), ((strandCurl 1).region (Sum.inr ⟨c, q⟩) : ℕ) ≠ 0 := by
    decide
  exact key _ _ (congrArg Fin.val (h1.trans h0.symm))

/-! ### Placing oriented tangle diagrams into the holes of an oriented planar arc diagram -/

/-- An oriented tangle diagram is recovered from the oriented planar arc diagram that it is
outside small disks around its crossings, from the directions of the strands at its darts and
from its over strands. -/
theorem ofOutside_outside {s : List Bool} (T : OrientedTangleDiagram s) :
    OrientedTangleDiagram.ofOutside (fun c p => T.start (Sum.inr ⟨c, p⟩)) T.start_opp T.outside
      T.oddOver = T := by
  obtain ⟨D, st, h1, h2, h3, lf, h4⟩ := T
  refine mk_congr (funext fun x => ?_) rfl
  rcases x with q | ⟨c, p⟩
  · exact (h3 q).symm
  · rfl

/-- Conversely, the diagram with a given outside, given directions at the darts and given over
strands is, outside small disks around its crossings, the given oriented planar arc diagram. -/
theorem outside_ofOutside {s : List Bool} {n : ℕ} (st : Fin n → Fin 4 → Bool)
    (hst : ∀ c p, st c (p + 2) = !st c p)
    (F : OrientedPlanarArcCode (Fin n) (fun c => dartString (st c)) s) (oddOver : Fin n → Bool) :
    (OrientedTangleDiagram.ofOutside st hst F oddOver).outside = F :=
  rfl

/-- The wiring diagram with two ends and one hole with two marked points in which the end `0`
is joined to the marked point `1` of the hole and the end `1` to its marked point `0`. -/
def turnArcs : ArcDiagram (Fin 1) (fun _ => 2) 2 where
  pair := fun x => Sum.elim (fun q => Sum.inr ⟨0, Fin.rev q⟩) (fun y => Sum.inl (Fin.rev y.2)) x
  loops := 0

/-- The disk with two ends and one hole with two marked points that is turned by a half turn:
its arcs are those of `turnArcs`, and the base point of the hole lies on the side opposite to the
base point of the disk.  The strand through the hole is directed from the end `0` to the end `1`
iff `a`. -/
def turn (a : Bool) : OrientedPlanarArcCode (Fin 1) (fun _ => [!a, a]) [a, !a] :=
  .mk (.mk turnArcs 2 (fun x => Sum.elim (fun q => q) (fun y => y.2) x)
    (fun c => c.elim 1 fun _ => 0) Fin.elim0) Fin.elim0 (fun l => l.elim0)

/-- A strand with a curl on the other side than in `BarNatan.TangleDiagram.kink`, directed from
the end `0` to the end `1`: the strand runs through the crossing from the dart `0` to the dart
`2`, comes back to it at the dart `3` and leaves at the dart `1`.  The curl lies in the region
`1`, on the side of the base point, and the region `2` is its inside. -/
def kinkLeft (b : Bool) : OrientedTangleDiagram [true, false] where
  toTangleDiagram := TangleDiagram.ofTable 2 1 ![2, 3, 0, 1, 5, 4] (fun _ => b) 3
    ![0, 1, 1, 0, 1, 2] 1
  start := OrientedTangleDiagram.tableStart 2 1 ![true, false, false, true, true, false]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The curl `kink b false` seen in the disk turned by a half turn, without directions. -/
def turnKinkCode : TangleDiagram 2 :=
  TangleDiagram.ofTable 2 1 ![5, 2, 1, 4, 3, 0] (fun _ => false) 3 ![1, 0, 1, 0, 2, 0] 0

set_option maxRecDepth 100000 in
/-- Placing the curl into the disk turned by a half turn has a result that is a record of the
curl on the other side of the strand. -/
theorem exists_isActOriented_turn_kink (b : Bool) :
    ∃ U, (turn true).IsActOriented (fun _ => OrientedTangleDiagram.kink (!b) false) U ∧
      U.Iso (kinkLeft b) := by
  refine ⟨_, ⟨.mk (planarCode turnKinkCode) Fin.elim0 (fun l => l.elim0)
      (by revert b; decide),
    ⟨ArcDiagram.ext (by revert b; decide) (by revert b; decide),
      Sum.elim (fun a : Fin 2 => (![1, 0] : Fin 2 → Fin 3) a)
        (fun y : (_ : Fin 1) × Fin 3 => y.2), ?_, ?_⟩, rfl⟩,
    Equiv.refl (Fin 1), fun _ => 1, Equiv.refl (Fin 0), Equiv.swap (0 : Fin 3) (1 : Fin 3), ?_⟩
  · refine ⟨fun r : Fin 3 => ⟨Sum.inr ⟨(0 : Fin 1), r⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      cases b <;> decide +kernel
  · unfold OrientedPlanarArcCode.IsLeftGluing
    cases b <;> decide +kernel
  · cases b <;> decide +kernel

/-- A strand placed into the disk turned by a half turn gives the strand run the other way. -/
theorem exists_isActOriented_turn_strand :
    ∃ U, (turn true).IsActOriented (fun _ => OrientedTangleDiagram.strand false) U ∧
      U.Iso (OrientedTangleDiagram.strand true) := by
  refine ⟨_, ⟨.mk (planarCode TangleDiagram.strand) Fin.elim0 (fun l => l.elim0) (by decide),
    ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 2 => a) (fun y : (_ : Fin 1) × Fin 2 => Fin.rev y.2), ?_, ?_⟩, rfl⟩,
    Equiv.refl (Fin 0), Fin.elim0, Equiv.refl (Fin 0), Equiv.refl (Fin 2), ?_⟩
  · refine ⟨fun r : Fin 2 => ⟨Sum.inl r, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      decide +kernel
  · unfold OrientedPlanarArcCode.IsLeftGluing
    decide +kernel
  · decide +kernel

/-- The wiring diagram without ends with one hole with two marked points, which are joined by
an arc. -/
def closeUpArcs : ArcDiagram (Fin 1) (fun _ => 2) 0 where
  pair := fun x => Sum.elim (fun q => Sum.inl q) (fun y => Sum.inr ⟨y.1, Fin.rev y.2⟩) x
  loops := 0

/-- The disk without ends with one hole with two marked points, which are joined by an arc
that leaves the hole at its marked point `0` and enters it at its marked point `1`.  The arc
and the hole enclose the region `1`, which borders the piece of the boundary of the hole from
the marked point `0` to the marked point `1` when `short` is true, so that the arc turns
counterclockwise around it, and the other piece, with the base point, otherwise, so that the arc
turns clockwise around the hole. -/
def closeUp (short : Bool) : OrientedPlanarArcCode (Fin 1) (fun _ => [false, true]) [] :=
  .mk (.mk closeUpArcs 2
      (fun x => Sum.elim (fun _ => 0) (fun y => if short then ⟨y.2, y.2.isLt⟩ else Fin.rev y.2) x)
      (fun c => if short then 0 else c.elim 0 fun _ => 1) Fin.elim0
      (by cases short <;> (unfold ArcDiagram.IsRegions; decide)))
    Fin.elim0 (fun l => l.elim0)

/-- Closing up a strand gives a closed curve without crossings that is directed as the strand
and the arc are: counterclockwise exactly when the arc turns counterclockwise around the region
that it encloses with the hole. -/
theorem exists_isActOriented_closeUp_strand (short : Bool) :
    ∃ U, (closeUp short).IsActOriented (fun _ => OrientedTangleDiagram.strand false) U ∧
      U.Iso (circle short) := by
  refine ⟨_, ⟨.mk (planarCode circleCode) (fun _ => (if short then 1 else 0 : Fin 2))
      (fun _ => by
        show _ ∈ s((0 : Fin 2), 1)
        cases short <;> decide) (by decide),
    ⟨ArcDiagram.ext (fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0))
        (by revert short; decide),
      Sum.elim (fun a : Fin 2 => a)
        (fun y : (_ : Fin 1) × Fin 2 => if short then Fin.rev y.2 else y.2), ?_, ?_⟩, rfl⟩,
    Equiv.refl (Fin 0), Fin.elim0, Equiv.refl (Fin 1), Equiv.refl (Fin 2), ?_⟩
  · refine ⟨fun r : Fin 2 => ⟨Sum.inl r, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      cases short <;> decide +kernel
  · unfold OrientedPlanarArcCode.IsLeftGluing
    cases short <;> decide +kernel
  · cases short <;> decide +kernel

/-- The wiring diagram with two ends, which are joined by an arc, and one hole without marked
points. -/
def strandHoleArcs : ArcDiagram (Fin 1) (fun _ => 0) 2 where
  pair := fun x => Sum.elim (fun q => Sum.inl (Fin.rev q)) (fun y => y.2.elim0) x
  loops := 0

/-- A strand across the disk, directed from the end `0` to the end `1`, and a hole without
marked points beside it: the hole lies in the region `r`, where the region `0` is the side of
the strand that borders the boundary of the disk from the end `0` to the end `1` and the region
`1` the side of the base point. -/
def strandHole (r : Fin 2) : OrientedPlanarArcCode (Fin 1) (fun _ => []) [true, false] :=
  .mk (.mk strandHoleArcs 2 (fun x => Sum.elim (fun q => q) (fun y => y.2.elim0) x)
      (fun c => c.elim 1 fun _ => r) Fin.elim0
      (by revert r; unfold ArcDiagram.IsRegions; decide))
    Fin.elim0 (fun l => l.elim0)

/-- A closed curve placed into a hole beside a strand lies on the side of the strand on which
the hole lies and keeps its direction. -/
theorem exists_isActOriented_strandHole_circle (r : Fin 2) (ccw : Bool) :
    ∃ U, (strandHole r).IsActOriented (fun _ => circle ccw) U ∧ U.Iso (strandCircle r ccw) := by
  refine ⟨_, ⟨.mk (planarCode (strandCircleCode r))
      (fun _ => (if ccw then 2 else Fin.castSucc r : Fin 3))
      (fun _ => by
        show _ ∈ s(Fin.castSucc r, (2 : Fin 3))
        revert r ccw
        decide) (by revert r ccw; decide),
    ⟨ArcDiagram.ext (by revert r ccw; decide) (by revert r ccw; decide),
      Sum.elim (fun a : Fin 2 => Fin.castSucc a)
        (fun y : (_ : Fin 1) × Fin 2 => if y.2 = 0 then Fin.castSucc r else (2 : Fin 3)),
      ?_, ?_⟩, rfl⟩,
    Equiv.refl (Fin 0), Fin.elim0, Equiv.refl (Fin 1), Equiv.refl (Fin 3), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      revert r <;> cases ccw <;> decide +kernel
  · unfold OrientedPlanarArcCode.IsLeftGluing
    revert r
    cases ccw <;> decide +kernel
  · revert r
    cases ccw <;> decide +kernel

/-- The wiring diagram with two ends and two holes, each with two marked points, that joins two
strands end to end: the end `0` is joined to the marked point `0` of the first hole, the marked
point `1` of the first hole to the marked point `0` of the second, and the marked point `1` of
the second hole to the end `1`. -/
def joinUp : ArcDiagram (Fin 2) (fun _ => 2) 2 where
  pair := fun x => match x with
    | Sum.inl 0 => Sum.inr ⟨0, 0⟩
    | Sum.inl 1 => Sum.inr ⟨1, 1⟩
    | Sum.inr ⟨0, 0⟩ => Sum.inl 0
    | Sum.inr ⟨0, 1⟩ => Sum.inr ⟨1, 0⟩
    | Sum.inr ⟨1, 0⟩ => Sum.inr ⟨0, 1⟩
    | Sum.inr ⟨1, 1⟩ => Sum.inl 1
  loops := 0

/-- The disk with two holes through which one strand runs from the end `0` to the end `1`,
first through the first hole and then through the second; the base points of the two holes lie
on the side of the base point of the disk. -/
def twoHoles : OrientedPlanarArcCode (Fin 2) (fun _ => [true, false]) [true, false] :=
  .mk (.mk joinUp 2 (fun x => Sum.elim (fun q => q) (fun y => Fin.rev y.2) x) (fun _ => 1)
    Fin.elim0) Fin.elim0 (fun l => l.elim0)

/-- A strand with two curls on the same side, one after the other, directed from the end `0` to
the end `1`; both crossings are negative. -/
def twoKinks : OrientedTangleDiagram [true, false] where
  toTangleDiagram := TangleDiagram.ofTable 2 2 ![2, 9, 0, 4, 3, 6, 5, 8, 7, 1] (fun _ => true) 4
    ![0, 1, 1, 0, 2, 0, 1, 0, 3, 0] 1
  start := OrientedTangleDiagram.tableStart 2 2
    ![true, false, false, false, true, true, false, false, true, true]
  start_pair := by decide
  start_opp := by decide
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

set_option maxRecDepth 100000 in
/-- Two curls placed into the two holes on a strand give the strand with two curls. -/
theorem exists_isActOriented_twoHoles_kink :
    ∃ U, twoHoles.IsActOriented (fun _ => OrientedTangleDiagram.kink true true) U ∧
      U.Iso twoKinks := by
  refine ⟨_, ⟨.mk (planarCode twoKinks.toTangleDiagram) Fin.elim0 (fun l => l.elim0) (by decide),
    ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 2 => (![0, 1] : Fin 2 → Fin 4) a)
        (fun y : (_ : Fin 2) × Fin 3 =>
          (![![0, 1, 2], ![0, 1, 3]] : Fin 2 → Fin 3 → Fin 4) y.1 y.2), ?_, ?_⟩, rfl⟩,
    Equiv.refl (Fin 2), fun _ => 0, Equiv.refl (Fin 0), Equiv.refl (Fin 4), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold OrientedPlanarArcCode.IsLeftGluing
    decide +kernel
  · decide +kernel

/-- Two strands placed into the two holes on a strand give a strand. -/
theorem exists_isActOriented_twoHoles_strand :
    ∃ U, twoHoles.IsActOriented (fun _ => OrientedTangleDiagram.strand true) U ∧
      U.Iso (OrientedTangleDiagram.strand true) := by
  refine ⟨_, ⟨.mk (planarCode TangleDiagram.strand) Fin.elim0 (fun l => l.elim0) (by decide),
    ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 2 => a) (fun y : (_ : Fin 2) × Fin 2 => y.2), ?_, ?_⟩, rfl⟩,
    Equiv.refl (Fin 0), Fin.elim0, Equiv.refl (Fin 0), Equiv.refl (Fin 2), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold OrientedPlanarArcCode.IsLeftGluing
    decide +kernel
  · decide +kernel

section Act

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- Oriented tangle diagrams can always be placed into the holes of an oriented planar arc
diagram. -/
theorem exists_isActOriented (D : OrientedPlanarArcCode (Fin d) ss s)
    (T : ∀ i, OrientedTangleDiagram (ss i)) : ∃ U : OrientedTangleDiagram s, D.IsActOriented T U :=
  D.exists_isActOriented T

/-- The result is determined: two results of placing the same diagrams into the holes are
records of one oriented tangle diagram. -/
theorem isActOriented_iso {D : OrientedPlanarArcCode (Fin d) ss s}
    {T : ∀ i, OrientedTangleDiagram (ss i)} {U U' : OrientedTangleDiagram s}
    (h : D.IsActOriented T U) (h' : D.IsActOriented T U') : U.Iso U' :=
  h.iso h'

/-- The results of placing diagrams into the holes of an oriented planar arc diagram are the
records of the composite diagram (`BarNatan.OrientedPlanarArcCode.composite`): the regions of
the composite diagram can be numbered, every composite record is a result, and every result is
a record of the diagram of each composite record. -/
theorem isActOriented_composite_iso (D : OrientedPlanarArcCode (Fin d) ss s)
    (T : ∀ i, OrientedTangleDiagram (ss i)) :
    (∃ (m : ℕ) (J : D.PieceRegion T → Fin m), D.IsRegionGluing T J) ∧
    ∀ {m : ℕ} {J : D.PieceRegion T → Fin m}
      (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J),
      D.IsActOriented T (D.composite T J ν hJ) ∧
        ∀ U, D.IsActOriented T U → U.Iso (D.composite T J ν hJ) :=
  ⟨D.exists_isRegionGluing T, fun ν hJ =>
    ⟨OrientedPlanarArcCode.isActOriented_composite hJ ν, fun _ h => h.iso_composite hJ ν⟩⟩

/-- Records of the same diagrams in the holes give records of the same result. -/
theorem isActOriented_iso_congr {D : OrientedPlanarArcCode (Fin d) ss s}
    {T T' : ∀ i, OrientedTangleDiagram (ss i)} {U U' : OrientedTangleDiagram s}
    (h : D.IsActOriented T U) (h' : D.IsActOriented T' U') (hT : ∀ i, (T i).Iso (T' i)) :
    U.Iso U' :=
  h.iso_congr h' hT

/-- The crossings of the result are the crossings of the pieces. -/
theorem isActOriented_numCrossings {D : OrientedPlanarArcCode (Fin d) ss s}
    {T : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s}
    (h : D.IsActOriented T U) : U.numCrossings = ∑ i, (T i).numCrossings := by
  obtain ⟨F, -, rfl⟩ := h
  rfl

/-- The crossings of the result keep their signs: its negative crossings are the negative
crossings of the pieces, and its positive crossings are their positive crossings. -/
theorem isActOriented_numNegative {D : OrientedPlanarArcCode (Fin d) ss s}
    {T : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s}
    (h : D.IsActOriented T U) :
    U.numNegative = ∑ i, (T i).numNegative ∧ U.numPositive = ∑ i, (T i).numPositive := by
  obtain ⟨F, -, rfl⟩ := h
  unfold OrientedTangleDiagram.numNegative OrientedTangleDiagram.numPositive
  simp only [Finset.card_filter]
  constructor
  · rw [← Fintype.sum_sigma' (fun i (j : Fin (T i).numCrossings) =>
      if (T i).sign j = -1 then 1 else 0)]
    exact Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun c => rfl
  · rw [← Fintype.sum_sigma' (fun i (j : Fin (T i).numCrossings) =>
      if (T i).sign j = 1 then 1 else 0)]
    exact Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun c => rfl

/-- The radial diagrams act as identities: placing a diagram into the hole of a disk whose arcs
are radial gives a record of the diagram itself. -/
theorem isActOriented_radial {R : OrientedPlanarArcCode (Fin 1) (fun _ => s) s}
    (hR : R.toPlanarArcCode.toArcDiagram = ArcDiagram.radial s.length)
    {T U : OrientedTangleDiagram s} (h : R.IsActOriented (fun _ => T) U) : U.Iso T :=
  h.radial hR

/-- Placing diagrams into holes in two stages: if `F` is a record of the result of placing the
oriented planar arc diagrams `E i` into the holes of `D`, then placing diagrams `T i j` into the
holes of the `E i` and the results into the holes of `D` gives a record of the same oriented
tangle diagram as placing the `T i j` into the holes of `F`. -/
theorem isActOriented_assoc {D : OrientedPlanarArcCode (Fin d) ss s} {e : Fin d → ℕ}
    {ts : ∀ i, Fin (e i) → List Bool} {E : ∀ i, OrientedPlanarArcCode (Fin (e i)) (ts i) (ss i)}
    {F : OrientedPlanarArcCode (Fin (∑ i, e i))
      (fun c => ts (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) s}
    {T : ∀ i j, OrientedTangleDiagram (ts i j)} {V : ∀ i, OrientedTangleDiagram (ss i)}
    {U W : OrientedTangleDiagram s} (hF : D.IsSubst E finSigmaFinEquiv F)
    (hV : ∀ i, (E i).IsActOriented (T i) (V i)) (hU : D.IsActOriented V U)
    (hW : F.IsActOriented
      (fun c => T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) W) : W.Iso U :=
  OrientedPlanarArcCode.IsActOriented.assoc hF hV hU hW

end Act

/-- Every result of placing the curl into the disk turned by a half turn is a record of the
curl on the other side of the strand, and none is a record of the curl itself, whichever of its
two passages is over. -/
theorem isActOriented_turn_kink (b b' : Bool) (U : OrientedTangleDiagram [true, false])
    (h : (turn true).IsActOriented (fun _ => OrientedTangleDiagram.kink (!b) false) U) :
    U.Iso (kinkLeft b) ∧ ¬ U.Iso (OrientedTangleDiagram.kink b' true) := by
  obtain ⟨U₀, h₀, hiso⟩ := exists_isActOriented_turn_kink b
  have h1 : U.Iso (kinkLeft b) := (h.iso h₀).trans hiso
  refine ⟨h1, fun h2 => ?_⟩
  obtain ⟨e, r, eL, eR, -, -, -, hreg, hb, -⟩ := h1.symm.trans h2
  have key : ∀ (b' : Bool) (c : Fin (OrientedTangleDiagram.kink b' true).numCrossings)
      (q q' : Fin 4),
      ((OrientedTangleDiagram.kink b' true).region (Sum.inr ⟨c, q⟩) : ℕ) = 1 →
      ((OrientedTangleDiagram.kink b' true).region (Sum.inr ⟨c, q'⟩) : ℕ) = 1 → q = q' := by
    decide
  have h6 : (1 : Fin 3) = eR (1 : Fin 3) := hb
  have h00 : ((OrientedTangleDiagram.kink b' true).region
      (Sum.inr ⟨e (0 : Fin 1), (0 : Fin 4) + r (0 : Fin 1)⟩) : ℕ) = 1 :=
    congrArg Fin.val ((hreg (Sum.inr ⟨(0 : Fin 1), (0 : Fin 4)⟩)).trans h6.symm)
  have h02 : ((OrientedTangleDiagram.kink b' true).region
      (Sum.inr ⟨e (0 : Fin 1), (2 : Fin 4) + r (0 : Fin 1)⟩) : ℕ) = 1 :=
    congrArg Fin.val ((hreg (Sum.inr ⟨(0 : Fin 1), (2 : Fin 4)⟩)).trans h6.symm)
  exact absurd (add_right_cancel (key b' (e (0 : Fin 1)) _ _ h00 h02)) (by decide)

/-- A result has the crossings of its pieces: the strand without crossings is not a result of
placing a curl into a hole. -/
theorem not_isActOriented_turn_kink (b : Bool) :
    ¬ (turn true).IsActOriented (fun _ => OrientedTangleDiagram.kink b false)
      (OrientedTangleDiagram.strand true) :=
  fun h => by
    have h1 := isActOriented_numCrossings h
    revert h1
    cases b <;> decide

/-- Every result of closing up a strand is the closed curve directed as the strand and the arc
are, and the closed curve with the other direction is not a result. -/
theorem isActOriented_closeUp_strand (short : Bool) (U : OrientedTangleDiagram [])
    (h : (closeUp short).IsActOriented (fun _ => OrientedTangleDiagram.strand false) U) :
    U.Iso (circle short) ∧ ¬ U.Iso (circle (!short)) := by
  obtain ⟨U₀, h₀, hiso⟩ := exists_isActOriented_closeUp_strand short
  have h1 : U.Iso (circle short) := (h.iso h₀).trans hiso
  refine ⟨h1, fun h2 => ?_⟩
  cases short
  · exact circle_not_iso.2 (h2.symm.trans h1)
  · exact circle_not_iso.2 (h1.symm.trans h2)

/-- The closed curve with the other direction is not a result of closing up a strand, although
it has the same diagram without directions as the result. -/
theorem not_isActOriented_closeUp_strand (short : Bool) :
    (circle (!short)).toTangleDiagram = (circle short).toTangleDiagram ∧
    ¬ (closeUp short).IsActOriented (fun _ => OrientedTangleDiagram.strand false)
      (circle (!short)) :=
  ⟨rfl, fun h => (isActOriented_closeUp_strand short _ h).2 (OrientedTangleDiagram.Iso.refl _)⟩

/-- The regions place what is not joined to the rest: a closed curve placed into a hole on one
side of a strand and the same curve placed into a hole on the other side give different
diagrams, with the same arcs. -/
theorem isActOriented_strandHole_circle (ccw : Bool) (U U' : OrientedTangleDiagram [true, false])
    (h : (strandHole 0).IsActOriented (fun _ => circle ccw) U)
    (h' : (strandHole 1).IsActOriented (fun _ => circle ccw) U') :
    U.Iso (strandCircle 0 ccw) ∧ U'.Iso (strandCircle 1 ccw) ∧ ¬ U.Iso U' ∧
      (strandCircle 0 ccw).arcs = (strandCircle 1 ccw).arcs := by
  obtain ⟨U₀, h₀, hiso⟩ := exists_isActOriented_strandHole_circle 0 ccw
  obtain ⟨U₁, h₁, hiso'⟩ := exists_isActOriented_strandHole_circle 1 ccw
  have h1 : U.Iso (strandCircle 0 ccw) := (h.iso h₀).trans hiso
  have h2 : U'.Iso (strandCircle 1 ccw) := (h'.iso h₁).trans hiso'
  refine ⟨h1, h2, fun h3 => ?_, rfl⟩
  obtain ⟨e, r, eL, eR, -, -, -, hreg, hb, hs, -⟩ := (h1.symm.trans h3).trans h2
  have h0 : (0 : Fin 3) = eR (0 : Fin 3) := hreg (Sum.inl (0 : Fin 2))
  have h4 : (1 : Fin 3) ∈ (strandCircle 1 ccw).sides (eL (0 : Fin 1)) :=
    show (1 : Fin 3) ∈ s((1 : Fin 3), 2) by decide
  rw [hs (0 : Fin 1)] at h4
  obtain ⟨a, ha, ha'⟩ := Sym2.mem_map.1 h4
  have h5 : a = (0 : Fin 3) ∨ a = (2 : Fin 3) := Sym2.mem_iff.1 ha
  have h6 : (1 : Fin 3) = eR (1 : Fin 3) := hb
  rcases h5 with rfl | rfl
  · exact absurd (h0.trans ha') (show (0 : Fin 3) ≠ 1 by decide)
  · exact absurd (eR.injective (ha'.trans h6)) (show (2 : Fin 3) ≠ 1 by decide)

/-! ### Moves and oriented tangles -/

/-- The third move changes the diagram: the two pictures between which it takes place are not
records of one diagram, however the strands are directed and whatever their heights are. -/
theorem triangle_not_iso (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    ¬ (OrientedTangleDiagram.triangle h a b c).Iso (OrientedTangleDiagram.triangle' h a b c) := by
  rintro ⟨e, r, -, -, hp, -⟩
  have k0 : (TangleDiagram.triangle 1).arcs.pair (Sum.inl (0 : Fin 6)) =
      Sum.inr ⟨(1 : Fin 3), (0 : Fin 4)⟩ := by decide +kernel
  have k0' : (TangleDiagram.triangle' 1).arcs.pair (Sum.inl (0 : Fin 6)) =
      Sum.inr ⟨(0 : Fin 3), (0 : Fin 4)⟩ := by decide +kernel
  have k1 : (TangleDiagram.triangle 1).arcs.pair (Sum.inl (1 : Fin 6)) =
      Sum.inr ⟨(2 : Fin 3), (0 : Fin 4)⟩ := by decide +kernel
  have k1' : (TangleDiagram.triangle' 1).arcs.pair (Sum.inl (1 : Fin 6)) =
      Sum.inr ⟨(0 : Fin 3), (1 : Fin 4)⟩ := by decide +kernel
  have h0 : (TangleDiagram.triangle' 1).arcs.pair (Sum.inl (0 : Fin 6)) =
      TangleDiagram.relabel e r ((TangleDiagram.triangle 1).arcs.pair (Sum.inl (0 : Fin 6))) :=
    hp (Sum.inl (0 : Fin 6))
  have h1 : (TangleDiagram.triangle' 1).arcs.pair (Sum.inl (1 : Fin 6)) =
      TangleDiagram.relabel e r ((TangleDiagram.triangle 1).arcs.pair (Sum.inl (1 : Fin 6))) :=
    hp (Sum.inl (1 : Fin 6))
  rw [k0, k0'] at h0
  rw [k1, k1'] at h1
  have e1 : (0 : Fin 3) = e (1 : Fin 3) := congrArg Sigma.fst (Sum.inr_injective h0)
  have e2 : (0 : Fin 3) = e (2 : Fin 3) := congrArg Sigma.fst (Sum.inr_injective h1)
  exact absurd (e.injective (e1.symm.trans e2)) (by decide : ¬ (1 : Fin 3) = 2)

/-- The wiring diagram with four ends and one hole with four marked points in which the end `q`
is joined to the marked point `q + 2` of the hole. -/
def turn4Arcs : ArcDiagram (Fin 1) (fun _ => 4) 4 where
  pair := fun x => Sum.elim (fun q => Sum.inr ⟨0, q + 2⟩) (fun y => Sum.inl (y.2 + 2)) x
  loops := 0

/-- The disk with four ends and one hole with four marked points that is turned by a half turn:
its arcs are those of `turn4Arcs`.  The two strands through the hole enter the disk at the ends
`0` and `1`. -/
def turn4 : OrientedPlanarArcCode (Fin 1) (fun _ => [false, false, true, true])
    [true, true, false, false] :=
  .mk (.mk turn4Arcs 4 (fun x => Sum.elim (fun q => q) (fun y => y.2 + 1) x)
    (fun c => c.elim 3 fun _ => 1) Fin.elim0) Fin.elim0 (fun l => l.elim0)

/-- The picture of the second move with the other strand on top: the strand between the ends
`0` and `3` passes under the strand between the ends `1` and `2` and back.  Both strands are
directed away from the ends `0` and `1`. -/
def bigonUnder : OrientedTangleDiagram [true, true, false, false] where
  toTangleDiagram := TangleDiagram.ofTable 4 2 ![4, 5, 10, 11, 0, 1, 9, 8, 7, 6, 2, 3]
    ![true, false] 5 ![0, 1, 2, 3, 3, 0, 1, 4, 3, 4, 1, 2] 3
  start := OrientedTangleDiagram.tableStart 4 2
    ![true, true, false, false, false, false, true, true, false, false, true, true]
  start_pair := by decide
  start_opp := by decide
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The picture of the second move seen in the disk turned by a half turn, without
directions. -/
def turnBigonCode : TangleDiagram 4 :=
  TangleDiagram.ofTable 4 2 ![10, 11, 4, 5, 2, 3, 9, 8, 7, 6, 0, 1] ![false, true] 5
    ![2, 3, 0, 1, 3, 0, 1, 4, 3, 4, 1, 2] 1

set_option maxRecDepth 100000 in
/-- Placing the picture of the second move into the disk turned by a half turn has a result
that is a record of the picture with the other strand on top. -/
theorem exists_isActOriented_turn4_bigon :
    ∃ U, turn4.IsActOriented (fun _ => OrientedTangleDiagram.bigon false false) U ∧
      U.Iso bigonUnder := by
  refine ⟨_, ⟨.mk (planarCode turnBigonCode) Fin.elim0 (fun l => l.elim0) (by decide),
    ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 4 => (![2, 3, 0, 1] : Fin 4 → Fin 5) a)
        (fun y : (_ : Fin 1) × Fin 5 => y.2), ?_, ?_⟩, rfl⟩,
    Equiv.swap (0 : Fin 2) (1 : Fin 2), fun _ => 2, Equiv.refl (Fin 0),
    (⟨![2, 3, 0, 1, 4], ![2, 3, 0, 1, 4], by decide, by decide⟩ : Fin 5 ≃ Fin 5), ?_⟩
  · refine ⟨fun r : Fin 5 => ⟨Sum.inr ⟨(0 : Fin 1), r⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      decide +kernel
  · unfold OrientedPlanarArcCode.IsLeftGluing
    decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
/-- Two parallel strands placed into the disk turned by a half turn give two parallel strands,
run the other way. -/
theorem exists_isActOriented_turn4_parallel :
    ∃ U, turn4.IsActOriented (fun _ => OrientedTangleDiagram.parallel false false) U ∧
      U.Iso (OrientedTangleDiagram.parallel true true) := by
  refine ⟨_, ⟨.mk (planarCode TangleDiagram.parallel) Fin.elim0 (fun l => l.elim0) (by decide),
    ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 4 => (![0, 1, 0, 2] : Fin 4 → Fin 3) a)
        (fun y : (_ : Fin 1) × Fin 3 => (![0, 2, 1] : Fin 3 → Fin 3) y.2), ?_, ?_⟩, rfl⟩,
    Equiv.refl (Fin 0), Fin.elim0, Equiv.refl (Fin 0), Equiv.refl (Fin 3), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold OrientedPlanarArcCode.IsLeftGluing
    decide +kernel
  · decide +kernel

/-- The crossing `crossing o false false` seen in the disk turned by a half turn, without
directions: the end `q` is joined to the dart `q + 2` of the crossing. -/
def turnCrossingCode (o : Bool) : TangleDiagram 4 :=
  TangleDiagram.ofTable 4 1 ![6, 7, 4, 5, 2, 3, 0, 1] (fun _ => o) 4 ![2, 3, 0, 1, 3, 0, 1, 2] 1

set_option maxRecDepth 100000 in
/-- Placing the crossing whose strands are directed towards the ends `0` and `1` into the disk
turned by a half turn has a result that is a record of the crossing whose strands are directed
away from the ends `0` and `1`, the same strand passing over: the half turn takes each of the
two strands to itself. -/
theorem exists_isActOriented_turn4_crossing (o : Bool) :
    ∃ U, turn4.IsActOriented (fun _ => crossing o false false) U ∧
      U.Iso (crossing o true true) := by
  cases o
  · refine ⟨_, ⟨.mk (planarCode (turnCrossingCode false)) Fin.elim0 (fun l => l.elim0) (by decide),
      ⟨ArcDiagram.ext (by decide) (by decide),
        Sum.elim (fun a : Fin 4 => (![2, 3, 0, 1] : Fin 4 → Fin 4) a)
          (fun y : (_ : Fin 1) × Fin 4 => y.2), ?_, ?_⟩, rfl⟩,
      Equiv.refl (Fin 1), fun _ => 2, Equiv.refl (Fin 0),
      (⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩ : Fin 4 ≃ Fin 4), ?_⟩
    · refine ⟨fun r : Fin 4 => ⟨Sum.inr ⟨(0 : Fin 1), r⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        decide +kernel
    · unfold OrientedPlanarArcCode.IsLeftGluing
      decide +kernel
    · decide +kernel
  · refine ⟨_, ⟨.mk (planarCode (turnCrossingCode true)) Fin.elim0 (fun l => l.elim0) (by decide),
      ⟨ArcDiagram.ext (by decide) (by decide),
        Sum.elim (fun a : Fin 4 => (![2, 3, 0, 1] : Fin 4 → Fin 4) a)
          (fun y : (_ : Fin 1) × Fin 4 => y.2), ?_, ?_⟩, rfl⟩,
      Equiv.refl (Fin 1), fun _ => 2, Equiv.refl (Fin 0),
      (⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩ : Fin 4 ≃ Fin 4), ?_⟩
    · refine ⟨fun r : Fin 4 => ⟨Sum.inr ⟨(0 : Fin 1), r⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        decide +kernel
    · unfold OrientedPlanarArcCode.IsLeftGluing
      decide +kernel
    · decide +kernel

/-- The oriented planar arc diagram that the picture of the second move is outside small disks
around its two crossings, both strands being directed away from the ends `0` and `1`: the two
holes are these small disks. -/
def bigonOutside : OrientedPlanarArcCode (Fin 2) (fun _ => [true, true, false, false])
    [true, true, false, false] :=
  .mk (planarCode TangleDiagram.bigon) Fin.elim0 (fun l => l.elim0)

set_option maxRecDepth 100000 in
/-- A diagram is obtained by placing its crossings into the holes of the planar arc diagram that
it is outside small disks around them: two crossings, the strand through the darts `0` and `2`
passing over in the first and under in the second, placed into the two holes of `bigonOutside`
give a record of the picture of the second move. -/
theorem exists_isActOriented_bigonOutside :
    ∃ U, bigonOutside.IsActOriented ![crossing false true true, crossing true true true] U ∧
      U.Iso (OrientedTangleDiagram.bigon true true) := by
  refine ⟨_, ⟨.mk (planarCode TangleDiagram.bigon) Fin.elim0 (fun l => l.elim0) (by decide),
    ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 5 => a)
        (fun y => match y with
          | ⟨0, r⟩ => (![0, 1, 4, 3] : Fin 4 → Fin 5) r
          | ⟨1, r⟩ => (![4, 1, 2, 3] : Fin 4 → Fin 5) r), ?_, ?_⟩, rfl⟩,
    Equiv.refl (Fin 2), fun _ => 0, Equiv.refl (Fin 0), Equiv.refl (Fin 5), ?_⟩
  · refine ⟨fun r : Fin 5 => ⟨Sum.inl r, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      decide +kernel
  · unfold OrientedPlanarArcCode.IsLeftGluing
    decide +kernel
  · decide +kernel

/-- A sum over the holes in which only the term of one hole changes. -/
theorem sum_add_eq_sum_add {d : ℕ} (f g : Fin d → ℕ) (i : Fin d) (h : ∀ j, j ≠ i → f j = g j) :
    ∑ j, f j + g i = ∑ j, g j + f i := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, f j = ∑ j ∈ Finset.univ.erase i, g j :=
    Finset.sum_congr rfl fun j hj => h j (Finset.ne_of_mem_erase hj)
  omega

/-- What a single move does to the crossings: the number of negative crossings and the number
of positive crossings change by at most one each, and so does their difference; and a move that
changes neither number takes place in a diagram with at least three crossings.  So the first
move removes or creates one crossing, the second one negative and one positive crossing, and
the third keeps both numbers. -/
theorem rMove_numNegative {s : List Bool} {T T' : OrientedTangleDiagram s}
    (h : OrientedTangleDiagram.RMove T T') :
    T.numNegative ≤ T'.numNegative + 1 ∧ T'.numNegative ≤ T.numNegative + 1 ∧
    T.numPositive ≤ T'.numPositive + 1 ∧ T'.numPositive ≤ T.numPositive + 1 ∧
    T.numNegative + T'.numPositive ≤ T'.numNegative + T.numPositive + 1 ∧
    T'.numNegative + T.numPositive ≤ T.numNegative + T'.numPositive + 1 ∧
    (T.numNegative = T'.numNegative → T.numPositive = T'.numPositive → 3 ≤ T.numCrossings) := by
  induction h with
  | r1 b a =>
    have h1 := numNegative_values a a
    have h2 := numPositive_values a a
    cases b <;> omega
  | r2 a c =>
    have h1 := numNegative_moves.1 a c
    omega
  | r3 h a b c =>
    have h1 := numNegative_moves.2 h a b c
    have h2 : (OrientedTangleDiagram.triangle h a b c).numCrossings = 3 := rfl
    omega
  | symm _ ih =>
    rename_i s T T' _
    have h1 := numNegative_add_numPositive T
    have h2 := numNegative_add_numPositive T'
    omega
  | relabel _ hiso ih =>
    have h1 := iso_numNegative hiso
    omega
  | act D T T' i J ν hJ J' ν' hJ' _ hj ih =>
    have hU := OrientedPlanarArcCode.isActOriented_composite hJ ν
    have hU' := OrientedPlanarArcCode.isActOriented_composite hJ' ν'
    have h1 := isActOriented_numNegative hU
    have h2 := isActOriented_numNegative hU'
    have h3 := sum_add_eq_sum_add (fun j => (T j).numNegative) (fun j => (T' j).numNegative) i
      fun j hji => by rw [hj j hji]
    have h4 := sum_add_eq_sum_add (fun j => (T j).numPositive) (fun j => (T' j).numPositive) i
      fun j hji => by rw [hj j hji]
    have h5 : (T i).numCrossings ≤ (D.composite T J ν hJ).numCrossings := by
      rw [isActOriented_numCrossings hU]
      exact Finset.single_le_sum (f := fun j => (T j).numCrossings) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega

/-- Records of one diagram draw the same oriented tangle. -/
theorem orientedTangle_iso {s : List Bool} {T T' : OrientedTangleDiagram s} (h : T.Iso T') :
    OrientedTangle.mk T = OrientedTangle.mk T' :=
  Quot.sound (Or.inl h)

/-- Placing diagrams into the holes of an oriented planar arc diagram is an operation on
oriented tangles: if the diagrams in the holes draw the same oriented tangles, so do the
results. -/
theorem orientedTangle_isActOriented {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    {D : OrientedPlanarArcCode (Fin d) ss s} {T T' : ∀ i, OrientedTangleDiagram (ss i)}
    {U U' : OrientedTangleDiagram s} (hU : D.IsActOriented T U) (hU' : D.IsActOriented T' U')
    (h : ∀ i, OrientedTangle.mk (T i) = OrientedTangle.mk (T' i)) :
    OrientedTangle.mk U = OrientedTangle.mk U' :=
  OrientedTangle.mk_eq_of_isActOriented hU hU' h

/-- Two diagrams draw the same oriented tangle iff one is obtained from the other by a finite
sequence of moves and of changes of the record. -/
theorem orientedTangle_eq_iff {s : List Bool} (T T' : OrientedTangleDiagram s) :
    OrientedTangle.mk T = OrientedTangle.mk T' ↔
      Relation.EqvGen (fun T T' : OrientedTangleDiagram s =>
        T.Iso T' ∨ OrientedTangleDiagram.RMove T T') T T' :=
  Quot.eq

/-- Since moves can be performed backwards and a record can be changed back, a sequence in one
direction suffices. -/
theorem orientedTangle_eq_iff_reflTransGen {s : List Bool} (T T' : OrientedTangleDiagram s) :
    OrientedTangle.mk T = OrientedTangle.mk T' ↔
      Relation.ReflTransGen (fun T T' : OrientedTangleDiagram s =>
        T.Iso T' ∨ OrientedTangleDiagram.RMove T T') T T' := by
  rw [orientedTangle_eq_iff]
  have hsymm : ∀ A B : OrientedTangleDiagram s,
      Relation.ReflTransGen (fun T T' : OrientedTangleDiagram s =>
        T.Iso T' ∨ OrientedTangleDiagram.RMove T T') A B →
      Relation.ReflTransGen (fun T T' : OrientedTangleDiagram s =>
        T.Iso T' ∨ OrientedTangleDiagram.RMove T T') B A := fun A B hAB => by
    induction hAB with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih =>
      exact Relation.ReflTransGen.head (h.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm) ih
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact Relation.ReflTransGen.single h
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ _ ih => exact hsymm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ h ih => exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ h)

/-! ### The order of the crossings along a strand -/

/-- A strand, directed from the end `0` to the end `1`, with two curls: at the crossing `0` the
strand turns to its right and crosses itself, and the loop so formed, the region `2`, lies on
its right; at the crossing `1` it turns to its left, and the loop, the region `3`, lies on its
left.  The strand meets the crossing `0` first if `first` and the crossing `1` first otherwise;
the tables of the over strands, of the directions and of the regions at the marked points are
the same in both cases. -/
def curlPair (first : Bool) : OrientedTangleDiagram [true, false] where
  toTangleDiagram := TangleDiagram.ofTable 2 2
    (bif first then ![2, 7, 0, 4, 3, 6, 5, 1, 9, 8] else ![6, 5, 7, 4, 3, 1, 0, 2, 9, 8])
    (fun _ => true) 4 ![0, 1, 1, 0, 2, 0, 1, 0, 1, 3] 1 (by decide +revert) (by decide +revert)
    (by
      unfold BarNatan.ArcDiagram.IsRegions
      revert first
      decide +kernel)
  start := OrientedTangleDiagram.tableStart 2 2
    ![true, false, false, false, true, true, false, true, true, false]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- In both diagrams the curl at the crossing `0` is a negative crossing and the curl at the
crossing `1` a positive one; the strand that enters at the end `0` arrives first at the
crossing `0` in the one and first at the crossing `1` in the other. -/
theorem curlPair_sign_pair :
    (∀ first : Bool,
      (curlPair first).sign (0 : Fin 2) = -1 ∧ (curlPair first).sign (1 : Fin 2) = 1) ∧
    (curlPair true).arcs.pair (Sum.inl (0 : Fin 2)) = Sum.inr ⟨(0 : Fin 2), (0 : Fin 4)⟩ ∧
    (curlPair false).arcs.pair (Sum.inl (0 : Fin 2)) = Sum.inr ⟨(1 : Fin 2), (0 : Fin 4)⟩ := by
  decide

/-- The arcs tell in which order a strand meets the crossings: the strand with a negative curl
on its right followed by a positive curl on its left and the strand with the same two curls in
the other order have the same over strands, the same directions and the same regions at all
marked points and at the base point, and are not records of one diagram. -/
theorem curlPair_not_iso :
    (∀ c : Fin 2, (curlPair true).oddOver c = (curlPair false).oddOver c) ∧
    (∀ x : ArcEnd (Fin 2) (fun _ => 4) 2, (curlPair true).start x = (curlPair false).start x) ∧
    (∀ x : ArcEnd (Fin 2) (fun _ => 4) 2,
      ((curlPair true).region x : ℕ) = (curlPair false).region x) ∧
    ((curlPair true).base none : ℕ) = (curlPair false).base none ∧
    ¬ (curlPair true).Iso (curlPair false) := by
  refine ⟨fun c => rfl, fun x => rfl, by decide, by decide, fun h => ?_⟩
  obtain ⟨e, r, eL, eR, hpair, -, -, hreg, -⟩ := h
  have h0 : (0 : Fin 4) = eR (0 : Fin 4) := hreg (Sum.inl (0 : Fin 2))
  have h1 : (1 : Fin 4) = eR (1 : Fin 4) := hreg (Sum.inl (1 : Fin 2))
  have h2 : (curlPair false).region (Sum.inr ⟨e (0 : Fin 2), (0 : Fin 4) + r (0 : Fin 2)⟩) =
      eR (1 : Fin 4) := hreg (Sum.inr ⟨(0 : Fin 2), (0 : Fin 4)⟩)
  have h3 : (curlPair false).region (Sum.inr ⟨e (0 : Fin 2), (1 : Fin 4) + r (0 : Fin 2)⟩) =
      eR (0 : Fin 4) := hreg (Sum.inr ⟨(0 : Fin 2), (1 : Fin 4)⟩)
  have h4 : (curlPair false).region (Sum.inr ⟨e (0 : Fin 2), (3 : Fin 4) + r (0 : Fin 2)⟩) =
      eR (0 : Fin 4) := hreg (Sum.inr ⟨(0 : Fin 2), (3 : Fin 4)⟩)
  have h5 : (curlPair false).arcs.pair (Sum.inl (0 : Fin 2)) =
      Sum.inr ⟨e (0 : Fin 2), (0 : Fin 4) + r (0 : Fin 2)⟩ := hpair (Sum.inl (0 : Fin 2))
  have key : ∀ (c : Fin 2) (q : Fin 4),
      ((curlPair false).region (Sum.inr ⟨c, (0 : Fin 4) + q⟩) : ℕ) = 1 →
      ((curlPair false).region (Sum.inr ⟨c, (1 : Fin 4) + q⟩) : ℕ) = 0 →
      ((curlPair false).region (Sum.inr ⟨c, (3 : Fin 4) + q⟩) : ℕ) = 0 →
      (TangleDiagram.pointEquiv 2 2 ((curlPair false).arcs.pair (Sum.inl (0 : Fin 2))) : ℕ) ≠
        TangleDiagram.pointEquiv 2 2 (Sum.inr ⟨c, (0 : Fin 4) + q⟩) := by
    decide
  exact key (e (0 : Fin 2)) (r (0 : Fin 2)) (congrArg Fin.val (h2.trans h1.symm))
    (congrArg Fin.val (h3.trans h0.symm)) (congrArg Fin.val (h4.trans h0.symm))
    (congrArg (fun z => (TangleDiagram.pointEquiv 2 2 z : ℕ)) h5)

/-! ### Signs on a picture in the plane -/

open Diagram Diagram.Example in
/-- Where a crossing of a record is drawn by two branches of a plane diagram, the sign of the
crossing is the local writhe of the plane diagram at their common point.  The branch through the
parameter `u` carries the darts `0` and `2` and the branch through `v` the darts `1` and `3`: the
second branch passes over iff the record says so, and, the darts being numbered counterclockwise,
the velocities of the two branches form a positive pair iff the darts `0` and `1` are directed
alike. -/
theorem sign_eq_localWrithe {s : List Bool} (T : OrientedTangleDiagram s)
    (c : Fin T.numCrossings) {n : ℕ} (D : PlaneDiagram n) {i j : Fin n} {u v : ℝ}
    (heq : D i u = D j v) (hne : ¬ SameParam i j u v)
    (hover : T.oddOver c = true ↔ D.IsOver j v)
    (hdir : T.start (Sum.inr ⟨c, 0⟩) = T.start (Sum.inr ⟨c, 1⟩) ↔
      0 < planeDet (deriv (D i) u) (deriv (D j) v)) :
    T.sign c = D.localWrithe (D i u) := by
  have hdet := D.planeDet_deriv_ne_zero heq hne
  unfold OrientedTangleDiagram.sign
  by_cases hodd : T.oddOver c = true
  · have hne' : ¬ SameParam j i v u := fun h' => hne h'.symm
    rw [heq, D.localWrithe_of_over heq.symm hne' (hover.1 hodd), planeDet_swap, hodd]
    by_cases hpos : 0 < planeDet (deriv (D i) u) (deriv (D j) v)
    · rw [if_neg (show ¬ (0 < -planeDet (deriv (D i) u) (deriv (D j) v)) by linarith),
        hdir.2 hpos]
      simp
    · have hneg := lt_of_le_of_ne (not_lt.1 hpos) hdet
      have hb : ¬ T.start (Sum.inr ⟨c, 0⟩) = T.start (Sum.inr ⟨c, 1⟩) := fun h' => hpos (hdir.1 h')
      rw [if_pos (show 0 < -planeDet (deriv (D i) u) (deriv (D j) v) by linarith)]
      rw [beq_eq_false_iff_ne.2 hb]
      simp
  · have hodd' : T.oddOver c = false := by simpa using hodd
    have ho : D.IsOver i u := (D.isOver_xor heq hne).2 fun h' => hodd (hover.2 h')
    rw [D.localWrithe_of_over heq hne ho, hodd']
    by_cases hpos : 0 < planeDet (deriv (D i) u) (deriv (D j) v)
    · rw [if_pos hpos, hdir.2 hpos]
      simp
    · have hb := fun h' => hpos (hdir.1 h')
      rw [if_neg hpos]
      rw [beq_eq_false_iff_ne.2 hb]
      simp

/-- For a diagram without ends whose code is placed on a plane diagram, the signs of its
crossings are the local writhes at their places, and the number of positive crossings less the
number of negative ones is the writhe of the plane diagram. -/
theorem sign_eq_localWrithe_of_presents (T : OrientedTangleDiagram []) {n : ℕ}
    (D : Diagram.PlaneDiagram n) (comp : (OrientedTangleDiagram.toCode T).1.Dart → Fin n)
    (par : (OrientedTangleDiagram.toCode T).1.Dart → ℝ)
    (h : (OrientedTangleDiagram.toCode T).1.IsMarking (OrientedTangleDiagram.toCode T).2 D comp par) :
    (∀ c, T.sign c = D.localWrithe (D (comp (c, 0)) (par (c, 0)))) ∧
      (T.numPositive : ℤ) - T.numNegative = D.writhe := by
  have hodd : ∀ c, (OrientedTangleDiagram.toCode T).1.oddOver c = T.oddOver c := fun c => by
    change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == T.oddOver c) = T.oddOver c
    cases T.oddOver c <;> rfl
  have hsign : ∀ c, T.sign c = D.localWrithe (D (comp (c, 0)) (par (c, 0))) := fun c =>
    sign_eq_localWrithe T c D (h.apply_eq c) (h.not_sameParam c)
      ((hodd c).symm ▸ h.oddOver_iff c) (h.out_eq_iff c)
  refine ⟨hsign, ?_⟩
  have hsum : ∑ c, T.sign c = (T.numPositive : ℤ) - T.numNegative := by
    unfold OrientedTangleDiagram.numPositive OrientedTangleDiagram.numNegative
    have h1 : ∀ c, T.sign c = (if T.sign c = 1 then (1 : ℤ) else 0) -
        (if T.sign c = -1 then (1 : ℤ) else 0) := fun c => by
      unfold OrientedTangleDiagram.sign
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_sub_distrib]
    simp [Finset.sum_boole]
  rw [← hsum, ← h.writhe_eq]
  exact Finset.sum_congr rfl fun c _ => (hsign c).trans (h.localWrithe_eq c)

/-- The trefoil that the vertical projection of the curve
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` draws, as a record: the strands leave
each crossing at the darts `2` and `3`, and the strand through the darts `1` and `3` passes over
iff `b`, so that `b = true` is the higher branch on top and `b = false` its mirror image. -/
def projectedTrefoil (b : Bool) : OrientedTangleDiagram [] where
  toTangleDiagram := TangleDiagram.ofTable 0 3 ![7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4]
    (fun _ => b) 5 ![0, 1, 2, 3, 0, 4, 2, 1, 0, 3, 2, 4] 0
  start := Sum.elim (fun q => q.elim0) (fun y => ![false, false, true, true] y.2)
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := fun q => q.elim0
  left := Fin.elim0
  left_mem := fun l => l.elim0

open Diagram Diagram.Example in
/-- The trefoil realised both ways: the code of `projectedTrefoil true` is placed on the plane
diagram `trefoilPlane`, crossing by crossing its sign and the local writhe of the plane diagram are
both `-1`, and both writhes are `-3`; at the same points the mirror record and the mirror plane
diagram both have the sign `1`. -/
theorem sign_projectedTrefoil :
    (OrientedTangleDiagram.toCode (projectedTrefoil true)).1.Presents
        (OrientedTangleDiagram.toCode (projectedTrefoil true)).2 trefoilPlane ∧
      (∀ c : Fin 3, (projectedTrefoil true).sign c = -1 ∧
        trefoilPlane.localWrithe (trefoilPlane 0 (trefoilParam (trefoilSlot (c, 0)))) = -1) ∧
      (∀ c : Fin 3, (projectedTrefoil false).sign c = 1 ∧
        trefoilPlane.mirror.localWrithe
          (trefoilPlane 0 (trefoilParam (trefoilSlot (c, 0)))) = 1) ∧
      ((projectedTrefoil true).numPositive : ℤ) - (projectedTrefoil true).numNegative =
        trefoilPlane.writhe ∧ trefoilPlane.writhe = -3 := by
  have hedge : ∀ d : Fin 3 × ZMod 4,
      (OrientedTangleDiagram.toCode (projectedTrefoil true)).1.edge d = trefoilEdge d := by
    rintro ⟨c, p⟩
    fin_cases c <;> fin_cases p <;> rfl
  have hout : ∀ (b : Bool) (d : Fin 3 × ZMod 4),
      (OrientedTangleDiagram.toCode (projectedTrefoil b)).2.out d = decide (d.2 = 2 ∨ d.2 = 3) := by
    rintro b ⟨c, p⟩
    fin_cases p <;> rfl
  have hM : (OrientedTangleDiagram.toCode (projectedTrefoil true)).1.IsMarking
      (OrientedTangleDiagram.toCode (projectedTrefoil true)).2 trefoilPlane (fun _ => 0)
      (fun d => trefoilParam (trefoilSlot d)) :=
    ⟨fun d => ⟨rfl, congrArg trefoilParam (trefoilSlot_opp d)⟩,
      fun c => trefoilPlane_trefoilParam_eq 0 0 (trefoilSlot_zero_one c).1,
      fun c => ⟨fun _ => z_trefoilParam_of_even (trefoilSlot_zero_one c).2, fun _ => rfl⟩,
      fun c => ⟨fun _ => lt_of_lt_of_eq (by norm_num)
        (planeDet_deriv_trefoilPlane 0 0 (trefoilSlot_zero_one c).2
          (trefoilSlot_zero_one c).1).symm,
        fun _ => (hout true (c, 0)).trans (hout true (c, 1)).symm⟩,
      bijOn_trefoilPlane 0,
      fun d hd => ⟨Real.pi / 3, by positivity,
        (hedge d).symm ▸ sameParam_trefoilParam (trefoilSlot_edge d ((hout true d).symm.trans hd)),
        trefoilPlane_not_mem_crossings 0 _⟩,
      card_trefoilPlane_free.symm⟩
  obtain ⟨hs, hw⟩ := sign_eq_localWrithe_of_presents (projectedTrefoil true) trefoilPlane _ _ hM
  have hv : (∀ c : Fin 3, (projectedTrefoil true).sign c = -1) ∧
      (∀ c : Fin 3, (projectedTrefoil false).sign c = 1) ∧
      ((projectedTrefoil true).numPositive : ℤ) - (projectedTrefoil true).numNegative = -3 := by
    refine ⟨fun c => ?_, fun c => ?_, by decide⟩ <;> fin_cases c <;> rfl
  refine ⟨⟨_, _, hM⟩, fun c => ⟨hv.1 c, (hs c).symm.trans (hv.1 c)⟩, fun c => ⟨hv.2.1 c, ?_⟩, hw,
    hw.symm.trans hv.2.2⟩
  have heq : trefoilPlane.mirror 0 (trefoilParam (trefoilSlot (c, 0))) =
      trefoilPlane.mirror 0 (trefoilParam (trefoilSlot (c, 1))) :=
    (trefoilPlane_trefoilParam_eq 0 0 (trefoilSlot_zero_one c).1).1
  have h := sign_eq_localWrithe (projectedTrefoil false) c trefoilPlane.mirror heq
    (trefoilPlane_trefoilParam_eq 0 0 (trefoilSlot_zero_one c).1).2
    ⟨fun h => absurd h Bool.false_ne_true,
      fun h => absurd (z_trefoilParam_of_even (trefoilSlot_zero_one c).2) h.2⟩
    ⟨fun _ => lt_of_lt_of_eq (by norm_num)
      (planeDet_deriv_trefoilPlane 0 0 (trefoilSlot_zero_one c).2
        (trefoilSlot_zero_one c).1).symm,
      fun _ => (hout false (c, 0)).trans (hout false (c, 1)).symm⟩
  exact h.symm.trans (hv.2.1 c)

end BarNatan.OrientedTangleDiagramSanity
