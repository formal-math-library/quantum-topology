/-
Tests for the planar composition of smoothings and the smoothings of a tangle diagram.
-/
import Canon.BarNatan.Movie
import Canon.BarNatan.PlanarComposition
import Canon.BarNatan.PlanarSmoothing
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.BarNatan.PlanarAssoc
import Canon.Lemmas.BarNatan.PlanarUnit

namespace BarNatan.PlanarSmoothingSanity

open BarNatan TangleDiagram

/-! ### Diagrams used in the tests -/

/-- A single arc in a disk with two boundary points, with `n` loops. -/
def cup (n : ℕ) : Smoothing 2 where
  pair := ![1, 0]
  pair_pair := by decide
  pair_ne := by decide
  noncrossing := by decide
  Loop := Fin n

/-- The arc diagram with one hole carrying two marked points, which are joined by an arc, no
marked point on the outer circle, and `n` closed arcs. -/
def closeUp (n : ℕ) : ArcDiagram (Fin 1) (fun _ => 2) 0 where
  pair := Sum.elim (fun q => q.elim0) (fun y => Sum.inr ⟨y.1, ![1, 0] y.2⟩)
  loops := n

/-- Four marked points on the outer circle joined crosswise, `0` to `2` and `1` to `3`, and no
hole: these two arcs cannot be drawn disjointly in a disk. -/
def crossed : ArcDiagram (Fin 0) (fun i => i.elim0) 4 where
  pair := Sum.map (fun q => ![2, 3, 0, 1] q) id
  loops := 0

/-- Two strands that cross once in a disk with four ends, the end `p` being joined to the dart
`p` of the crossing. -/
def crossing (o : Bool) : TangleDiagram 4 :=
  ofTable 4 1 ![4, 5, 6, 7, 0, 1, 2, 3] (fun _ => o) 4 ![0, 1, 2, 3, 3, 0, 1, 2] 3

/-- The arc diagram with one hole carrying four marked points, of which `0` is joined to `1` and
`2` to `3`, and no marked point on the outer circle. -/
def closeCrossing : ArcDiagram (Fin 1) (fun _ => 4) 0 where
  pair := Sum.elim (fun q => q.elim0) (fun y => Sum.inr ⟨y.1, ![1, 0, 3, 2] y.2⟩)
  loops := 0

/-- A closed diagram of the Hopf link, the closure of a braid on two strands with two crossings
one above the other: at each crossing the darts `0`, `1` are the lower ends and the darts `3`,
`2` the upper ends above them; the upper ends of the first crossing are joined to the lower ends
of the second, and the upper ends of the second to the lower ends of the first around the
outside.  The bit tells which strand is over, at both crossings. -/
def hopf (o : Bool) : TangleDiagram 0 :=
  ofTable 0 2 ![7, 6, 5, 4, 3, 2, 1, 0] (fun _ => o) 4 ![0, 1, 2, 3, 0, 3, 2, 1] 0

/-- A closed diagram of the trefoil, the closure of a braid on two strands with three crossings,
drawn as `hopf`.  The bit tells which strand is over, at all three crossings. -/
def trefoil (o : Bool) : TangleDiagram 0 :=
  ofTable 0 3 ![11, 10, 5, 4, 3, 2, 9, 8, 7, 6, 1, 0] (fun _ => o) 5
    ![0, 1, 2, 3, 0, 3, 2, 4, 0, 4, 2, 1] 0

/-- The arcs of a smoothing, listed by their other ends. -/
def arcs {k : ℕ} (O : Smoothing k) : List (Fin k) := List.ofFn O.pair

/-- The number of loops of a smoothing. -/
def numLoops {k : ℕ} (O : Smoothing k) : ℕ := Fintype.card O.Loop

/-! ### The two smoothings of a crossing -/

/-- When the strand through the darts `0` and `2` is over, the `0`-smoothing joins the dart `0`
to the dart `3`, the next one clockwise, and the dart `2` to the dart `1`; the `1`-smoothing joins
the dart `0` to the dart `1` and the dart `2` to the dart `3`.  When the other strand is over
the two smoothings are exchanged. -/
theorem crossingSmoothing_arcs : arcs (crossingSmoothing false false) = [3, 2, 1, 0] ∧
    arcs (crossingSmoothing false true) = [1, 0, 3, 2] ∧
    arcs (crossingSmoothing true false) = [1, 0, 3, 2] ∧
    arcs (crossingSmoothing true true) = [3, 2, 1, 0] := by
  decide

/-- The `0`-smoothing joins each dart of the over strand to the next dart clockwise, and the
`1`-smoothing joins it to the next dart counterclockwise. -/
theorem crossingSmoothing_over : ∀ (o : Bool) (p : Fin 4),
    (decide (p = 1 ∨ p = 3) == o) = true →
      (crossingSmoothing o false).pair p = p - 1 ∧ (crossingSmoothing o true).pair p = p + 1 := by
  decide

/-- The two smoothings of a crossing are different, and changing the crossing exchanges them. -/
theorem crossingSmoothing_ne : ∀ o : Bool,
    arcs (crossingSmoothing o false) ≠ arcs (crossingSmoothing o true) ∧
    arcs (crossingSmoothing (!o) false) = arcs (crossingSmoothing o true) := by
  decide

/-- Turning a crossing by a quarter turn exchanges its two smoothings: in one smoothing the dart
`p + 1` is joined to the dart that follows the partner of the dart `p` in the other one. -/
theorem crossingSmoothing_rot : ∀ (o b : Bool) (p : Fin 4),
    (crossingSmoothing o b).pair (p + 1) = (crossingSmoothing o (!b)).pair p + 1 := by
  decide

/-- The saddle at a crossing runs from its `0`-smoothing to its `1`-smoothing: the cobordism
`BarNatan.crossingCob` between these two smoothings is one surface through the four vertical
lines over the darts, of genus `0`, with no closed component and of weight `-1`, that is, a disk
with four boundary points; from a smoothing to itself the same construction gives the product
cobordism, whose two curtains keep the lines over the opposite darts `0` and `2` apart. -/
theorem crossingSmoothing_saddle : ∀ o : Bool,
    (∀ x y, (crossingCob o false true).rel.r x y) ∧
      (∀ x, (crossingCob o false true).genus x = 0) ∧
      (crossingCob o false true).closed = 0 ∧
      (crossingCob o false true).weight (Sum.inl 0) = -1 ∧
      ∀ b, crossingCob o b b = Cobordism.id (crossingSmoothing o b) ∧
        ¬ (crossingCob o b b).rel.r (Sum.inl 0) (Sum.inl 2) := by
  decide

/-- A smoothing of a crossing has no loops. -/
theorem crossingSmoothing_numLoops (o b : Bool) : numLoops (crossingSmoothing o b) = 0 :=
  rfl

/-- Changing a crossing exchanges its two smoothings, as smoothings and not only as lists of
arcs. -/
theorem crossingSmoothing_not (o b : Bool) :
    crossingSmoothing (!o) b = crossingSmoothing o (!b) := by
  have h : (crossingSmoothing (!o) b).pair = (crossingSmoothing o (!b)).pair := by
    revert o b
    decide
  unfold crossingSmoothing at h ⊢
  simp only [Smoothing.mk.injEq, heq_eq_eq, and_true]
  exact h

/-- The smoothings of a crossing pair the darts as the smoothings of a crossing of a link diagram
do: the `0`-smoothing is the `A`-smoothing, the `1`-smoothing the `B`-smoothing. -/
theorem crossingSmoothing_eq_smooth (D : Diagram.PD) (s : D.State) (c : D.Crossing) (p : Fin 4) :
    D.smooth s (c, p) = (c, (crossingSmoothing (D.oddOver c) (s c)).pair p) := by
  unfold Diagram.PD.smooth
  rw [D.isOver_eq c p]
  change (if (decide (p = 1 ∨ p = 3) == D.oddOver c) = s c then (c, p + 1) else (c, p - 1)) =
    (c, if (decide (p = 1 ∨ p = 3) == D.oddOver c) = s c then p + 1 else p - 1)
  split_ifs <;> rfl

/-! ### Smoothings of tangle diagrams -/

/-- The smoothings of a single crossing in a disk are the two smoothings of the crossing. -/
theorem smoothing_crossing : ∀ o b : Bool,
    arcs ((crossing o).smoothing fun _ => b) = arcs (crossingSmoothing o b) ∧
      numLoops ((crossing o).smoothing fun _ => b) = 0 := by
  decide

/-- A diagram without crossings has one state, and its smoothing is the diagram itself. -/
theorem smoothing_strand_parallel : arcs (strand.smoothing Fin.elim0) = [1, 0] ∧
    numLoops (strand.smoothing Fin.elim0) = 0 ∧
    arcs (parallel.smoothing Fin.elim0) = [3, 2, 1, 0] ∧
    numLoops (parallel.smoothing Fin.elim0) = 0 := by
  decide

/-- The closed curves without crossings of a diagram are loops of its smoothing: the smoothing
of the empty diagram has no loop, and that of the diagram of two closed curves has two. -/
theorem smoothing_circles :
    numLoops ((circles 0).smoothing Fin.elim0) = 0 ∧
      numLoops ((circles 2).smoothing Fin.elim0) = 2 := by
  decide

/-- Every closed curve without crossings of a diagram is a loop of each of its smoothings. -/
theorem loops_le_numLoops_smoothing {k : ℕ} (T : TangleDiagram k) (s : T.State) :
    T.arcs.loops ≤ numLoops (T.smoothing s) := by
  unfold numLoops TangleDiagram.smoothing ArcDiagram.smoothing
  simp only [ArcDiagram.SmoothingLoop]
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.le_add_right _ _

/-- The two smoothings of a strand with a curl: one is a strand together with a loop, the other a
strand alone; which one has the loop depends on which passage is over. -/
theorem smoothing_kink : ∀ b b' : Bool, arcs ((kink b).smoothing fun _ => b') = [1, 0] ∧
    numLoops ((kink b).smoothing fun _ => b') = if b = b' then 1 else 0 := by
  decide

/-- The four smoothings of the diagram of the second move: the state `(0, 1)` gives the two
parallel strands, the state `(1, 0)` gives the two arcs joining neighbouring ends together with a
loop, and the two other states give these two arcs alone. -/
theorem smoothing_bigon : arcs (bigon.smoothing ![false, true]) = [3, 2, 1, 0] ∧
    numLoops (bigon.smoothing ![false, true]) = 0 ∧
    arcs (bigon.smoothing ![true, false]) = [1, 0, 3, 2] ∧
    numLoops (bigon.smoothing ![true, false]) = 1 ∧
    arcs (bigon.smoothing ![false, false]) = [1, 0, 3, 2] ∧
    numLoops (bigon.smoothing ![false, false]) = 0 ∧
    arcs (bigon.smoothing ![true, true]) = [1, 0, 3, 2] ∧
    numLoops (bigon.smoothing ![true, true]) = 0 := by
  decide

/-- The smoothing of the second move without loop is the diagram after the move. -/
theorem smoothing_bigon_parallel :
    arcs (bigon.smoothing ![false, true]) = arcs (parallel.smoothing Fin.elim0) := by
  decide

/-- The smoothings of the closed diagram of the Hopf link have no arcs and two circles when both
crossings are smoothed alike, one circle otherwise, whichever strand is over. -/
theorem smoothing_hopf : ∀ (o : Bool) (s : Fin 2 → Bool),
    numLoops ((hopf o).smoothing s) = if s 0 = s 1 then 2 else 1 := by
  decide

/-- The cube of smoothings of the closed diagram of the trefoil: a state with `0`, `1`, `2`, `3`
crossings in the `1`-smoothing has `2`, `1`, `2`, `3` circles, whichever crossings they are; for
the diagram with the other strand over at every crossing these numbers are `3`, `2`, `1`, `2`. -/
theorem smoothing_trefoil : ∀ s : Fin 3 → Bool,
    numLoops ((trefoil false).smoothing s) =
        ![2, 1, 2, 3] ⟨(Finset.univ.filter fun c => s c = true).card % 4, by omega⟩ ∧
      numLoops ((trefoil true).smoothing s) =
        ![3, 2, 1, 2] ⟨(Finset.univ.filter fun c => s c = true).card % 4, by omega⟩ := by
  decide +kernel

/-- Among the eight smoothings of the diagram of the third move, with the three strands at
increasing heights, exactly one has a loop: the state `(0, 1, 0)`, which cuts the small triangle
between the three crossings off from the strands. -/
theorem smoothing_triangle : ∀ s : Fin 3 → Bool,
    numLoops ((triangle 1).smoothing s) = if s = ![false, true, false] then 1 else 0 := by
  decide +kernel

/-- Changing all the crossings of a tangle diagram exchanges the `0`-smoothing and the
`1`-smoothing at every crossing: the smoothing of the changed diagram at a state is the smoothing
of the diagram at the opposite state. -/
theorem smoothing_not {k : ℕ} (T : TangleDiagram k) (s : T.State) :
    ({ T with oddOver := fun c => !T.oddOver c } : TangleDiagram k).smoothing s =
      T.smoothing fun c => !s c :=
  congrArg T.arcs.smoothing (funext fun c => crossingSmoothing_not (T.oddOver c) (s c))

/-! ### Placing smoothings into the holes of an arc diagram -/

/-- The diagram with radial arcs changes nothing. -/
theorem smoothing_radial : ∀ o b : Bool,
    arcs ((ArcDiagram.radial 4).smoothing fun _ => crossingSmoothing o b) =
      arcs (crossingSmoothing o b) ∧
    numLoops ((ArcDiagram.radial 4).smoothing fun _ => crossingSmoothing o b) = 0 := by
  decide

/-- The smoothing of a disk with six boundary points that joins the points `0` and `1`, the
points `2` and `5`, and the points `3` and `4`; its mirror image joins `0` and `3`, `1` and `2`,
`4` and `5`. -/
def nested : Smoothing 6 where
  pair := ![1, 0, 5, 4, 3, 2]
  pair_pair := by decide
  pair_ne := by decide
  noncrossing := by decide
  Loop := Fin 0

/-- The diagram with radial arcs changes nothing on a smoothing that differs from its mirror
image and from its rotations by one point. -/
theorem smoothing_radial_nested :
    arcs ((ArcDiagram.radial 6).smoothing fun _ => nested) = [1, 0, 5, 4, 3, 2] ∧
      numLoops ((ArcDiagram.radial 6).smoothing fun _ => nested) = 0 := by
  decide

/-- Closing up an arc gives a loop, which is added to the closed arcs of the diagram and to the
loops of the smoothing placed into the hole. -/
theorem smoothing_closeUp : numLoops ((closeUp 0).smoothing fun _ => cup 0) = 1 ∧
    numLoops ((closeUp 2).smoothing fun _ => cup 0) = 3 ∧
    numLoops ((closeUp 0).smoothing fun _ => cup 3) = 4 ∧
    numLoops ((closeUp 2).smoothing fun _ => cup 3) = 6 := by
  decide

/-- Closing up a smoothing of a crossing: the smoothing that joins the darts `0` and `3`, `1` and
`2` closes up to one circle, the smoothing that joins `0` and `1`, `2` and `3` to two circles. -/
theorem smoothing_closeCrossing :
    numLoops (closeCrossing.smoothing fun _ => crossingSmoothing false false) = 1 ∧
      numLoops (closeCrossing.smoothing fun _ => crossingSmoothing false true) = 2 := by
  decide

/-- The arc diagram with six marked points on the outer circle and two holes side by side, the
first with two and the second with four marked points, in which every arc runs from a hole to
the outer circle: the marked points `0`, `1` of the first hole are joined to the points `0`, `1`
of the outer circle, and the marked points `0`, `1`, `2`, `3` of the second hole to the points
`2`, `3`, `4`, `5`. -/
def beside : ArcDiagram (Fin 2) ![2, 4] 6 where
  pair := fun x => match x with
    | Sum.inl q => if h : (q : ℕ) < 2 then Sum.inr ⟨0, ⟨q, h⟩⟩
        else Sum.inr ⟨1, ⟨q - 2, show (q : ℕ) - 2 < 4 by omega⟩⟩
    | Sum.inr ⟨0, p⟩ => Sum.inl ⟨p, Nat.lt_of_lt_of_le (show (p : ℕ) < 2 from p.2) (by decide)⟩
    | Sum.inr ⟨1, p⟩ => Sum.inl ⟨p + 2, Nat.add_lt_add_right (show (p : ℕ) < 4 from p.2) 2⟩
  loops := 0

/-- An arc with `n` loops for the first hole of `beside` and a smoothing of a crossing for the
second. -/
def besidePieces (n : ℕ) (o b : Bool) : ∀ i : Fin 2, Smoothing (![2, 4] i)
  | 0 => cup n
  | 1 => crossingSmoothing o b

/-- Two smoothings side by side: an arc with two loops and a smoothing of a crossing, placed into
the two holes of `beside`, give the arc between the points `0` and `1` beside the two arcs of the
smoothing of the crossing on the points `2` to `5`, with the two loops. -/
theorem smoothing_beside :
    arcs (beside.smoothing (besidePieces 2 false false)) = [1, 0, 5, 4, 3, 2] ∧
    arcs (beside.smoothing (besidePieces 2 false true)) = [1, 0, 3, 2, 5, 4] ∧
    ∀ o b : Bool, numLoops (beside.smoothing (besidePieces 2 o b)) = 2 := by
  decide

/-- A smoothing read as an arc diagram without holes gives itself back: the same arcs and as many
loops, here for three nested and adjacent arcs and for an arc with three loops. -/
theorem smoothing_toArcDiagram :
    arcs (nested.toArcDiagram.smoothing fun i => i.elim0) = [1, 0, 5, 4, 3, 2] ∧
      numLoops (nested.toArcDiagram.smoothing fun i => i.elim0) = 0 ∧
      arcs ((cup 3).toArcDiagram.smoothing fun i => i.elim0) = [1, 0] ∧
      numLoops ((cup 3).toArcDiagram.smoothing fun i => i.elim0) = 3 := by
  decide

set_option synthInstance.maxSize 2048 in
/-- The curve through the marked points of the closed up arc is a loop: both marked points of the
hole lie on one closed curve. -/
theorem onCurve_closeUp : ∃ γ : (closeUp 0).SubstLoop fun _ => (cup 0).toArcDiagram,
    (closeUp 0).OnCurve (fun _ => cup 0) (Sum.inl (Sum.inr ⟨0, 0⟩))
      (Sum.inr (Sum.inr (Sum.inr γ))) ∧
    (closeUp 0).OnCurve (fun _ => cup 0) (Sum.inl (Sum.inr ⟨0, 1⟩))
      (Sum.inr (Sum.inr (Sum.inr γ))) :=
  ⟨⟨Quotient.mk _ (Sum.inl (Sum.inr ⟨0, 0⟩)), by decide⟩, rfl, Quotient.sound (by decide)⟩

set_option synthInstance.maxSize 2048 in
/-- In the diagram with radial arcs, the marked point `p` of the hole lies on the arcs of the
result that end at `p` and at the other end of the arc of the smoothing at `p`, and on no other
arc. -/
theorem onCurve_radial : ∀ p q : Fin 4,
    (ArcDiagram.radial 4).OnCurve (fun _ => crossingSmoothing false true)
      (Sum.inl (Sum.inr ⟨0, p⟩)) (Sum.inl q) ↔
        (q = p ∨ q = (crossingSmoothing false true).pair p) := by
  simp only [ArcDiagram.OnCurve, Sum.elim_inl]
  decide

/-- The composed curves of an arc diagram that is not planar may cross; the value is then the
smoothing that joins the points `0` and `1` and the points `2` and `3`. -/
theorem smoothing_crossed : ¬ crossed.IsDrawable ∧
    List.ofFn (crossed.smoothingPair fun i => i.elim0) = [2, 3, 0, 1] ∧
    arcs (crossed.smoothing fun i => i.elim0) = [1, 0, 3, 2] := by
  decide

/-- The pairing used outside planar diagrams joins consecutive points, and leaves the last of an
odd number of points alone. -/
theorem pairUp_values : List.ofFn (pairUp 6) = [1, 0, 3, 2, 5, 4] ∧
    List.ofFn (pairUp 5) = [1, 0, 3, 2, 4] := by
  decide

/-- A smoothing, read as an arc diagram without holes, is planar; this is checked on the two
smoothings of a crossing and on a single arc. -/
theorem toArcDiagram_isDrawable : (∀ o b : Bool, (crossingSmoothing o b).toArcDiagram.IsDrawable) ∧
    (cup 2).toArcDiagram.IsDrawable ∧ (cup 2).toArcDiagram.loops = 2 := by
  decide

/-! ### Planar diagrams: the value is the composed smoothing, and the laws of a planar algebra -/

section Planar

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- In a planar arc diagram the replacement arcs are never used: the arc of `D.smoothing O` at a
point `q` of the outer circle ends at the other end `D.smoothingPair O q` of the curve through
`q` made of arcs of `D` and of the `O i`, and that end lies on the curve named by `q`. -/
theorem smoothing_pair_of_isDrawable (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (O : ∀ i, Smoothing (ks i)) (q : Fin k) :
    (D.smoothing O).pair q = D.smoothingPair O q ∧
      D.OnCurve O (Sum.inl (Sum.inl ((D.smoothing O).pair q))) (Sum.inl q) := by
  refine ⟨hD.smoothing_pair O q, ?_⟩
  rw [hD.smoothing_pair O q]
  exact (curveSetoid (ArcDiagram.substArc_involutive D fun i => (O i).toArcDiagram)
    ArcDiagram.substSeam_involutive).symm (D.curveSetoid_smoothingPair O q)

/-- The radial diagrams act as identities on all smoothings: the result has the arcs of the
smoothing placed into the hole, and its loops. -/
theorem smoothing_radial_eq (O : Smoothing k) :
    (∀ q, ((ArcDiagram.radial k).smoothing fun _ => O).pair q = O.pair q) ∧
      Nonempty (((ArcDiagram.radial k).smoothing fun _ => O).Loop ≃ O.Loop) :=
  ⟨ArcDiagram.smoothing_pair_radial O, ⟨ArcDiagram.radialLoopEquiv O⟩⟩

/-- Associativity for planar arc diagrams: placing smoothings into the holes of the diagrams
`E i` and the results into the holes of `D` gives the same arcs, and as many loops, as placing
them all at once into the holes of the diagram `D.subst E`. -/
theorem smoothing_subst {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {ls : ∀ i, κ i → ℕ} (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable)
    (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) :
    (∀ q, ((D.subst E).smoothing O).pair q =
      (D.smoothing fun i => (E i).smoothing fun j => O ⟨i, j⟩).pair q) ∧
      Nonempty ((D.smoothing fun i => (E i).smoothing fun j => O ⟨i, j⟩).Loop ≃
        ((D.subst E).smoothing O).Loop) :=
  ⟨ArcDiagram.nestedSmoothing_pair D E O (fun i P q => (hE i).smoothing_pair P q)
      (fun P q => hD.smoothing_pair P q) (fun P q => (hD.subst hE).smoothing_pair P q),
    ⟨ArcDiagram.nestLoopEquiv D E O fun i P q => (hE i).smoothing_pair P q⟩⟩

/-- A tangle diagram lies in the disk, so the curves made of its arcs and of the smoothings of its
crossings do not cross: the arcs of the smoothing prescribed by a state are these curves, and the
value that is taken for crossing curves is never reached. -/
theorem smoothing_pair_eq (T : TangleDiagram k) (s : T.State) (q : Fin k) :
    (T.smoothing s).pair q =
      T.arcs.smoothingPair (fun c => crossingSmoothing (T.oddOver c) (s c)) q :=
  T.isRegions.1.smoothing_pair _ q

end Planar

end BarNatan.PlanarSmoothingSanity
