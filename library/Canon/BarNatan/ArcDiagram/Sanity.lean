/-
Tests for planar arc diagrams.
-/
import Canon.BarNatan.ArcDiagram
import Canon.Lemmas.BarNatan.Through
import Canon.Lemmas.Combinatorics.FlattenPos
import Canon.WFoam.Wiring
import Canon.Lemmas.BarNatan.SubstAssoc
import Canon.Lemmas.BarNatan.TangleAct

namespace BarNatan.ArcDiagramSanity

open BarNatan ArcDiagram

/-! ### Diagrams used in the tests -/

/-- The diagram without holes with four marked points on the outer circle and two arcs, one
joining the points `0` and `1`, the other the points `2` and `3`. -/
def cupCap : ArcDiagram (Fin 0) (fun i => i.elim0) 4 where
  pair := Sum.map (fun q => ![1, 0, 3, 2] q) id
  loops := 0

/-- Four marked points on the outer circle joined crosswise, `0` to `2` and `1` to `3`: these
two arcs cannot be drawn disjointly in a disk. -/
def crossed : ArcDiagram (Fin 0) (fun i => i.elim0) 4 where
  pair := Sum.map (fun q => ![2, 3, 0, 1] q) id
  loops := 0

/-- A diagram with two holes, each with four marked points, four marked points on the outer
circle, six arcs and one closed arc.  Two arcs run from the outer circle to the first hole, two
from the first hole to the second, and two from the second hole to the outer circle. -/
def chain : ArcDiagram (Fin 2) (fun _ => 4) 4 where
  pair := fun x => match x with
    | Sum.inl 0 => Sum.inr ⟨0, 0⟩
    | Sum.inl 1 => Sum.inr ⟨0, 1⟩
    | Sum.inl 2 => Sum.inr ⟨1, 2⟩
    | Sum.inl 3 => Sum.inr ⟨1, 3⟩
    | Sum.inr ⟨0, 0⟩ => Sum.inl 0
    | Sum.inr ⟨0, 1⟩ => Sum.inl 1
    | Sum.inr ⟨0, 2⟩ => Sum.inr ⟨1, 1⟩
    | Sum.inr ⟨0, 3⟩ => Sum.inr ⟨1, 0⟩
    | Sum.inr ⟨1, 0⟩ => Sum.inr ⟨0, 3⟩
    | Sum.inr ⟨1, 1⟩ => Sum.inr ⟨0, 2⟩
    | Sum.inr ⟨1, 2⟩ => Sum.inl 2
    | Sum.inr ⟨1, 3⟩ => Sum.inl 3
  loops := 1

/-- The diagram `chain` with the two arcs between the holes exchanged at the second hole: the
arcs now cross between the holes. -/
def chainCrossed : ArcDiagram (Fin 2) (fun _ => 4) 4 where
  pair := fun x => match x with
    | Sum.inl 0 => Sum.inr ⟨0, 0⟩
    | Sum.inl 1 => Sum.inr ⟨0, 1⟩
    | Sum.inl 2 => Sum.inr ⟨1, 2⟩
    | Sum.inl 3 => Sum.inr ⟨1, 3⟩
    | Sum.inr ⟨0, 0⟩ => Sum.inl 0
    | Sum.inr ⟨0, 1⟩ => Sum.inl 1
    | Sum.inr ⟨0, 2⟩ => Sum.inr ⟨1, 0⟩
    | Sum.inr ⟨0, 3⟩ => Sum.inr ⟨1, 1⟩
    | Sum.inr ⟨1, 0⟩ => Sum.inr ⟨0, 2⟩
    | Sum.inr ⟨1, 1⟩ => Sum.inr ⟨0, 3⟩
    | Sum.inr ⟨1, 2⟩ => Sum.inl 2
    | Sum.inr ⟨1, 3⟩ => Sum.inl 3
  loops := 0

/-- One hole with three marked points, joined to the three marked points of the outer circle in
the opposite cyclic order: the point `q` outside to the point `-q` of the hole.  This is the
mirror image of the radial diagram, and its arcs cannot be drawn disjointly. -/
def mirrored : ArcDiagram (Fin 1) (fun _ => 3) 3 where
  pair := Sum.elim (fun q => Sum.inr ⟨0, -q⟩) (fun y => Sum.inl (-y.2))
  loops := 0

/-- A single arc across a disk without holes, with strings of symbols on its (absent) holes. -/
def cup : ArcDiagram (Fin 0) (fun i => (Fin.elim0 i : List Bool).length) 2 where
  pair := Sum.map (fun q => ![1, 0] q) id
  loops := 0

/-- The diagram without holes and without marked points that consists of `n` closed arcs. -/
def loopsOnly (n : ℕ) : ArcDiagram (Fin 0) (fun i => i.elim0) 0 where
  pair := id
  pair_pair := fun _ => rfl
  pair_ne := fun x => Sum.elim (fun q => q.elim0) (fun y => y.1.elim0) x
  loops := n

/-- The diagram `cupCap` turned by one marked point: its arcs join the points `1` and `2` and the
points `3` and `0`. -/
def cupCapRot : ArcDiagram (Fin 0) (fun i => i.elim0) 4 where
  pair := Sum.map (fun q => ![3, 2, 1, 0] q) id
  loops := 0

/-- One hole with two marked points, which are joined by an arc, no marked point on the outer
circle, and `n` closed arcs. -/
def closeUp (n : ℕ) : ArcDiagram (Fin 1) (fun _ => 2) 0 where
  pair := Sum.elim (fun q => q.elim0) (fun y => Sum.inr ⟨y.1, ![1, 0] y.2⟩)
  loops := n

/-- A single arc across a disk without holes, and `n` closed arcs. -/
def arc (n : ℕ) : ArcDiagram (Fin 0) (fun i => i.elim0) 2 where
  pair := Sum.map (fun q => ![1, 0] q) id
  loops := n

/-- One hole with two marked points joined by an arc, and two marked points on the outer circle
joined by another arc. -/
def capCup : ArcDiagram (Fin 1) (fun _ => 2) 2 where
  pair := Sum.map (fun q => ![1, 0] q) (fun y => ⟨y.1, ![1, 0] y.2⟩)
  loops := 0

/-- The diagram `cupCap`, two arcs joining the points `0`, `1` and the points `2`, `3` of the
outer circle of a disk without holes, with strings of symbols on its (absent) holes. -/
def cupCapStr : ArcDiagram (Fin 0) (fun i => (Fin.elim0 i : List Bool).length) 4 where
  pair := Sum.map (fun q => ![1, 0, 3, 2] q) id
  loops := 0

/-- The diagram `crossed`, two arcs joining the points `0`, `2` and the points `1`, `3` of the
outer circle of a disk without holes, with strings of symbols on its (absent) holes. -/
def crossedStr : ArcDiagram (Fin 0) (fun i => (Fin.elim0 i : List Bool).length) 4 where
  pair := Sum.map (fun q => ![2, 3, 0, 1] q) id
  loops := 0

/-! ### The structure -/

/-- Every marked point is an end of exactly one arc, so the marked points come in pairs. -/
theorem even_card_arcEnd {ι : Type} [Fintype ι] {ks : ι → ℕ} {k : ℕ} (D : ArcDiagram ι ks k) :
    Even (Fintype.card (ArcEnd ι ks k)) :=
  even_card_of_involutive D.pair D.pair_pair D.pair_ne

/-- The number of marked points of an arc diagram, on the outer circle and on the holes together,
is even. -/
theorem even_add_sum {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k) :
    Even (k + ∑ i, ks i) := by
  have h := even_card_arcEnd D
  simpa [ArcEnd] using h

/-- There is no arc diagram without holes with a single marked point. -/
theorem isEmpty_arcDiagram_one : IsEmpty (ArcDiagram (Fin 0) (fun i => i.elim0) 1) :=
  ⟨fun D => by
    have h := even_add_sum D
    simp at h⟩

/-- There is no arc diagram with one hole carrying two marked points and one marked point on the
outer circle. -/
theorem isEmpty_arcDiagram_two_one : IsEmpty (ArcDiagram (Fin 1) (fun _ => 2) 1) :=
  ⟨fun D => by
    have h := even_add_sum D
    simp at h
    exact absurd h (by decide)⟩

/-- The arcs of the diagram `chain`, as a permutation, exchange the first marked point of the
outer circle and the first marked point of the first hole. -/
theorem chain_pairPerm : chain.pairPerm (Sum.inl 0) = Sum.inr ⟨0, 0⟩ ∧
    chain.pairPerm (Sum.inr ⟨0, 0⟩) = Sum.inl 0 := by
  decide

/-- The diagram with holes of two and of one marked points in which one arc joins the outer
circle to the first hole and another joins the first hole to the second. -/
def row : ArcDiagram (Fin 2) ![2, 1] 1 where
  pair := Sum.elim (fun _ => Sum.inr ⟨0, ⟨0, Nat.two_pos⟩⟩) fun y =>
    if y.1 = 1 then Sum.inr ⟨0, ⟨1, Nat.one_lt_two⟩⟩
    else if y.2.val = 0 then Sum.inl 0 else Sum.inr ⟨1, ⟨0, Nat.one_pos⟩⟩
  loops := 0

/-! ### Planarity -/

/-- The passage to the next marked point runs counterclockwise around a hole. -/
theorem rotPerm_hole : rotPerm (Fin 1) (fun _ => 3) 3 (Sum.inr ⟨0, 0⟩) = Sum.inr ⟨0, 1⟩ ∧
    rotPerm (Fin 1) (fun _ => 3) 3 (Sum.inr ⟨0, 2⟩) = Sum.inr ⟨0, 0⟩ := by
  decide

/-- The passage to the next marked point runs clockwise along the outer circle. -/
theorem rotPerm_outer : rotPerm (Fin 1) (fun _ => 3) 3 (Sum.inl 1) = Sum.inl 0 ∧
    rotPerm (Fin 1) (fun _ => 3) 3 (Sum.inl 0) = Sum.inl 2 := by
  decide

/-- Two disjoint arcs across a disk form a planar diagram. -/
theorem cupCap_isDrawable : cupCap.IsDrawable := by decide

/-- Two disjoint arcs cut the disk into three regions. -/
theorem cupCap_numFaces : cupCap.numFaces = 3 := by decide

/-- Two arcs joining four points of a circle crosswise do not form a planar diagram. -/
theorem crossed_not_isDrawable : ¬ crossed.IsDrawable := by decide

/-- Two arcs joining four points of a circle crosswise leave a single region: the surface they
are drawn on is a torus. -/
theorem crossed_numFaces : crossed.numFaces = 1 := by decide

/-- The diagram `chain` with two holes is planar. -/
theorem chain_isDrawable : chain.IsDrawable := by decide

/-- The diagram `chain` has five regions and one connected piece. -/
theorem chain_counts : chain.numFaces = 5 ∧ chain.numPieces = 1 := by decide

/-- A diagram in which the outer circle, a first hole and a second hole are joined in a row, so
that two of the circles are joined only through the third, is planar and has one piece. -/
theorem row_isDrawable : row.IsDrawable ∧ row.numPieces = 1 := by decide

/-- Exchanging two arcs between the holes of `chain` destroys planarity. -/
theorem chainCrossed_not_isDrawable : ¬ chainCrossed.IsDrawable := by decide

/-- The mirror image of the radial diagram with three arcs is not planar: the marked points of
the outer circle and of a hole are both numbered counterclockwise. -/
theorem mirrored_not_isDrawable : ¬ mirrored.IsDrawable := by decide

/-- The circles reached from a circle do not depend on the number of closed arcs. -/
theorem ball_loops {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    (D : ArcDiagram ι ks k) (n : ℕ) (c : Option ι) (m : ℕ) :
    ArcDiagram.ball { D with loops := n } c m = D.ball c m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show _ ∪ _ = _ ∪ _
    rw [ih]

/-- Planarity does not depend on the number of closed arcs. -/
theorem isDrawable_loops {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    (D : ArcDiagram ι ks k) (n : ℕ) :
    ArcDiagram.IsDrawable { D with loops := n } ↔ D.IsDrawable := by
  unfold ArcDiagram.IsDrawable ArcDiagram.numPieces
  simp only [ball_loops]
  exact Iff.rfl

/-- A diagram without marked points is planar, whatever the number of its closed arcs. -/
theorem loopsOnly_isDrawable (n : ℕ) : (loopsOnly n).IsDrawable :=
  (isDrawable_loops (loopsOnly 0) n).2 (by decide)

/-- A diagram without holes and without marked points is determined by the number of its closed
arcs, and every number occurs. -/
theorem loops_bijective :
    Function.Bijective fun D : ArcDiagram (Fin 0) (fun i => i.elim0) 0 => D.loops := by
  refine ⟨fun D D' h => ?_, fun n => ⟨loopsOnly n, rfl⟩⟩
  obtain ⟨p, hp, hn, l⟩ := D
  obtain ⟨p', hp', hn', l'⟩ := D'
  obtain rfl : p = p' := funext fun x => Sum.elim (fun q => q.elim0) (fun y => y.1.elim0) x
  obtain rfl : l = l' := h
  rfl

/-- A diagram whose arcs do not join the hole to the outer circle has two connected pieces, and
it is planar: Euler's formula is counted on each piece. -/
theorem capCup_isDrawable : capCup.IsDrawable ∧ capCup.numPieces = 2 ∧ capCup.numFaces = 4 := by
  decide

/-! ### Radial diagrams -/

/-- The radial arcs join equally numbered marked points of the outer circle and of the hole. -/
theorem radial_pair (k : ℕ) (q : Fin k) :
    (radial k).pair (Sum.inl q) = Sum.inr ⟨0, q⟩ ∧ (radial k).pair (Sum.inr ⟨0, q⟩) = Sum.inl q :=
  ⟨rfl, rfl⟩

/-- A radial diagram has no closed arc. -/
theorem radial_loops (k : ℕ) : (radial k).loops = 0 := rfl

/-- The radial diagrams with at most four arcs are planar. -/
theorem radial_isDrawable : (radial 0).IsDrawable ∧ (radial 1).IsDrawable ∧ (radial 2).IsDrawable ∧
    (radial 3).IsDrawable ∧ (radial 4).IsDrawable := by
  decide

/-- The radial diagram with three arcs has three regions, and its mirror image has one. -/
theorem radial_numFaces : (radial 3).numFaces = 3 ∧ mirrored.numFaces = 1 := by decide

/-- The radial diagram differs from its mirror image. -/
theorem radial_ne_mirrored : radial 3 ≠ mirrored := by
  intro h
  have h1 := congrArg (fun D => D.pair (Sum.inl 1)) h
  revert h1
  decide

/-! ### Placing diagrams into holes -/

/-- Placing a diagram into the hole of the radial diagram gives the diagram back: the arcs, with
the holes labelled accordingly, and the closed arcs. -/
theorem subst_radial_left : (∀ x : ArcEnd (Fin 2) (fun _ => 4) 4,
      ((radial 4).subst fun _ => chain).pair (Sum.map id (fun y => ⟨⟨0, y.1⟩, y.2⟩) x) =
        Sum.map id (fun y => ⟨⟨0, y.1⟩, y.2⟩) (chain.pair x)) ∧
    ((radial 4).subst fun _ => chain).loops = chain.loops := by
  decide

/-- Placing radial diagrams into all holes of a diagram gives the diagram back. -/
theorem subst_radial_right : (∀ x : ArcEnd (Fin 2) (fun _ => 4) 4,
      (chain.subst fun _ => radial 4).pair (Sum.map id (fun y => ⟨⟨y.1, 0⟩, y.2⟩) x) =
        Sum.map id (fun y => ⟨⟨y.1, 0⟩, y.2⟩) (chain.pair x)) ∧
    (chain.subst fun _ => radial 4).loops = chain.loops := by
  decide

/-- An arc placed into a hole whose two marked points are joined outside closes up: the result
has one closed arc more than the two diagrams together. -/
theorem subst_closeUp : ((closeUp 0).subst fun _ => arc 0).loops = 1 ∧
    ((closeUp 2).subst fun _ => arc 3).loops = 6 := by
  decide

/-- Two arcs in each hole of `chain`: the ends on the outer circle are joined in pairs, and the
two arcs between the holes close up with one arc of each piece to a closed arc, which is added
to the closed arc of `chain`. -/
theorem subst_chain_cupCap :
    (chain.subst fun _ => cupCap).pair (Sum.inl 0) = Sum.inl 1 ∧
    (chain.subst fun _ => cupCap).pair (Sum.inl 2) = Sum.inl 3 ∧
    (chain.subst fun _ => cupCap).loops = 2 ∧ (chain.subst fun _ => cupCap).IsDrawable := by
  decide

/-- The pieces are placed base point on base point: turning the pieces by one marked point
changes the result.  Here the arcs of the pieces now join the two sides of each hole, so the
result has two arcs across and no new closed arc. -/
theorem subst_chain_cupCapRot :
    (chain.subst fun _ => cupCapRot).pair (Sum.inl 0) = Sum.inl 3 ∧
    (chain.subst fun _ => cupCapRot).pair (Sum.inl 1) = Sum.inl 2 ∧
    (chain.subst fun _ => cupCapRot).loops = 1 ∧ (chain.subst fun _ => cupCapRot).IsDrawable := by
  decide

/-- Different pieces may be placed into different holes. -/
theorem subst_chain_mixed :
    (chain.subst ![cupCap, cupCapRot]).pair (Sum.inl 0) = Sum.inl 1 ∧
    (chain.subst ![cupCap, cupCapRot]).pair (Sum.inl 2) = Sum.inl 3 ∧
    (chain.subst ![cupCap, cupCapRot]).loops = 1 := by
  decide

/-- Placing two crossing arcs into the radial diagram gives two crossing arcs: the result is not
planar. -/
theorem subst_radial_crossed :
    ((radial 4).subst fun _ => crossed).pair (Sum.inl 0) = Sum.inl 2 ∧
    ¬ ((radial 4).subst fun _ => crossed).IsDrawable := by
  decide

/-- An instance of associativity in which closed arcs appear at different stages: placing `arc`
into `capCup` and the result into `closeUp` gives two closed arcs, one at each stage, and so does
placing `capCup` into `closeUp` first and `arc` into the result. -/
theorem subst_assoc_loops :
    (((closeUp 0).subst fun _ => capCup).subst fun _ => arc 0).loops = 2 ∧
    ((closeUp 0).subst fun _ => capCup.subst fun _ => arc 0).loops = 2 ∧
    ((closeUp 0).subst fun _ => capCup).loops = 1 ∧ (capCup.subst fun _ => arc 0).loops = 1 := by
  decide

set_option synthInstance.maxSize 2048 in
/-- The arc of a substituted diagram at a marked point is found by following arcs and crossing
seams: from the end `0` of `chain` with `cupCap` in its holes, the arc of `chain` leads to the
first hole, and the arc of `cupCap` there leads back to the seam point from which the arc of
`chain` to the end `1` starts. -/
theorem subst_through :
    substIncl ((chain.subst fun _ => cupCap).pair (Sum.inl 0)) =
      through (substArc chain fun _ => cupCap) substSeam (Sum.inl (Sum.inl 0)) ∧
    substArc chain (fun _ => cupCap) (Sum.inl (Sum.inl 0)) = Sum.inl (Sum.inr ⟨0, 0⟩) ∧
    substSeam (Sum.inl (Sum.inr ⟨0, 0⟩) : SubstEnd (Fin 2) (fun _ => 4) 4 (fun _ => Fin 0)
      (fun _ i => i.elim0)) = Sum.inr ⟨0, Sum.inl 0⟩ ∧
    substArc chain (fun _ => cupCap) (Sum.inr ⟨0, Sum.inl 0⟩) = Sum.inr ⟨0, Sum.inl 1⟩ := by
  decide

/-! ### The laws of placing diagrams into holes -/

/-- The radial diagram is a unit: placing any diagram into its hole gives that diagram back,
with the same arcs, once the inner holes are named as before, and the same number of closed
arcs. -/
theorem subst_radial_eq {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {ls : κ → ℕ}
    (E : ArcDiagram κ ls k) :
    (∀ z, Sum.map id (fun y => (⟨y.1.2, y.2⟩ : Σ j, Fin (ls j)))
        (((radial k).subst fun _ => E).pair z) =
      E.pair (Sum.map id (fun y => (⟨y.1.2, y.2⟩ : Σ j, Fin (ls j))) z)) ∧
    ((radial k).subst fun _ => E).loops = E.loops := by
  refine ⟨fun z => radialProj_subst_pair E z, ?_⟩
  have h := Fintype.card_eq_zero_iff.2 (radial_isEmpty_substLoop E)
  change (radial k).loops + ∑ _i : Fin 1, E.loops + Fintype.card (SubstLoop _ _) = _
  rw [h, radial_loops, Fin.sum_univ_one, zero_add, add_zero]

set_option synthInstance.maxSize 1024 in
/-- Placing diagrams into holes is associative: placing diagrams into the holes of diagrams that
are then placed into the holes of `D` gives the same diagram as placing them into the holes of
the composite, once the holes are renamed. -/
theorem subst_subst_eq {ι : Type*} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type*} {ls : ∀ i, κ i → ℕ}
    {μ : ∀ i, κ i → Type*} {ms : ∀ i j, μ i j → ℕ} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i j, Fintype (μ i j)]
    [∀ i j, DecidableEq (μ i j)] (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (F : ∀ i j, ArcDiagram (μ i j) (ms i j) (ls i j)) :
    ((D.subst E).subst fun p => F p.1 p.2).reindex (Equiv.sigmaAssoc fun i j => μ i j) =
      D.subst fun i => (E i).subst (F i) :=
  subst_assoc D E F

/-- Planar diagrams placed into the holes of a planar diagram give a planar diagram. -/
theorem subst_isDrawable {ι : Type} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {D : ArcDiagram ι ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}
    (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable) : (D.subst E).IsDrawable :=
  hD.subst hE

/-! ### Renaming the holes -/

/-- Exchanging the names of the two holes of `chain`: the end `0` is now joined to the hole `1`,
and the diagram is still planar, while the diagram with crossing arcs stays non-planar. -/
theorem reindex_swap :
    (chain.reindex (Equiv.swap 0 1)).pair (Sum.inl 0) = Sum.inr ⟨1, 0⟩ ∧
    (chain.reindex (Equiv.swap 0 1)).pair (Sum.inr ⟨0, 0⟩) = Sum.inr ⟨1, 3⟩ ∧
    (chain.reindex (Equiv.swap 0 1)).loops = 1 ∧
    (chain.reindex (Equiv.swap 0 1)).IsDrawable ∧
    ¬ (chainCrossed.reindex (Equiv.swap 0 1)).IsDrawable := by
  decide

/-! ### Oriented diagrams -/

/-- A single arc across a disk is oriented by the strings in, out and out, in, but neither by
in, in nor by out, out. -/
theorem cup_isOrientedBy :
    ArcDiagram.IsOrientedBy (fun i : Fin 0 => i.elim0) [true, false] cup ∧
    ArcDiagram.IsOrientedBy (fun i : Fin 0 => i.elim0) [false, true] cup ∧
    ¬ ArcDiagram.IsOrientedBy (fun i : Fin 0 => i.elim0) [true, true] cup ∧
    ¬ ArcDiagram.IsOrientedBy (fun i : Fin 0 => i.elim0) [false, false] cup := by
  decide

/-- A radial arc carries a strand of the tangle placed in the hole to the outer circle: the
radial diagram with two arcs is oriented exactly when the strings on the hole and on the outer
circle agree. -/
theorem radial_isOrientedBy :
    ArcDiagram.IsOrientedBy (fun _ => [true, false]) [true, false] (radial 2) ∧
    ArcDiagram.IsOrientedBy (fun _ => [false, false]) [false, false] (radial 2) ∧
    ¬ ArcDiagram.IsOrientedBy (fun _ => [true, false]) [false, true] (radial 2) ∧
    ¬ ArcDiagram.IsOrientedBy (fun _ => [true, true]) [true, false] (radial 2) := by
  decide

/-- An arc between two holes leaves the tangle in one hole and enters the tangle in the other:
the diagram `chain` is oriented when the two arcs from the first hole to the second leave the
first at its points `2`, `3` and enter the second at its points `1`, `0`. -/
theorem chain_isOrientedBy :
    ArcDiagram.IsOrientedBy (fun _ => [true, true, false, false]) [true, true, false, false]
      chain ∧
    ¬ ArcDiagram.IsOrientedBy (fun _ => [true, true, true, false]) [true, true, false, false]
      chain := by
  decide

/-- In an oriented diagram every arc between marked points has one end where it starts and one
end where it stops: as many marked points are starting points as are not. -/
theorem card_isStart {ι : Type} [Fintype ι] [DecidableEq ι] (ss : ι → List Bool) (s : List Bool)
    (D : ArcDiagram ι (fun i => (ss i).length) s.length) (h : D.IsOrientedBy ss s) :
    (Finset.univ.filter fun x => ArcDiagram.isStart ss s x = true).card =
      (Finset.univ.filter fun x => ArcDiagram.isStart ss s x = false).card := by
  refine Finset.card_bij (fun x _ => D.pair x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, by rw [h x, hx.2]; rfl⟩
  · intro x _ y _ hxy
    have := congrArg D.pair hxy
    rwa [D.pair_pair, D.pair_pair] at this
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨D.pair y, ?_, D.pair_pair y⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [h y, hy.2]; rfl⟩

/-- The radial diagram, which returns the tangle placed in its hole, is oriented by every string
of symbols, read on the hole and on the outer circle alike. -/
theorem radial_isOrientedBy_self (s : List Bool) :
    (radial s.length).IsOrientedBy (fun _ => s) s := by
  rintro (q | ⟨i, p⟩)
  · rfl
  · exact (Bool.not_not _).symm

/-- Which strings orient a diagram depends on the points that its arcs join, and not on
planarity.  The diagrams `cupCapStr` and `crossedStr` have the arcs of `cupCap` and of `crossed`.
The string in, out, in, out orients the two arcs joining `0` to `1` and `2` to `3`, and not the
crossing arcs joining `0` to `2` and `1` to `3`; the string in, in, out, out orients the crossing
arcs and not the others; the string in, out, out, in orients both. -/
theorem cupCapStr_crossedStr_isOrientedBy :
    cupCapStr.outerPair = cupCap.outerPair ∧ crossedStr.outerPair = crossed.outerPair ∧
    ArcDiagram.IsOrientedBy (fun i : Fin 0 => i.elim0) [true, false, true, false] cupCapStr ∧
    ¬ ArcDiagram.IsOrientedBy (fun i : Fin 0 => i.elim0) [true, false, true, false] crossedStr ∧
    ArcDiagram.IsOrientedBy (fun i : Fin 0 => i.elim0) [true, true, false, false] crossedStr ∧
    ¬ ArcDiagram.IsOrientedBy (fun i : Fin 0 => i.elim0) [true, true, false, false] cupCapStr ∧
    ArcDiagram.IsOrientedBy (fun i : Fin 0 => i.elim0) [true, false, false, true] cupCapStr ∧
    ArcDiagram.IsOrientedBy (fun i : Fin 0 => i.elim0) [true, false, false, true] crossedStr := by
  decide

/-- Reversing every strand of an oriented diagram gives an oriented diagram: the diagram `chain`
is oriented by the strings out, out, in, in on its two holes and on the outer circle, but no
longer when only the string of the outer circle is reversed. -/
theorem chain_isOrientedBy_reversed :
    ArcDiagram.IsOrientedBy (fun _ => [false, false, true, true]) [false, false, true, true]
      chain ∧
    ¬ ArcDiagram.IsOrientedBy (fun _ => [true, true, false, false]) [false, false, true, true]
      chain := by
  decide

/-- Connections that respect the directions compose: oriented diagrams placed into the holes of
an oriented diagram, the strings of their outer circles being the strings of the holes, form an
oriented diagram, whose holes carry the strings of the holes of the pieces. -/
theorem subst_isOrientedBy {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ι → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ss : ι → List Bool} {s : List Bool}
    {ts : ∀ i, κ i → List Bool} (D : ArcDiagram ι (fun i => (ss i).length) s.length)
    (hD : D.IsOrientedBy ss s)
    (E : ∀ i, ArcDiagram (κ i) (fun j => (ts i j).length) (ss i).length)
    (hE : ∀ i, (E i).IsOrientedBy (ts i) (ss i)) :
    ArcDiagram.IsOrientedBy (fun x : Σ i, κ i => ts x.1 x.2) s (D.subst E) := by
  let F : SubstEnd ι (fun i => (ss i).length) s.length κ (fun i j => (ts i j).length) → Bool :=
    Sum.elim (isStart ss s) fun y => isStart (ts y.1) (ss y.1) y.2
  have hF : ∀ z, F (substIncl z) = isStart (fun x : Σ i, κ i => ts x.1 x.2) s z := by
    rintro (q | ⟨⟨i, j⟩, p⟩) <;> rfl
  have hFa : ∀ z, F (substArc D E z) = !F z := by
    rintro (x | ⟨i, x⟩)
    · exact hD x
    · exact hE i x
  have hFb : ∀ z, substSeam z ≠ z → F (substSeam z) = !F z := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩) hz
    · exact absurd rfl hz
    · exact (Bool.not_not _).symm
    · rfl
    · exact absurd rfl hz
  intro x
  rw [← hF, substIncl_subst_pair, through_flip hFa hFb, hF]

/-- Renaming the holes of an oriented diagram gives an oriented diagram, each hole keeping its
string. -/
theorem reindex_isOrientedBy {ι ι' : Type} {ss : ι → List Bool} {s : List Bool}
    (D : ArcDiagram ι (fun i => (ss i).length) s.length) (hD : D.IsOrientedBy ss s)
    (e : ι ≃ ι') : ArcDiagram.IsOrientedBy (fun j => ss (e.symm j)) s (D.reindex e) := by
  have h : ∀ x, isStart (fun j => ss (e.symm j)) s x =
      isStart ss s (reindexEndSymm (ks := fun i => (ss i).length) e x) := by
    rintro (q | ⟨j, p⟩) <;> rfl
  intro x
  change isStart (fun j => ss (e.symm j)) s (reindexEnd e (D.pair (reindexEndSymm e x))) = _
  rw [h, reindexEndSymm_reindexEnd, hD, h]

/-- A diagram without holes has as many strands coming in as going out: if it is oriented by a
string on the outer circle, the string has as many symbols in as symbols out. -/
theorem card_in_eq_card_out {ι : Type} [IsEmpty ι] (ss : ι → List Bool) (s : List Bool)
    (D : ArcDiagram ι (fun i => (ss i).length) s.length) (h : D.IsOrientedBy ss s) :
    (Finset.univ.filter fun q : Fin s.length => s.get q = true).card =
      (Finset.univ.filter fun q : Fin s.length => s.get q = false).card := by
  have key : ∀ q, s.get (D.outerPair q) = !s.get q := fun q => by
    have := h (Sum.inl q)
    rw [← D.inl_outerPair q] at this
    exact this
  refine Finset.card_bij (fun q _ => D.outerPair q) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, by rw [key q, hq.2]; rfl⟩
  · intro q _ q' _ hqq'
    have := congrArg D.outerPair hqq'
    rwa [D.outerPair_outerPair, D.outerPair_outerPair] at this
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨D.outerPair q, ?_, D.outerPair_outerPair q⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [key q, hq.2]; rfl⟩

/-- No diagram without holes is oriented by the string in, in or by the string in, in, in, out:
a strand that comes in has to go out. -/
theorem not_isOrientedBy_of_unbalanced {ι : Type} [IsEmpty ι] (ss : ι → List Bool) :
    (∀ D : ArcDiagram ι (fun i => (ss i).length) 2, ¬ D.IsOrientedBy ss [true, true]) ∧
    ∀ D : ArcDiagram ι (fun i => (ss i).length) 4,
      ¬ D.IsOrientedBy ss [true, true, true, false] := by
  refine ⟨fun D h => ?_, fun D h => ?_⟩
  · exact absurd (card_in_eq_card_out ss [true, true] D h) (by decide)
  · exact absurd (card_in_eq_card_out ss [true, true, true, false] D h) (by decide)

/-! ### The directed wiring diagrams of `WFoamB.WiringDiagram` -/

/-- The boundary points of a directed wiring diagram with inputs `ins` and output `out`, which
`WFoamB.wireStops` numbers in one list, the output first and then the inputs in order, are the
marked points of the output and of the inputs. -/
def wiringEnd (ins : List (List Bool)) (out : List Bool) :
    Fin (WFoamB.wireStops ins out).length ≃
      ArcEnd (Fin ins.length) (fun i => ((ins.get i).map not).length) (out.map not).length :=
  (finCongr (show (WFoamB.wireStops ins out).length = out.length + ins.flatten.length by
      rw [WFoamB.wireStops, List.length_append, List.length_map])).trans
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (finCongr (List.length_map not).symm)
        ((List.sigmaFlattenEquiv ins).symm.trans
          (Equiv.sigmaCongrRight fun _ => finCongr (List.length_map not).symm))))

/-- At the boundary point of a marked point, a wire of a directed wiring diagram stops exactly
when no arc starts at the marked point. -/
theorem wireStops_wiringEnd_symm (ins : List (List Bool)) (out : List Bool)
    (x : ArcEnd (Fin ins.length) (fun i => ((ins.get i).map not).length) (out.map not).length) :
    (WFoamB.wireStops ins out)[(wiringEnd ins out).symm x] =
      !isStart (fun i => (ins.get i).map not) (out.map not) x := by
  rcases x with q | ⟨i, j⟩
  · have hq : (q : ℕ) < out.length := by simpa using q.2
    change (out ++ ins.flatten.map not)[(q : ℕ)]'(by
      rw [List.length_append]; exact Nat.lt_add_right _ hq) = _
    rw [List.getElem_append_left hq]
    simp [isStart]
  · change (out ++ ins.flatten.map not)[out.length +
      (List.sigmaFlattenEquiv ins ⟨i, Fin.cast (List.length_map not) j⟩ : ℕ)]'(by
        rw [List.length_append]
        exact Nat.add_lt_add_left
          (lt_of_lt_of_eq (Fin.is_lt _) (List.length_map not).symm) _) = _
    have := List.getElem_sigmaFlattenEquiv ins i (Fin.cast (List.length_map not) j)
    simp only [Fin.getElem_fin, List.get_eq_getElem, Fin.val_cast] at this
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [add_tsub_cancel_left, List.getElem_map, this]
    simp [isStart]

/-- A wire of a directed wiring diagram stops at a boundary point exactly when no arc starts at
the corresponding marked point. -/
theorem wireStops_getElem (ins : List (List Bool)) (out : List Bool)
    (p : Fin (WFoamB.wireStops ins out).length) :
    (WFoamB.wireStops ins out)[p] =
      !isStart (fun i => (ins.get i).map not) (out.map not) (wiringEnd ins out p) := by
  simpa using wireStops_wiringEnd_symm ins out (wiringEnd ins out p)

/-- The two codings of the oriented wiring diagram agree.  The directed wiring diagrams
`WFoamB.WiringDiagram ins out`, whose inputs and output are lists of directions with `true` for an
outgoing end, are the wiring diagrams oriented by the same lists with every entry negated, `true`
standing here for the symbol in: the pairing is carried through the bijection `wiringEnd` of the
boundary points, and the closed circles are counted alike. -/
def wiringEquiv (ins : List (List Bool)) (out : List Bool) :
    WFoamB.WiringDiagram ins out ≃
      {D : ArcDiagram (Fin ins.length) (fun i => ((ins.get i).map not).length)
          (out.map not).length //
        D.IsOrientedBy (fun i => (ins.get i).map not) (out.map not)} where
  toFun W :=
    ⟨{  pair := fun x => wiringEnd ins out (W.pair ((wiringEnd ins out).symm x))
        pair_pair := fun x => by
          rw [Equiv.symm_apply_apply, (W.isPairing _).1, Equiv.apply_symm_apply]
        pair_ne := fun x h => by
          have h1 := (W.isPairing ((wiringEnd ins out).symm x)).2
          simp only [(wiringEnd ins out).eq_symm_apply.2 h] at h1
          simp at h1
        loops := W.circles }, fun x => by
      have h1 := (W.isPairing ((wiringEnd ins out).symm x)).2
      rw [wireStops_getElem, wireStops_getElem, Equiv.apply_symm_apply] at h1
      change isStart _ _ (wiringEnd ins out (W.pair ((wiringEnd ins out).symm x))) = _
      cases h2 : isStart (fun i => (ins.get i).map not) (out.map not)
        (wiringEnd ins out (W.pair ((wiringEnd ins out).symm x))) <;>
      cases h3 : isStart (fun i => (ins.get i).map not) (out.map not) x <;> simp_all⟩
  invFun D :=
    { pair := fun p => (wiringEnd ins out).symm (D.1.pair (wiringEnd ins out p))
      isPairing := fun p => by
        refine ⟨by simp [D.1.pair_pair], ?_⟩
        rw [wireStops_getElem, wireStops_getElem, Equiv.apply_symm_apply, D.2]
      circles := D.1.loops }
  left_inv W := by
    cases W
    simp
  right_inv D := by
    rcases D with ⟨⟨pair, h1, h2, loops⟩, hD⟩
    simp

/-- The pairing of the oriented wiring diagram of a directed wiring diagram. -/
theorem wiringEquiv_pair (ins : List (List Bool)) (out : List Bool)
    (W : WFoamB.WiringDiagram ins out) (p : Fin (WFoamB.wireStops ins out).length) :
    (wiringEquiv ins out W).1.pair (wiringEnd ins out p) = wiringEnd ins out (W.pair p) := by
  change wiringEnd ins out (W.pair ((wiringEnd ins out).symm (wiringEnd ins out p))) = _
  rw [Equiv.symm_apply_apply]

/-- The closed circles of the oriented wiring diagram of a directed wiring diagram. -/
theorem wiringEquiv_loops (ins : List (List Bool)) (out : List Bool)
    (W : WFoamB.WiringDiagram ins out) : (wiringEquiv ins out W).1.loops = W.circles := rfl

/-- The identity wiring diagram on one strand, whose wires join the incoming ends and the outgoing
ends of the output and of the input, is the radial diagram with two arcs: its arcs join the point
`q` of the output to the point `q` of the input. -/
theorem wiringEquiv_strand (q : Fin 2) :
    (wiringEquiv [[false, true]] [false, true]
      (WFoamB.WiringDiagram.ofList [2, 3, 0, 1] 0 (by decide))).1.pair (Sum.inl q) =
      Sum.inr ⟨0, q⟩ := by
  fin_cases q <;> rfl

/-- The closure of a strand with one closed circle beside it: the oriented wiring diagram has
the arc joining the two points of its input and one closed circle. -/
theorem wiringEquiv_closure :
    (wiringEquiv [[false, true]] [] (WFoamB.WiringDiagram.ofList [1, 0] 1 (by decide))).1.pair
      (Sum.inr ⟨0, (0 : Fin 2)⟩) = Sum.inr ⟨0, (1 : Fin 2)⟩ ∧
    (wiringEquiv [[false, true]] [] (WFoamB.WiringDiagram.ofList [1, 0] 1 (by decide))).1.loops
      = 1 :=
  ⟨rfl, rfl⟩

/-- The directed wiring diagram of an oriented wiring diagram has the same wires, read through
the bijection `wiringEnd` of the boundary points, and as many closed circles. -/
theorem wiringEquiv_symm_pair (ins : List (List Bool)) (out : List Bool)
    (D : ArcDiagram (Fin ins.length) (fun i => ((ins.get i).map not).length) (out.map not).length)
    (hD : D.IsOrientedBy (fun i => (ins.get i).map not) (out.map not))
    (p : Fin (WFoamB.wireStops ins out).length) :
    wiringEnd ins out (((wiringEquiv ins out).symm ⟨D, hD⟩).pair p) =
        D.pair (wiringEnd ins out p) ∧
      ((wiringEquiv ins out).symm ⟨D, hD⟩).circles = D.loops :=
  ⟨Equiv.apply_symm_apply _ _, rfl⟩

end BarNatan.ArcDiagramSanity
