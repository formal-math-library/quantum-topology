/-
Boundary, gluing and disjoint union of cells of open–closed surfaces.
-/
import Canon.ChainFactorization.SurfaceCells
import Canon.Lemmas.ChainFactorization.Cellular.Quotient
import Canon.Lemmas.FurtherTheory.Costello.StableBasis
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Boundary, gluing and disjoint union of cells

The operations on lists of items from which Costello's complexes `D^d(α, β)` get their
differential, composition and disjoint union.  A combination of surfaces is a list of terms
`(e, l)`, standing for `Σ (-1)^e [l]`.  Some of the terms have small discs at nodes; `cellClass` is
the chain of stable cells that such a nodal surface stands for.

Signs follow one rule.  A stable disc is the product of an odd marker for each slot, in cyclic
order, and a line of degree `-3`, an annulus the same with a line of degree `-1`; every operation
multiplies markers on the left and reorders with the Koszul sign.

## Main definitions

* `ChainFactorization.CellList.boundaryTerms`: a disc or an annulus degenerates into two
  components meeting at a node.
* `ChainFactorization.CellList.glueTerms`: composition; each outgoing annulus is distributed along
  the incoming closed circle that it is glued to, and open boundaries become nodes.
* `ChainFactorization.SurfaceChains`, `ChainFactorization.chainClass`: the chains of `G(α, β)` in
  all degrees and the chain of a surface.
* `ChainFactorization.CellList.boundarySum`, `ChainFactorization.CellList.glueSum`: the boundary of
  a surface and the composite of two, as chains.
* `ChainFactorization.CellList.union`: disjoint union.

The linear maps on chains with these values are in `CellularGluing.ChainMaps`.
-/

universe w u

namespace ChainFactorization

variable {L : Type u} {W CI OI OO : Type}

/-- All ways to write a word as `P ++ B ++ R`. -/
def cuts {E : Type*} (w : List E) : List (List E × List E × List E) :=
  (List.range (w.length + 1)).flatMap fun i => (List.range (w.length + 1 - i)).map fun j =>
    (w.take i, (w.drop i).take j, w.drop (i + j))

/-- The brane after the last slot of a word. -/
def lastBrane (w : List (ℕ × Option L)) : Option L := w.getLast?.bind fun x => x.2

namespace CellItem

/-- A block `B` of a word `P ++ B ++ R` leaves for a new disc: what stays has the slot `0` in its
place, the new disc gets the slot `1`. -/
def splitWord (P B R : List (ℕ × Option L)) : List (ℕ × Option L) × List (ℕ × Option L) :=
  (P ++ (0, lastBrane B) :: R, B ++ [(1, lastBrane P)])

/-- Apply `f` to the word of a disc or annulus. -/
def modifyWord (f : List (ℕ × Option L) → List (ℕ × Option L)) :
    CellItem L W CI OI OO → CellItem L W CI OI OO
  | disc w => disc (f w)
  | annulus c w => annulus c (f w)
  | x => x

/-- The ways in which an item degenerates into two components meeting at a node, as listed
terms `(e, items)` standing for `(-1)^e [items]`: a block of at least two consecutive slots moves
to a new disc.  A disc keeps at least two slots; on an annulus the block may also wrap around the
marked point, which then goes to the new edge.  The exponent is that of moving the two new
markers to their places, together with `d` times the new cell dimension. -/
def splitTerms (d : ℤ) : CellItem L W CI OI OO → List (ℤ × List (CellItem L W CI OI OO))
  | disc w => (cuts w).filterMap fun (P, B, R) =>
      if P ≠ [] ∧ 2 ≤ B.length ∧ 2 ≤ P.length + R.length then
        some ((P.length : ℤ) + B.length * (R.length + 1) + d * B.length,
          [disc (splitWord P B R).1, disc (splitWord P B R).2, edge 0 1])
      else none
  | annulus c w =>
    (cuts w).filterMap (fun (P, B, R) =>
      if P ≠ [] ∧ 2 ≤ B.length then
        some ((P.length : ℤ) + B.length * (R.length + 1),
          [annulus c (splitWord P B R).1, disc (splitWord P B R).2, edge 0 1])
      else none) ++
    (cuts w).filterMap fun (P, M, R) =>
      if P ≠ [] ∧ 2 ≤ P.length + R.length then
        some ((P.length : ℤ) * (M.length + R.length + 1) + R.length,
          [annulus c ((0, lastBrane P) :: M), disc (R ++ P ++ [(1, lastBrane (P ++ M))]),
            edge 0 1])
      else none
  | _ => []

/-- Rename the indices of the boundaries. -/
def mapIndex {W' CI' OI' OO' : Type} (fW : W → W') (fCI : CI → CI') (fOI : OI → OI')
    (fOO : OO → OO') : CellItem L W CI OI OO → CellItem L W' CI' OI' OO'
  | freeDisc l => freeDisc l
  | disc w => disc w
  | annulus c w => annulus (fW c) w
  | edge a b => edge a b
  | closedIn c a => closedIn (fCI c) a
  | openIn o a => openIn (fOI o) a
  | openOut o a => openOut (fOO o) a

/-- Whether an item is a component with room for further slots: an annulus, or a disc with at
least three slots. -/
def isStable : CellItem L W CI OI OO → Bool
  | disc w => 3 ≤ w.length
  | annulus _ _ => true
  | _ => false

end CellItem

/-- All ways to cut a list into consecutive pieces, one for each entry of `room`, the pieces at
`false` entries being empty. -/
def distributions {E : Type*} : List Bool → List E → List (List (List E))
  | [], [] => [[]]
  | [], _ :: _ => []
  | false :: room, r => (distributions room r).map ([] :: ·)
  | true :: room, r => (List.range (r.length + 1)).flatMap fun i =>
      (distributions room (r.drop i)).map (r.take i :: ·)

/-- Put a block of slots right after the slot `x`, with the sign of moving its markers there from
the front of the list. -/
def insertAfter (d : ℤ) (x : ℕ) (B : List (ℕ × Option L)) :
    List (CellItem L W CI OI OO) → ℤ × List (CellItem L W CI OI OO)
  | [] => (0, [])
  | y :: l =>
    match y.word.findIdx? (fun z => z.1 = x) with
    | some i => ((B.length : ℤ) * (i + 1),
        y.modifyWord (fun w => w.take (i + 1) ++ B ++ w.drop (i + 1)) :: l)
    | none =>
      let r := insertAfter d x B l
      ((B.length : ℤ) * y.degree d + r.1, y :: r.2)

/-- The branes of a chain of corners and inserted blocks, `cur` being the brane at the start: each
corner gets the brane of the last slot inserted before it. -/
def cornerLabels : Option L → List (ℕ × List (ℕ × Option L)) → List (ℕ × Option L)
  | _, [] => []
  | cur, (x, B) :: rest => (x, cur) :: cornerLabels ((B.getLast?.map Prod.snd).getD cur) rest

namespace CellList

variable {α β γ α' β' : OpenClosedBoundary L}

/-- All ways of splitting one item of a list, with the sign of the degree before it. -/
def splitList (d : ℤ) :
    List (CellItem L W CI OI OO) → List (ℤ × List (CellItem L W CI OI OO))
  | [] => []
  | x :: l => (x.splitTerms d).map (fun t => (t.1, t.2 ++ l)) ++
      (splitList d l).map fun t => (x.degree d + t.1, x :: t.2)

/-- The terms `(e, t)`, each standing for `(-1)^e [t]`, of the boundary of a cell in `D^d(α, β)`:
the faces of codimension one, where one disc or annulus degenerates into two components meeting
at a new node.  A block of consecutive slots moves to a new disc; on an annulus the block may
contain the slot facing the closed marked point, which then faces the node. -/
def boundaryTerms (d : ℤ) (l : CellList α β) : List (ℤ × CellList α β) :=
  splitList d (l.map (CellItem.mapSlots (· + 2)))

section Glue

/-- Items of a pair of composable cells before the common boundary `β` is glued. -/
abbrev PairItem (α β γ : OpenClosedBoundary L) : Type u :=
  CellItem L (Fin γ.numClosed ⊕ Fin β.numClosed) (Fin α.numClosed ⊕ Fin β.numClosed)
    (Fin α.numOpen ⊕ Fin β.numOpen) (Fin γ.numOpen ⊕ Fin β.numOpen)

/-- The two cells side by side, the second one in front. -/
def pairList (l : CellList α β) (r : CellList β γ) : List (PairItem α β γ) :=
  r.map (fun x => (x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr Sum.inl) ++
    l.map (fun x => (x.mapSlots (2 * ·)).mapIndex Sum.inr Sum.inl Sum.inl Sum.inr)

/-- The corners along the circle of the incoming closed boundary at slot `s`, from that slot. -/
def circleCorners (g : List (PairItem α β γ)) (s : ℕ) : List ℕ :=
  let step : Equiv.Perm ℕ := CellItem.oppositeEnd g * CellItem.nextSlot g
  let later := (List.range (g.flatMap CellItem.word).length).map fun k => step^[k + 1] s
  s :: later.takeWhile (fun x => x != s)

/-- All ways of gluing the closed boundary `c` of `β` in the state `t`: the annulus is removed,
its first slot takes the place of the marked point and the others are distributed, in order, over
the corners of stable components along the circle, as read in the unglued pair `g₀`.  A surface
with a further slot at a corner of a smaller disc has a cell of lower dimension than the pair, so
it is no term of the composite chain. -/
def glueClosed (d : ℤ) (g₀ : List (PairItem α β γ)) (c : Fin β.numClosed)
    (t : ℤ × List (PairItem α β γ)) : List (ℤ × List (PairItem α β γ)) :=
  let pre := t.2.takeWhile fun x => x.annulusIndex != some (.inr c)
  match (g₀.filterMap CellItem.closedInIndex).lookup (.inr c), t.2.drop pre.length with
  | some s, .annulus _ (first :: rest) :: post =>
    let corners := circleCorners g₀ s
    let room := corners.map fun x =>
      g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x
    (distributions room rest).map fun pieces =>
      let blocks := corners.zip pieces
      let inserted := blocks.foldr
        (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
        (((rest.length : ℤ) * ((pre.map (CellItem.degree d)).sum + 1)), pre ++ post)
      let labels := cornerLabels first.2 blocks
      let relabel : ℕ × Option L → ℕ × Option L := fun z =>
        match labels.lookup z.1 with
        | some l => (if z.1 = s then first.1 else z.1, l)
        | none => z
      (t.1 + inserted.1,
        (inserted.2.filter fun x =>
          (x.closedInIndex.map Prod.fst) != some (Sum.inr c)).map
            (CellItem.modifyWord (List.map relabel)))
  | _, _ => []

/-- What becomes of an item of the unglued pair `g₀` when the open boundaries in `β` are glued: an
outgoing one becomes an edge from the slot of the incoming one that it meets. -/
def glueItem (g₀ : List (PairItem α β γ)) : PairItem α β γ →
    Option (CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen))
  | .freeDisc l => some (.freeDisc l)
  | .disc w => some (.disc w)
  | .annulus (.inl c) w => some (.annulus c w)
  | .edge a b => some (.edge a b)
  | .closedIn (.inl c) a => some (.closedIn c a)
  | .openIn (.inl o) a => some (.openIn o a)
  | .openOut (.inl o) a => some (.openOut o a)
  | .openOut (.inr o) b =>
    ((g₀.filterMap CellItem.openInIndex).lookup (.inr o)).map fun a => .edge a b
  | .openIn (.inr _) _ | .closedIn (.inr _) _ | .annulus (.inr _) _ => none

/-- The terms `(e, t)`, each standing for `(-1)^e [t]`, of the composite of a cell `l` from `α` to
`β` followed by a cell `r` from `β` to `γ`: the surfaces are glued along every boundary in `β`.
An outgoing closed boundary is glued to the incoming circle, the slots of its annulus being spread
in order over that circle in all ways that keep the degree; then the two points of each open
boundary become a node. -/
def glueTerms (d : ℤ) (l : CellList α β) (r : CellList β γ) : List (ℤ × CellList α γ) :=
  ((List.finRange β.numClosed).foldl (fun ts c => ts.flatMap (glueClosed d (pairList l r) c))
    [(0, pairList l r)]).map fun t => (t.1, t.2.filterMap (glueItem (pairList l r)))

end Glue

/-- The disjoint union of two cells, the boundaries of the second numbered after those of the
first. -/
def union {α'' β'' : OpenClosedBoundary L} (hα : α''.numClosed = α.numClosed + α'.numClosed ∧
      α''.numOpen = α.numOpen + α'.numOpen)
    (hβ : β''.numClosed = β.numClosed + β'.numClosed ∧ β''.numOpen = β.numOpen + β'.numOpen)
    (l : CellList α β) (r : CellList α' β') : CellList α'' β'' :=
  l.map (fun x => (x.mapSlots (2 * ·)).mapIndex
      (fun c => (Fin.castAdd _ c).cast hβ.1.symm) (fun c => (Fin.castAdd _ c).cast hα.1.symm)
      (fun o => (Fin.castAdd _ o).cast hα.2.symm) (fun o => (Fin.castAdd _ o).cast hβ.2.symm)) ++
    r.map (fun x => (x.mapSlots (2 * · + 1)).mapIndex
      (fun c => (Fin.natAdd _ c).cast hβ.1.symm) (fun c => (Fin.natAdd _ c).cast hα.1.symm)
      (fun o => (Fin.natAdd _ o).cast hα.2.symm) (fun o => (Fin.natAdd _ o).cast hβ.2.symm))

/-- The cell made of one thin strip for each open boundary and one thin annulus for each closed
boundary, joining the boundaries matched by `eC` and `eO`. -/
def relabelling (α β : OpenClosedBoundary L) (eC : Fin α.numClosed ≃ Fin β.numClosed)
    (eO : Fin α.numOpen ≃ Fin β.numOpen) : CellList α β :=
  (List.finRange α.numOpen).flatMap (fun o =>
    [.disc [(2 * (2 * o.val), some (α.tgt o)), (2 * (2 * o.val + 1), some (α.src o))],
      .openOut (eO o) (2 * (2 * o.val + 1)), .openIn o (2 * (2 * o.val))]) ++
  (List.finRange α.numClosed).flatMap (fun c =>
    [.annulus (eC c) [(2 * c.val + 1, none)], .closedIn c (2 * c.val + 1)])

end CellList

open scoped DirectSum

section Chains

variable (K : Type w) [CommRing K] (d : ℤ) {α β γ : OpenClosedBoundary L}

/-- The chain of stable cells of degree `m` that a nodal surface stands for: the one of the same
class modulo `CellRelation`.  It is `0` if the list is no nodal surface or its degree is not `m`. -/
noncomputable def cellClass (m : ℤ) (l : CellList α β) : CellGroup K d α β m :=
  (LinearEquiv.ofBijective (ofStable K d α β m)
    (FurtherTheory.Costello.bijective_ofStable K d α β m)).symm (nodalClass K d m l)

/-- The chains of all degrees between two objects: the graded space underlying Costello's complex
`D^d(α, β)`. -/
abbrev SurfaceChains (α β : OpenClosedBoundary L) : Type (max u w) :=
  ⨁ m : ℤ, CellGroup K d α β m

noncomputable instance : AddCommGroup (SurfaceChains K d α β) :=
  @DirectSum.instAddCommGroup ℤ (fun m => CellGroup K d α β m) fun _ => inferInstance

/-- The chain of a list of items, in the degree of the list; `0` if the list is no surface. -/
noncomputable def chainClass (l : CellList α β) : SurfaceChains K d α β :=
  DirectSum.lof K ℤ (fun m => CellGroup K d α β m) (l.degree d) (cellClass K d (l.degree d) l)

open Classical in
/-- The linear map on chains with the value `f l` at every surface `l` of `G(α, β)`.  It exists if
`f l` changes with the orientation of `l` by its sign; otherwise the map is `0`. -/
noncomputable def extendToChains {M : Type*} [AddCommGroup M] [Module K M] (f : CellList α β → M) :
    SurfaceChains K d α β →ₗ[K] M :=
  if h : ∀ m, reorientations K d α β m ≤
      LinearMap.ker (Finsupp.linearCombination K fun l : SurfaceCell d α β m => f l.1) then
    DirectSum.toModule K ℤ M fun m => (reorientations K d α β m).liftQ _ (h m)
  else 0

namespace CellList

/-- The boundary of a surface in `D^d(α, β)`: the signed sum of its faces of codimension one, where
one disc or annulus degenerates into two components meeting at a new node, possibly one that faces
the marked point of an annulus.

See more: costello-tcft-calabi-yau p.38
See more: costello-tcft-calabi-yau p.39
See more: costello-tcft-calabi-yau p.33
Convention: for surfaces only. Signs, left open by the source: Koszul signs of the slot markers, `det^d` entering through `d`. A marked point in a gap is a node with a one-slot disc there (p.37); in the faces where it moves to a neighbour that disc is absorbed. -/
noncomputable def boundarySum (l : CellList α β) : SurfaceChains K d α β :=
  signedSum K (chainClass K d) (l.boundaryTerms d)

/-- The composite of a surface `l` from `α` to `β` with a surface `r` from `β` to `γ`, as a chain:
the two are glued along every boundary in `β`.

See more: costello-tcft-calabi-yau p.31
See more: costello-tcft-calabi-yau p.34
See more: costello-tcft-calabi-yau p.18
Convention: for surfaces only, where each boundary in β occurs once on both sides. Closed boundaries are glued too, as in M_Λ (p.18): the slots of the annulus go in order to all places on the circle. A slot placed on a disc with at most two makes the cell collapse to a lower dimension, so it counts 0, as for cellular chains: an annulus with n ≥ 2 slots glued to a cap gives 0. Later surface first, as in det Σ₂ ⊗ det Σ₁, with Koszul signs. -/
noncomputable def glueSum (l : CellList α β) (r : CellList β γ) : SurfaceChains K d α γ :=
  signedSum K (chainClass K d) (glueTerms d l r)

end CellList

end Chains

end ChainFactorization
