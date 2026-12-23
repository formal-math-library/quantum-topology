/-
Cellular models of surfaces with open–closed boundary built from discs and annuli.
-/
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.List
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cells of open–closed surfaces made of discs and annuli

A cell of Costello's space `G(α, β)` is the topological type of a nodal surface whose components,
cut apart at the nodes, are discs with marked boundary points and annuli with one closed outgoing
boundary, together with an orientation of the cell and a section of `det^d`.  Its components, its
nodes and its boundaries are the items of a list; the components carry their special points, the
slots, in cyclic order with the branes between them, and every slot has one node or boundary.
The order of the items, the first slot of a disc and the direction of an edge orient the cell and
the line `det^d`; `CellRelation` says how a change of them acts.  An item has a dimension in the
cell and a power of `det`, its degree being the first plus `d` times the second:

* a disc with `n` slots in cyclic order moves in `max (n - 3) 0` dimensions and counts `+1`;
* an annulus with `n` slots, the first one facing the marked point of its closed boundary, moves
  in `n - 1` dimensions and counts `0`;
* an edge, which is a node, and an outgoing open boundary count `-1`;
* an incoming boundary counts `0`.

These are combinatorial types; `BorderedNodalSurface.cellularModel` is the analytic `G(α, β)`, a
set of nodal surfaces with complex structures.

The counts `± 1` are those of the graph cochains `K^V → K^E` computing `H⁰` and `H¹` of the
surface and of the lines of the outgoing open boundaries, so that a cell without stable discs has
degree `d (χ - O₋)`.

Gluing and degenerating surfaces also produces nodal surfaces that are not stable, with discs of
one or two special points at nodes.  `CellRelation` absorbs such a disc, and every nodal surface
stands for a chain of stable cells in this way.

## Main definitions

* `ChainFactorization.CellList.IsNodal`: the nodal surfaces made of discs and annuli.
* `ChainFactorization.CellList.IsSurface`: the stable ones among them, which are the cells of
  `G(α, β)`.
* `ChainFactorization.CellRelation`: the changes of orientation, which are reordering, rotation and
  reversal, and the absorption of small discs at nodes.
* `ChainFactorization.CellGroup`: the cellular chains of `G(α, β)` in one degree.
* `ChainFactorization.NodalGroup`: combinations of nodal surfaces modulo `CellRelation`.
* `ChainFactorization.ofStable`: the chain of stable cells as a combination of nodal surfaces.
-/
universe w u

namespace ChainFactorization

/-- An item of a cell: a disc without marked points, a disc with its slots in cyclic order, an
annulus with the index of its closed outgoing boundary and its slots starting at the marked point,
an edge joining two slots, or a boundary sitting at a slot.  A slot of a word comes with the
brane of the corner that follows it, `none` on a closed incoming boundary.  An annulus is recorded
by the slots on its side away from the closed boundary, counted from the cut at the marked
point.

See more: costello-tcft-calabi-yau p.30
See more: costello-tcft-calabi-yau p.33
Convention: discs, annuli, nodes and marked boundaries are the items; numbers name the special points, each followed by the brane of the next corner (none on a closed incoming circle); an annulus lists the slots of its open side starting from the cut at the marked point. -/
inductive CellItem (L : Type u) (W CI OI OO : Type) : Type u
  | freeDisc (l : L)
  | disc (w : List (ℕ × Option L))
  | annulus (c : W) (w : List (ℕ × Option L))
  | edge (a b : ℕ)
  | closedIn (c : CI) (a : ℕ)
  | openIn (o : OI) (a : ℕ)
  | openOut (o : OO) (a : ℕ)

namespace CellItem

variable {L : Type u} {W CI OI OO : Type}

/-- The dimension of the space of positions of the slots on a component, modulo automorphisms:
`n - 3` for a disc with `n ≥ 3` slots, `0` for a smaller disc, `n - 1` for an annulus, whose
first slot is fixed at the marked point of the closed boundary. -/
def cellDim : CellItem L W CI OI OO → ℤ
  | disc w => (w.length - 3 : ℕ)
  | annulus _ w => (w.length : ℤ) - 1
  | freeDisc _ | edge _ _ | closedIn _ _ | openIn _ _ | openOut _ _ => 0

/-- The count of an item in `det (H⁰ ⊕ K^{O₋}) ⊗ (det H¹)⁻¹`, read on graph cochains: a disc is a
vertex, a node an edge, and an outgoing open boundary lowers the degree by one. -/
def detCount : CellItem L W CI OI OO → ℤ
  | freeDisc _ | disc _ => 1
  | edge _ _ | openOut _ _ => -1
  | annulus _ _ | closedIn _ _ | openIn _ _ => 0

/-- The degree of an item with coefficients in `det^d`. -/
def degree (d : ℤ) (x : CellItem L W CI OI OO) : ℤ := x.cellDim + d * x.detCount

/-- The sign with which moving the first slot of a disc to the end changes its orientation:
`(-1)^(n-1)` on `n ≥ 3` slots, the sign of the cyclic permutation, and `1` on a smaller disc,
which does not move. -/
def rotationSign (w : List (ℕ × Option L)) : ℤ :=
  (((w.length - 3 : ℕ) : ℤ).negOnePow : ℤ)

/-- The slots of a disc or annulus with the branes that follow them. -/
def word : CellItem L W CI OI OO → List (ℕ × Option L)
  | disc w | annulus _ w => w
  | freeDisc _ | edge _ _ | closedIn _ _ | openIn _ _ | openOut _ _ => []

/-- The slots at which an edge or a boundary sits. -/
def ends : CellItem L W CI OI OO → List ℕ
  | edge a b => [a, b]
  | closedIn _ a | openIn _ a | openOut _ a => [a]
  | freeDisc _ | disc _ | annulus _ _ => []

/-- The exchange of the two ends of an edge. -/
def flip : CellItem L W CI OI OO → Equiv.Perm ℕ
  | edge a b => Equiv.swap a b
  | freeDisc _ | disc _ | annulus _ _ | closedIn _ _ | openIn _ _ | openOut _ _ => 1

/-- The index of an annulus. -/
def annulusIndex : CellItem L W CI OI OO → Option W
  | annulus c _ => some c
  | freeDisc _ | disc _ | edge _ _ | closedIn _ _ | openIn _ _ | openOut _ _ => none

/-- The index and slot of an incoming closed boundary. -/
def closedInIndex : CellItem L W CI OI OO → Option (CI × ℕ)
  | closedIn c a => some (c, a)
  | freeDisc _ | disc _ | annulus _ _ | edge _ _ | openIn _ _ | openOut _ _ => none

/-- The index and slot of an incoming open boundary. -/
def openInIndex : CellItem L W CI OI OO → Option (OI × ℕ)
  | openIn o a => some (o, a)
  | freeDisc _ | disc _ | annulus _ _ | edge _ _ | closedIn _ _ | openOut _ _ => none

/-- The index and slot of an outgoing open boundary. -/
def openOutIndex : CellItem L W CI OI OO → Option (OO × ℕ)
  | openOut o a => some (o, a)
  | freeDisc _ | disc _ | annulus _ _ | edge _ _ | closedIn _ _ | openIn _ _ => none

/-- Rename every slot by `f`. -/
def mapSlots (f : ℕ → ℕ) : CellItem L W CI OI OO → CellItem L W CI OI OO
  | freeDisc l => freeDisc l
  | disc w => disc (w.map (Prod.map f id))
  | annulus c w => annulus c (w.map (Prod.map f id))
  | edge a b => edge (f a) (f b)
  | closedIn c a => closedIn c (f a)
  | openIn o a => openIn o (f a)
  | openOut o a => openOut o (f a)

/-- Move the edges and boundaries along `f`, keeping the words. -/
def mapEnds (f : ℕ → ℕ) : CellItem L W CI OI OO → CellItem L W CI OI OO
  | edge a b => edge (f a) (f b)
  | closedIn c a => closedIn c (f a)
  | openIn o a => openIn o (f a)
  | openOut o a => openOut o (f a)
  | freeDisc l => freeDisc l
  | disc w => disc w
  | annulus c w => annulus c w

/-- The next slot in the cyclic order around each component of a list of items. -/
def nextSlot (g : List (CellItem L W CI OI OO)) : Equiv.Perm ℕ :=
  (g.map fun x => (x.word.map Prod.fst).formPerm).prod

/-- The other end of the edge at each slot of a list of items. -/
def oppositeEnd (g : List (CellItem L W CI OI OO)) : Equiv.Perm ℕ := (g.map flip).prod

end CellItem

/-- The items of a cell from `α` to `β`, in an order. -/
abbrev CellList {L : Type u} (α β : OpenClosedBoundary L) : Type u :=
  List (CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen))

namespace CellList

variable {L : Type u} {α β : OpenClosedBoundary L} (l : CellList α β)

/-- The degree of a list of items. -/
def degree (d : ℤ) : ℤ := (l.map (CellItem.degree d)).sum

/-- All slots. -/
def slots : List ℕ := (l.flatMap CellItem.word).map Prod.fst

/-- The next slot in the cyclic order around each disc and annulus. -/
def next : Equiv.Perm ℕ := CellItem.nextSlot l

/-- The other end of the edge at a slot; a slot with a boundary is fixed. -/
def opposite : Equiv.Perm ℕ := CellItem.oppositeEnd l

/-- The step along a boundary circle from one corner to the following one. -/
def faceStep : Equiv.Perm ℕ := l.opposite * l.next

/-- The brane of the corner after a slot. -/
def labelAfter (a : ℕ) : Option L := ((l.flatMap CellItem.word).lookup a).join

/-- The brane of the corner before a slot. -/
def labelBefore (a : ℕ) : Option L := l.labelAfter (l.next.symm a)

/-- The slots of the incoming closed boundaries. -/
def closedInSlots : List ℕ := (l.filterMap CellItem.closedInIndex).map Prod.snd

/-- A disc with fewer than three slots meets an edge only as an exceptional component: the edge
joins the two slots of the disc, which is the annulus without marked points, or the disc has one
slot and the edge leads to the first slot of an annulus, which puts the marked point of the closed
boundary opposite a free boundary. -/
def IsStable : Prop :=
  ∀ w, CellItem.disc w ∈ l → w.length < 3 →
    ∀ a b, CellItem.edge a b ∈ l ∨ CellItem.edge b a ∈ l → b ∈ w.map Prod.fst →
      a ∈ w.map Prod.fst ∨ w.length = 1 ∧ ∃ c q t, CellItem.annulus c (q :: t) ∈ l ∧ q.1 = a

/-- The lists that present a nodal surface built from discs and annuli, with discs of any size at
the nodes, as gluing produces them.  In turn:

* the slots are distinct, and every slot is met by exactly one edge or boundary;
* every outgoing circle belongs to one annulus, and every incoming circle and every interval occurs
  once;
* every disc that is listed with a word and every annulus has a slot;
* the branes agree along the free boundaries that pass a node, and are those of the intervals;
* an incoming circle carries no brane, and the boundary circles without brane are the incoming
  circles, each with a single marked point. -/
def IsNodal : Prop :=
  l.slots.Nodup ∧
  (l.flatMap CellItem.ends).Perm l.slots ∧
  (l.filterMap CellItem.annulusIndex).Perm (List.finRange β.numClosed) ∧
  ((l.filterMap CellItem.closedInIndex).map Prod.fst).Perm (List.finRange α.numClosed) ∧
  ((l.filterMap CellItem.openInIndex).map Prod.fst).Perm (List.finRange α.numOpen) ∧
  ((l.filterMap CellItem.openOutIndex).map Prod.fst).Perm (List.finRange β.numOpen) ∧
  (∀ w, CellItem.disc w ∈ l → w ≠ []) ∧
  (∀ c w, CellItem.annulus c w ∈ l → w ≠ []) ∧
  (∀ a b, CellItem.edge a b ∈ l →
    l.labelAfter a = l.labelBefore b ∧ l.labelAfter b = l.labelBefore a) ∧
  (∀ o a, CellItem.openIn o a ∈ l →
    l.labelBefore a = some (α.src o) ∧ l.labelAfter a = some (α.tgt o)) ∧
  (∀ o a, CellItem.openOut o a ∈ l →
    l.labelBefore a = some (β.tgt o) ∧ l.labelAfter a = some (β.src o)) ∧
  (∀ c a, CellItem.closedIn c a ∈ l → l.labelBefore a = none ∧ l.labelAfter a = none) ∧
  (∀ a ∈ l.slots, l.labelAfter a = none → ∃ b ∈ l.closedInSlots, l.faceStep.SameCycle a b) ∧
  ∀ a ∈ l.closedInSlots, ∀ b ∈ l.closedInSlots, l.faceStep.SameCycle a b → a = b

/-- The lists that present a surface in `G(α, β)`: a stable nodal surface built from discs and
annuli, each outgoing closed boundary being the smooth side of an annulus of its own.  So every
component has a free boundary or an incoming closed one, and a free one if `α` has no circles.
Discs with at most two marked points and the annulus without marked points are allowed as whole
components; the latter is a disc whose two slots a node joins.

The source takes `α` without circles.  Incoming circles are allowed here, and nodes may lie on them:
a surface of positive genus whose only boundary is an incoming circle has no other place for its
nodes.

See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.30
See more: costello-tcft-calabi-yau p.29
Convention: up to topological type; α may have circles too (p.18), each a boundary circle with one marked point, where nodes may lie; the unmarked annulus is a disc with a node joining its two slots; a one-slot disc puts a closed marked point opposite a free boundary; intervals run s to t, outgoing t to s. In full: a surface is given by its topological type. α may have incoming circles too, as in M_Λ (p.18), each a boundary circle with one marked point. An annulus whose marked point lies opposite a free boundary is listed with a disc of one slot there. Along the boundary an incoming interval runs from s to t, an outgoing one from t to s. -/
structure IsSurface : Prop where
  toIsNodal : l.IsNodal
  stable : l.IsStable

end CellList

/-- The relations between oriented cells, `CellRelation d l c l'` standing for `[l] = c [l']`:
slots may be renamed; neighbouring items commute up to the Koszul sign; a disc is cyclically
symmetric up to sign; reversing an edge multiplies by `(-1)^d`; a disc with two slots is absorbed
by an edge that meets it; a disc with one slot, glued to a disc with three, forgets that slot,
glued to one with one slot gives the disc without marked points, and glued to a larger disc or to
an annulus away from the marked point gives `0`.  A disc with one slot has one brane, and can only
be glued where both neighbouring branes are that one; the chains read relations from surfaces
only, whose nodes match the branes on both sides.

See more: costello-tcft-calabi-yau p.36
See more: costello-tcft-calabi-yau p.37
Convention: signs, left open by the source: Koszul for reordering, (-1)^d for reversing a node, cyclic for rotating a disc with ≥3 slots, +1 for absorbing along an edge into that disc; renaming slots, these changes of representative are relations too; unit laws 6.2.2, 6.2.4 at every disc or annulus. -/
inductive CellRelation {L : Type u} (d : ℤ) {α β : OpenClosedBoundary L} :
    CellList α β → ℤ → CellList α β → Prop
  | rename (l : CellList α β) (f : Equiv.Perm ℕ) :
      CellRelation d l 1 (l.map (CellItem.mapSlots f))
  | exchange (pre post : CellList α β) (x y) :
      CellRelation d (pre ++ x :: y :: post) ((x.degree d * y.degree d).negOnePow : ℤ)
        (pre ++ y :: x :: post)
  | rotate (pre post : CellList α β) (h : ℕ × Option L) (t : List (ℕ × Option L)) :
      CellRelation d (pre ++ .disc (h :: t) :: post)
        (CellItem.rotationSign (h :: t)) (pre ++ .disc (t ++ [h]) :: post)
  | reverse (pre post : CellList α β) (a b : ℕ) :
      CellRelation d (pre ++ .edge a b :: post) (d.negOnePow : ℤ) (pre ++ .edge b a :: post)
  | absorbBivalent (pre post : CellList α β) (a b y : ℕ) (la lb : Option L) (h : y ≠ b) :
      CellRelation d (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post) 1
        ((pre ++ post).map (CellItem.mapEnds fun x => if x = b then y else x))
  | absorbUnit (pre post : CellList α β) (a b : ℕ) (la lb : Option L) (q r : ℕ × Option L)
      (ha : la = lb) (hr : r.2 = lb) :
      CellRelation d (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la), q, r] :: post) 1
        (pre ++ .disc [q, r] :: post)
  | absorbUnitPair (pre post : CellList α β) (a b : ℕ) (l : L) (lb : Option L)
      (hb : lb = some l) :
      CellRelation d (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, some l)] :: post) 1
        (pre ++ .freeDisc l :: post)
  | unitAtDisc (pre post : CellList α β) (a b : ℕ) (la lb : Option L)
      (w : List (ℕ × Option L)) (h : 3 ≤ w.length) (ha : la = lb)
      (hw : w.getLast?.map Prod.snd = some lb) :
      CellRelation d (pre ++ .disc [(b, lb)] :: .edge a b :: .disc ((a, la) :: w) :: post) 0
        (pre ++ post)
  | unitAtAnnulus (pre post : CellList α β) (a b : ℕ) (la lb : Option L) (c : Fin β.numClosed)
      (v w : List (ℕ × Option L)) (h : v ≠ []) (ha : la = lb)
      (hv : v.getLast?.map Prod.snd = some lb) :
      CellRelation d
        (pre ++ .disc [(b, lb)] :: .edge a b :: .annulus c (v ++ (a, la) :: w) :: post) 0
        (pre ++ post)

section Chains

variable (K : Type w) [CommRing K] {L : Type u} (d : ℤ) (α β : OpenClosedBoundary L) (m : ℤ)

/-- The cells of degree `m` of the space `G(α, β)` with coefficients in `det^d`, each given by an
oriented representative. -/
abbrev SurfaceCell : Type u :=
  {l : CellList α β // l.IsSurface ∧ l.degree d = m}

/-- The relations between the cells of `G(α, β)`.  A stable surface has no disc to absorb, so they
are changes of orientation, each acting by its sign. -/
noncomputable def reorientations : Submodule K (SurfaceCell d α β m →₀ K) :=
  Submodule.span K {x | ∃ (l l' : SurfaceCell d α β m) (c : ℤ), CellRelation d l.1 c l'.1 ∧
    x = Finsupp.single l 1 - (c : K) • Finsupp.single l' 1}

/-- The cellular chains of degree `m` of `G(α, β)` with coefficients in `det^d`: combinations of
oriented cells, a change of orientation acting by its sign. -/
abbrev CellGroup : Type (max u w) :=
  (SurfaceCell d α β m →₀ K) ⧸ reorientations K d α β m

/-- The nodal surfaces of degree `m`, which need not be stable. -/
abbrev NodalCell : Type u :=
  {l : CellList α β // l.IsNodal ∧ l.degree d = m}

open Classical in
/-- A list as an element of the free module on the nodal surfaces of degree `m`: itself if it is one
of these, and `0` otherwise. -/
noncomputable def freeCell (l : CellList α β) : NodalCell d α β m →₀ K :=
  if h : l.IsNodal ∧ l.degree d = m then Finsupp.single ⟨l, h⟩ 1 else 0

/-- The submodule spanned by the relations between cells, each read from a nodal surface. -/
noncomputable def cellRelations : Submodule K (NodalCell d α β m →₀ K) :=
  Submodule.span K {x | ∃ (l : CellList α β) (c : ℤ) (l' : CellList α β),
    (l.IsNodal ∧ l.degree d = m) ∧ CellRelation d l c l' ∧
      x = freeCell K d α β m l - (c : K) • freeCell K d α β m l'}

/-- Combinations of nodal surfaces of degree `m` modulo the relations between cells, which absorb
the small discs at nodes. -/
abbrev NodalGroup : Type (max u w) :=
  (NodalCell d α β m →₀ K) ⧸ cellRelations K d α β m

variable {α β}

/-- The class of a nodal surface; `0` for a list that is none or whose degree is not `m`. -/
noncomputable def nodalClass (l : CellList α β) : NodalGroup K d α β m :=
  Submodule.Quotient.mk (freeCell K d α β m l)

variable {K d m} in
/-- A relation read from a nodal surface is an equation between classes. -/
theorem nodalClass_eq_of_relation {l l' : CellList α β} {c : ℤ}
    (hl : l.IsNodal ∧ l.degree d = m) (h : CellRelation d l c l') :
    nodalClass K d m l = (c : K) • nodalClass K d m l' := by
  rw [nodalClass, nodalClass, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨l, c, l', hl, h, rfl⟩

variable (α β) in
/-- The class of a combination of cells of `G(α, β)` among the nodal surfaces. -/
noncomputable def ofStable : CellGroup K d α β m →ₗ[K] NodalGroup K d α β m :=
  (reorientations K d α β m).liftQ
    (Finsupp.linearCombination K fun l : SurfaceCell d α β m => nodalClass K d m l.1) (by
    rw [reorientations, Submodule.span_le]
    rintro _ ⟨l, l', c, h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul,
      nodalClass_eq_of_relation ⟨l.2.1.toIsNodal, l.2.2⟩ h, sub_self])

end Chains

end ChainFactorization
