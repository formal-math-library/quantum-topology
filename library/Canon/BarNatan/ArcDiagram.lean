/-
Wiring diagrams: pairings of marked points with a number of closed circles, and their planarity.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.BarNatan.Through
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin

/-!
# Wiring diagrams

A wiring diagram is a compact `1`-manifold with numbered boundary points, up to homeomorphism: a
pairing of its boundary points together with the number of its closed circles.  A picture of
arcs in a disk with holes, with marked points on the outer circle and on the boundaries of the
holes, and with disjoint arcs in the complement of the holes which are closed or join two marked
points, has a wiring diagram: the pairing of the marked points that its arcs induce, and the
number of its closed arcs.

## Main definitions

* `BarNatan.ArcDiagram`: wiring diagrams.
* `BarNatan.ArcDiagram.IsDrawable`: the planarity of a wiring diagram, which holds when it can be
  drawn in the disk.
* `BarNatan.ArcDiagram.radial`: the diagram with one hole and radial arcs.
* `BarNatan.ArcDiagram.subst`: the composition of wiring diagrams, which places diagrams into the
  holes of a diagram; `BarNatan.ArcDiagram.SubstLoop` is the set of closed curves that this
  creates, and `BarNatan.ArcDiagram.reindex` renames the holes.
* `BarNatan.ArcDiagram.IsOrientedBy`: the arcs can be directed as prescribed by strings of
  in and out symbols on the circles.
-/

namespace BarNatan

/-- The marked points of an arc diagram with holes labelled by `ι`: the `k` points of the outer
circle, and the `ks i` points on the boundary of each hole `i`. -/
abbrev ArcEnd (ι : Type*) (ks : ι → ℕ) (k : ℕ) : Type _ := Fin k ⊕ (Σ i, Fin (ks i))

/-- A wiring diagram, in its combinatorial form.  A wiring diagram with inputs labelled by `ι` is
a compact `1`-manifold without orientation, taken up to homeomorphism, whose boundary points are
the `k` points of the output and the `ks i` points of each input `i`.  Its arcs pair the boundary
points, and `pair` exchanges the two ends of each arc; `loops` is the number of its closed
circles.

The arcs of a picture in a disk with holes form a wiring diagram.  Such a picture is drawn in an
output disk from which input disks, the holes, have been removed; the holes are labelled by `ι`,
the outer circle carries `k` marked points and the boundary of the hole `i` carries `ks i` marked
points.  Each circle has a base point, and its marked points are numbered counterclockwise
starting there.  The arcs are disjoint, avoid the holes, and each of them either is closed or
joins two marked points, so that every marked point is an end of exactly one arc.  The wiring
diagram of the picture pairs the two ends of each arc and counts the closed arcs; it does not
tell where in the picture a closed arc lies.

Planarity is not part of a wiring diagram: the wiring diagrams of such pictures are those
satisfying `BarNatan.ArcDiagram.IsDrawable`.

See more: bar-natan-dancso-w-knotted-ii p.12
Convention: the definition's combinatorial form, inputs labelled by any type; when it is formed by the arcs of a picture in a disk with holes, the marked points of each circle are numbered counterclockwise from its base point. -/
structure ArcDiagram (ι : Type*) (ks : ι → ℕ) (k : ℕ) where
  /-- The arc starting at the marked point `x` ends at the marked point `pair x`. -/
  pair : ArcEnd ι ks k → ArcEnd ι ks k
  /-- Following an arc from its second end returns to its first end. -/
  pair_pair : ∀ x, pair (pair x) = x := by decide
  /-- The two ends of an arc are different marked points. -/
  pair_ne : ∀ x, pair x ≠ x := by decide
  /-- The number of closed arcs. -/
  loops : ℕ

namespace ArcDiagram

variable {ι : Type*} {ks : ι → ℕ} {k : ℕ}

/-- The arcs of a diagram, as a permutation of the marked points. -/
def pairPerm (D : ArcDiagram ι ks k) : Equiv.Perm (ArcEnd ι ks k) :=
  Function.Involutive.toPerm D.pair D.pair_pair

/-- The passage from each marked point to the next one on the same circle, as a permutation of the
marked points: counterclockwise around each hole and clockwise along the outer circle, which is
counterclockwise as seen from outside the output disk. -/
def rotPerm (ι : Type*) (ks : ι → ℕ) (k : ℕ) : Equiv.Perm (ArcEnd ι ks k) :=
  Equiv.sumCongr (finRotate k).symm (Equiv.sigmaCongrRight fun i => finRotate (ks i))

/-- The diagram with a single hole and `k` radial arcs: the arc from the `q`-th marked point of
the outer circle ends at the `q`-th marked point of the hole.

See more: bar-natan-tangles-cobordisms p.23 -/
def radial (k : ℕ) : ArcDiagram (Fin 1) (fun _ => k) k where
  pair x := Sum.elim (fun q => Sum.inr ⟨0, q⟩) (fun y => Sum.inl y.2) x
  pair_pair := by
    rintro (q | ⟨i, p⟩)
    · rfl
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
  pair_ne := by
    rintro (q | ⟨i, p⟩) h
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr h
  loops := 0
section Planar

variable [Fintype ι] [DecidableEq ι]

/-- The number of regions into which the arcs between marked points cut the surface on which the
diagram is drawn, each followed along its boundary. -/
def numFaces (D : ArcDiagram ι ks k) : ℕ := Diagram.numCycles (rotPerm ι ks k * D.pairPerm)

/-- The circle on which a marked point lies: `none` stands for the outer circle and `some i` for
the boundary of the hole `i`. -/
def circle (x : ArcEnd ι ks k) : Option ι := Sum.elim (fun _ => none) (fun y => some y.1) x

/-- The circles that can be reached from the circle `c` along at most `n` arcs. -/
def ball (D : ArcDiagram ι ks k) (c : Option ι) : ℕ → Finset (Option ι)
  | 0 => {c}
  | n + 1 => D.ball c n ∪
      (Finset.univ.filter fun x : ArcEnd ι ks k => circle x ∈ D.ball c n).image
        fun x => circle (D.pair x)

/-- The number of connected pieces of the union of the arcs and the circles that carry a marked
point. -/
def numPieces (D : ArcDiagram ι ks k) : ℕ :=
  (Finset.univ.image fun x : ArcEnd ι ks k => D.ball (circle x) (Fintype.card ι)).card

/-- A wiring diagram is planar, that is, it meets the planarity requirement on connection
diagrams, when it can be drawn in a disk with holes: the marked points being placed on the outer
circle and on the boundaries of the holes in their order, counterclockwise from the base points,
its arcs between marked points can be drawn disjointly in the output disk with the holes removed.
Closing every circle by a disk turns such a drawing into a graph on the sphere whose vertices are
the circles and whose edges are the arcs, and the wiring diagram is planar when every connected
piece of this graph satisfies Euler's formula for the sphere: circles with a marked point, minus
arcs between marked points, plus regions, is twice the number of pieces.  The closed circles play
no part, since they fit into every drawing. -/
def IsDrawable (D : ArcDiagram ι ks k) : Prop :=
  Diagram.numCycles (rotPerm ι ks k) + D.numFaces = Diagram.numCycles D.pairPerm + 2 * D.numPieces

instance (D : ArcDiagram ι ks k) : Decidable D.IsDrawable := inferInstanceAs (Decidable (_ = _))

end Planar

section Oriented

/-- Whether the arc at a marked point starts there, when the circles carry strings of in and out
symbols, `true` standing for in: an arc starts at the marked points of the outer circle labelled
in and at the marked points of the holes labelled out. -/
def isStart (ss : ι → List Bool) (s : List Bool) :
    ArcEnd ι (fun i => (ss i).length) s.length → Bool :=
  Sum.elim (fun q => s.get q) (fun y => !(ss y.1).get y.2)

/-- A wiring diagram is oriented by strings of in and out symbols, `s` for its output and `ss i`
for its input `i`, when it is an oriented wiring diagram whose wires come in and go out as the
strings say: its wires are directed, and every connection respects the directions.  The marked
points of the input `i` are labelled in the opposite way to those of the output, so that the
labels of what is placed there match: a wire starts at a point of the output labelled in or at a
point of an input labelled out, and it stops at a point of the output labelled out or at a point
of an input labelled in.  Every arc between marked points has one end where it starts and one
end where it stops, which directs it.  An oriented wiring diagram is an oriented compact
`1`-manifold up to homeomorphism, and there an oriented closed circle has no datum of its own,
so the closed circles remain a number.

For the code of a planar arc diagram the strings are read along the outer circle and along the
boundaries of the holes, counterclockwise from the base points: strands enter the output disk at
the points of `s` labelled in, and enter the hole `i` at the points of `ss i` labelled in.

See more: bar-natan-dancso-w-knotted-ii p.13
Convention: `true` stands for the symbol in, which may stand at any places of a string; the points of an input are labelled in the opposite way to those of the output; closed circles stay a number, an oriented closed circle up to homeomorphism having no datum of its own. -/
def IsOrientedBy (ss : ι → List Bool) (s : List Bool)
    (D : ArcDiagram ι (fun i => (ss i).length) s.length) : Prop :=
  ∀ x, isStart ss s (D.pair x) = !isStart ss s x

instance [Fintype ι] [DecidableEq ι] (ss : ι → List Bool) (s : List Bool)
    (D : ArcDiagram ι (fun i => (ss i).length) s.length) : Decidable (D.IsOrientedBy ss s) :=
  inferInstanceAs (Decidable (∀ _, _))

end Oriented

/-- The marked points of a diagram after its holes have been renamed along a bijection. -/
def reindexEnd {ι' : Type*} (e : ι ≃ ι') (x : ArcEnd ι ks k) :
    ArcEnd ι' (fun j => ks (e.symm j)) k :=
  Sum.map id (fun y => ⟨e y.1, Fin.cast (congrArg ks (e.symm_apply_apply y.1).symm) y.2⟩) x

/-- The marked points of a diagram before its holes have been renamed along a bijection. -/
def reindexEndSymm {ι' : Type*} (e : ι ≃ ι') (x : ArcEnd ι' (fun j => ks (e.symm j)) k) :
    ArcEnd ι ks k :=
  Sum.map id (fun y => ⟨e.symm y.1, y.2⟩) x

theorem reindexEndSymm_reindexEnd {ι' : Type*} (e : ι ≃ ι') (x : ArcEnd ι ks k) :
    reindexEndSymm e (reindexEnd e x) = x := by
  rcases x with q | ⟨i, p⟩
  · rfl
  · refine congrArg Sum.inr (Sigma.ext (e.symm_apply_apply i) ?_)
    exact (Fin.heq_ext_iff (congrArg ks (e.symm_apply_apply i))).2 rfl

theorem reindexEnd_reindexEndSymm {ι' : Type*} (e : ι ≃ ι')
    (x : ArcEnd ι' (fun j => ks (e.symm j)) k) : reindexEnd e (reindexEndSymm e x) = x := by
  rcases x with q | ⟨j, p⟩
  · rfl
  · refine congrArg Sum.inr (Sigma.ext (e.apply_symm_apply j) ?_)
    exact (Fin.heq_ext_iff (congrArg (fun j => ks (e.symm j)) (e.apply_symm_apply j))).2 rfl

/-- The same diagram with its holes renamed along a bijection. -/
def reindex {ι' : Type*} (e : ι ≃ ι') (D : ArcDiagram ι ks k) :
    ArcDiagram ι' (fun j => ks (e.symm j)) k where
  pair x := reindexEnd e (D.pair (reindexEndSymm e x))
  pair_pair x := by rw [reindexEndSymm_reindexEnd, D.pair_pair, reindexEnd_reindexEndSymm]
  pair_ne x h := D.pair_ne (reindexEndSymm e x) (by
    have h2 := congrArg (reindexEndSymm e) h
    rwa [reindexEndSymm_reindexEnd] at h2)
  loops := D.loops

section Subst

variable {κ : ι → Type*} {ls : ∀ i, κ i → ℕ}

/-- The marked points of a diagram together with the marked points of the diagrams placed into
its holes. -/
abbrev SubstEnd (ι : Type*) (ks : ι → ℕ) (k : ℕ) (κ : ι → Type*) (ls : ∀ i, κ i → ℕ) : Type _ :=
  ArcEnd ι ks k ⊕ Σ i, ArcEnd (κ i) (ls i) (ks i)

/-- The arcs of a diagram and of the diagrams placed into its holes. -/
def substArc (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) :
    SubstEnd ι ks k κ ls → SubstEnd ι ks k κ ls :=
  Sum.map D.pair (Sigma.map id fun i => (E i).pair)

theorem substArc_involutive (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) :
    Function.Involutive (substArc D E) := by
  rintro (x | ⟨i, x⟩)
  · exact congrArg Sum.inl (D.pair_pair x)
  · exact congrArg (fun y => (Sum.inr ⟨i, y⟩ : SubstEnd ι ks k κ ls)) ((E i).pair_pair x)

theorem substArc_ne (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (z : SubstEnd ι ks k κ ls) : substArc D E z ≠ z := by
  rcases z with x | ⟨i, x⟩
  · exact fun h => D.pair_ne x (Sum.inl_injective h)
  · intro h
    have h' : (⟨i, (E i).pair x⟩ : Σ i, ArcEnd (κ i) (ls i) (ks i)) = ⟨i, x⟩ := Sum.inr_injective h
    exact (E i).pair_ne x (eq_of_heq (Sigma.mk.inj h').2)

/-- The seam along which diagrams are placed into the holes of a diagram: the `p`-th marked point
of the hole `i` is identified with the `p`-th marked point of the outer circle of the diagram
placed there.  The other marked points are not moved. -/
def substSeam : SubstEnd ι ks k κ ls → SubstEnd ι ks k κ ls
  | Sum.inl (Sum.inl q) => Sum.inl (Sum.inl q)
  | Sum.inl (Sum.inr ⟨i, p⟩) => Sum.inr ⟨i, Sum.inl p⟩
  | Sum.inr ⟨i, Sum.inl p⟩ => Sum.inl (Sum.inr ⟨i, p⟩)
  | Sum.inr ⟨i, Sum.inr y⟩ => Sum.inr ⟨i, Sum.inr y⟩

theorem substSeam_involutive : Function.Involutive (substSeam (ι := ι) (ks := ks) (k := k)
    (κ := κ) (ls := ls)) := by
  rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩) <;> rfl

/-- The marked points that remain after placing diagrams into the holes of a diagram, among all
marked points. -/
def substIncl : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k → SubstEnd ι ks k κ ls
  | Sum.inl q => Sum.inl (Sum.inl q)
  | Sum.inr ⟨⟨i, j⟩, p⟩ => Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩

/-- A marked point that is not on the seam, as a marked point of the diagram obtained by placing
diagrams into holes; the points of the seam are sent to `x₀`. -/
def substProj (x₀ : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    SubstEnd ι ks k κ ls → ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k
  | Sum.inl (Sum.inl q) => Sum.inl q
  | Sum.inl (Sum.inr _) => x₀
  | Sum.inr ⟨_, Sum.inl _⟩ => x₀
  | Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩ => Sum.inr ⟨⟨i, j⟩, p⟩

theorem substSeam_substIncl (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    substSeam (substIncl (ks := ks) x) = substIncl x := by
  rcases x with q | ⟨⟨i, j⟩, p⟩ <;> rfl

theorem substProj_substIncl (x₀ x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    substProj x₀ (substIncl (ks := ks) x) = x := by
  rcases x with q | ⟨⟨i, j⟩, p⟩ <;> rfl

theorem substIncl_substProj (x₀ : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k)
    {z : SubstEnd ι ks k κ ls} (hz : substSeam z = z) : substIncl (substProj x₀ z) = z := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩
  · rfl
  · exact absurd hz Sum.inr_ne_inl
  · exact absurd hz Sum.inl_ne_inr
  · rfl

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- The closed curves that appear when the diagrams `E i` are placed into the holes of `D`: the
curves made of arcs of `D` and of the `E i`, joined along the seams, that have no end. -/
def SubstLoop (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) : Type _ :=
  ClosedCurve (substArc_involutive D E)
    (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls))

instance (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) :
    Fintype (SubstLoop D E) :=
  inferInstanceAs (Fintype (ClosedCurve (substArc_involutive D E)
    (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls))))

set_option synthInstance.maxSize 1024 in
instance (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) :
    DecidableEq (SubstLoop D E) :=
  inferInstanceAs (DecidableEq (ClosedCurve (substArc_involutive D E)
    (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls))))

/-- The composition of wiring diagrams: the diagram obtained by placing the diagram `E i` into the
hole `i` of `D`, for every `i`, base point on base point.  Its holes are the holes of all the
`E i`.  Its arcs are the curves made of arcs of `D` and of the `E i` joined along the seams: the
curves with two ends give the arcs between marked points, and the closed curves are added to the
closed arcs of `D` and of the `E i`.

See more: bar-natan-dancso-w-knotted-ii p.12
See more: bar-natan-tangles-cobordisms p.23 -/
def subst (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) :
    ArcDiagram (Σ i, κ i) (fun x => ls x.1 x.2) k where
  pair x := substProj x (through (substArc D E) substSeam (substIncl x))
  pair_pair x := by
    have h1 := b_through (substArc_involutive D E) substSeam_involutive (substSeam_substIncl x)
    rw [substIncl_substProj _ h1,
      through_through (substArc_involutive D E) substSeam_involutive (substSeam_substIncl x),
      substProj_substIncl]
  pair_ne x h := by
    have h1 := b_through (substArc_involutive D E) substSeam_involutive (substSeam_substIncl x)
    have h2 := substIncl_substProj x h1
    rw [h] at h2
    exact through_ne (substArc_involutive D E) substSeam_involutive (substArc_ne D E)
      (substSeam_substIncl x) h2.symm
  loops := D.loops + ∑ i, (E i).loops + Fintype.card (SubstLoop D E)

/-- The arc of a substituted diagram at a marked point is the curve through the seams that starts
there. -/
theorem substIncl_subst_pair (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    substIncl ((D.subst E).pair x) = through (substArc D E) substSeam (substIncl x) :=
  substIncl_substProj x
    (b_through (substArc_involutive D E) substSeam_involutive (substSeam_substIncl x))

end Subst

section Closed

variable [IsEmpty ι]

/-- The arcs of a diagram without holes, as a pairing of the marked points of the outer circle. -/
def outerPair (D : ArcDiagram ι ks k) (q : Fin k) : Fin k :=
  Sum.elim id (fun y => isEmptyElim y.1) (D.pair (Sum.inl q))

theorem inl_outerPair (D : ArcDiagram ι ks k) (q : Fin k) :
    Sum.inl (D.outerPair q) = D.pair (Sum.inl q) := by
  unfold outerPair
  rcases D.pair (Sum.inl q) with q' | y
  · rfl
  · exact isEmptyElim y.1

theorem outerPair_outerPair (D : ArcDiagram ι ks k) (q : Fin k) :
    D.outerPair (D.outerPair q) = q := by
  apply Sum.inl_injective (β := Σ i, Fin (ks i))
  rw [inl_outerPair, inl_outerPair, D.pair_pair]

theorem outerPair_ne (D : ArcDiagram ι ks k) (q : Fin k) : D.outerPair q ≠ q := by
  intro h
  apply D.pair_ne (Sum.inl q)
  rw [← inl_outerPair, h]

end Closed

end ArcDiagram

end BarNatan
