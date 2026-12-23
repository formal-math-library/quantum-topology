import Canon.KhovanovRozansky.Resolution
import Canon.MatrixFactorization.Tensor
import Canon.MatrixFactorization.Restrict
import Canon.MatrixFactorization.Cohomology

/-!
# Closed marked graphs and their cohomology

Khovanov and Rozansky attach a graded factorization `C(Γ)` to a planar graph `Γ` with wide edges,
oriented thin edges and marks.  When the graph is closed, that is, has no boundary points, the
factorization is a 2-periodic complex of graded rational vector spaces, and its cohomology in the
parity `p(Γ)` is the graded vector space `H(Γ)`.

A closed graph is recorded here by its pieces between marks.  That the pieces fit together to a
graph drawn in the plane is Euler's formula: the faces along which the sides of the thin edges
lie are counted against the wide edges and the connected pieces
(`KhovanovRozansky.IsPlanar`).

## Main definitions

* `KhovanovRozansky.IsPlanar`: the wide edges and arcs are those of a planar graph.
* `KhovanovRozansky.ClosedGraph`: a closed marked graph: its wide edges, its arcs between
  consecutive marks and the number of its loops without marks.
* `KhovanovRozansky.ClosedGraph.factorization`: the factorization `C(Γ)`, over `ℚ`.
* `KhovanovRozansky.ClosedGraph.parity`: the parity `p(Γ)`.
* `KhovanovRozansky.ClosedGraph.cohomology`: the cohomology `Hʲ(Γ)`.
* `KhovanovRozansky.ClosedGraph.numCirclesDeletingWideEdges`: the number of circles left when
  the wide edges are deleted.

The resolutions of an oriented link diagram are closed graphs
(`KhovanovRozansky.resolution`, in `Canon.KhovanovRozansky.LinkResolution`).
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {M : Type}

/-- The marks at which the pieces of a marked graph end: the marks `x₁`, `x₂` on the two edges
leaving each wide edge, and the end of each arc. -/
def headMarks (wide : List (Fin 4 → M)) (arcs : List (M × M)) : List M :=
  wide.flatMap (fun t => [t 0, t 1]) ++ arcs.map Prod.fst

/-- The marks at which the pieces of a marked graph start: the marks `x₄`, `x₃` on the two edges
entering each wide edge, and the start of each arc. -/
def tailMarks (wide : List (Fin 4 → M)) (arcs : List (M × M)) : List M :=
  wide.flatMap (fun t => [t 3, t 2]) ++ arcs.map Prod.snd

/-- The sides of the thin edges at two marks lie along one face of a marked graph, next to each
other.  The side `(m, true)` is the left side of the thin edge at the mark `m`, for an observer
who looks along the edge, and `(m, false)` is its right side.  Along an arc the left side at its
start is followed by the left side at its end, and the right side by the right side.  At a wide
edge bounded by the marks `x₁`, `x₂`, `x₃`, `x₄` four faces meet: the face on the left of the
wide edge, with the left sides at `x₄` and at `x₁`; the face on its right, with the right sides
at `x₃` and at `x₂`; the face between the two thin edges that leave it, with the right side at
`x₁` and the left side at `x₂`; and the face between the two thin edges that enter it, with the
right side at `x₄` and the left side at `x₃`. -/
def AlongFace (wide : List (Fin 4 → M)) (arcs : List (M × M)) (a b : M × Bool) : Prop :=
  (a.2 = b.2 ∧ (b.1, a.1) ∈ arcs) ∨
    ∃ t ∈ wide, (a = (t 3, true) ∧ b = (t 0, true)) ∨ (a = (t 2, false) ∧ b = (t 1, false)) ∨
      (a = (t 0, false) ∧ b = (t 1, true)) ∨ (a = (t 3, false) ∧ b = (t 2, true))

instance [DecidableEq M] (wide : List (Fin 4 → M)) (arcs : List (M × M)) :
    DecidableRel (AlongFace wide arcs) := fun a b => by
  unfold AlongFace
  infer_instance

/-- Two marks lie on one connected piece of a marked graph, next to each other: they are the two
ends of an arc, or two of the four marks that bound a wide edge. -/
def OnPiece (wide : List (Fin 4 → M)) (arcs : List (M × M)) (m m' : M) : Prop :=
  (m', m) ∈ arcs ∨ ∃ t ∈ wide, ∃ i j, t i = m ∧ t j = m'

instance [DecidableEq M] (wide : List (Fin 4 → M)) (arcs : List (M × M)) :
    DecidableRel (OnPiece wide arcs) := fun m m' => by
  unfold OnPiece
  infer_instance

/-- The wide edges and arcs are those of a graph drawn in the plane, or on the sphere, with the
sides left and right at the wide edges as listed.  The faces that the marks see are the classes
of sides of thin edges that lie along one face, and the connected pieces that carry marks are the
classes of marks joined by arcs and wide edges.  When every wide edge is shrunk to a point, a
connected piece with `w` wide edges is a graph with `w` vertices of degree four and `2 w` edges,
or a circle, drawn with these sides on a closed oriented surface; by Euler's formula it has
`w + 2` faces exactly when this surface is the sphere.  So the graph is planar when its faces
number the wide edges plus twice the connected pieces. -/
def IsPlanar (wide : List (Fin 4 → M)) (arcs : List (M × M)) : Prop :=
  Nat.card (Quot (AlongFace wide arcs)) = wide.length + 2 * Nat.card (Quot (OnPiece wide arcs))

/-- A closed marked graph with set of marks `M`: a graph drawn in a disc, with wide edges,
oriented thin edges and oriented loops, with marks on the thin edges and possibly on the loops,
and without boundary points.  The marks cut the thin edges and the marked loops into pieces, and
the graph is given by these pieces:

* for every wide edge the marks `x₁`, `x₂`, `x₃`, `x₄` that bound it, that is, the first marks
  `x₁`, `x₂` on the two thin edges that leave it, `x₁` on the left, and the last marks `x₃`, `x₄`
  on the two thin edges that enter it, `x₄` on the left;
* for every arc between two consecutive marks of a thin edge or of a loop the pair `(i, j)`,
  the arc being oriented from the mark `j` to the mark `i`;
* the number of loops without marks.

That the graph is closed means that at every mark exactly one piece ends and exactly one piece
starts.  That the pieces, with the sides left and right at the wide edges, are those of a graph
in the disc is Euler's formula for its faces, wide edges and connected pieces
(`KhovanovRozansky.IsPlanar`).  The graph may be empty.

Convention: the planar graph is given by its pieces between marks, up to isotopy of the sphere and the places of its connected pieces: four marks around each wide edge with its left and right sides, arcs between marks, the number of unmarked loops, Euler's formula V - E + F = 2 for each connected piece.
-/
def ClosedGraph (M : Type) : Type :=
  {Γ : List (Fin 4 → M) × List (M × M) × ℕ //
    (headMarks Γ.1 Γ.2.1).Nodup ∧ (∀ m, m ∈ headMarks Γ.1 Γ.2.1) ∧
      (tailMarks Γ.1 Γ.2.1).Nodup ∧ (∀ m, m ∈ tailMarks Γ.1 Γ.2.1) ∧ IsPlanar Γ.1 Γ.2.1}

namespace ClosedGraph

/-- The closed graph with the given wide edges, arcs and number of loops without marks, when at
every mark exactly one piece ends and exactly one piece starts, and the wide edges and arcs are
those of a planar graph. -/
def mk (wide : List (Fin 4 → M)) (arcs : List (M × M)) (loops : ℕ)
    (nodup_headMarks : (headMarks wide arcs).Nodup) (mem_headMarks : ∀ m, m ∈ headMarks wide arcs)
    (nodup_tailMarks : (tailMarks wide arcs).Nodup)
    (mem_tailMarks : ∀ m, m ∈ tailMarks wide arcs) (isPlanar : IsPlanar wide arcs) :
    ClosedGraph M :=
  ⟨(wide, arcs, loops), nodup_headMarks, mem_headMarks, nodup_tailMarks, mem_tailMarks,
    isPlanar⟩

/-- The wide edges, each given by the four marks `x₁`, `x₂`, `x₃`, `x₄` that bound it. -/
def wide (Γ : ClosedGraph M) : List (Fin 4 → M) :=
  Γ.1.1

/-- The arcs between consecutive marks: the pair `(i, j)` is an arc from `j` to `i`. -/
def arcs (Γ : ClosedGraph M) : List (M × M) :=
  Γ.1.2.1

/-- The number of oriented loops without marks. -/
def loops (Γ : ClosedGraph M) : ℕ :=
  Γ.1.2.2

@[simp]
theorem wide_mk (wide : List (Fin 4 → M)) (arcs : List (M × M)) (loops : ℕ)
    (h₁ : (headMarks wide arcs).Nodup) (h₂ : ∀ m, m ∈ headMarks wide arcs)
    (h₃ : (tailMarks wide arcs).Nodup) (h₄ : ∀ m, m ∈ tailMarks wide arcs)
    (h₅ : IsPlanar wide arcs) : (mk wide arcs loops h₁ h₂ h₃ h₄ h₅).wide = wide :=
  rfl

@[simp]
theorem arcs_mk (wide : List (Fin 4 → M)) (arcs : List (M × M)) (loops : ℕ)
    (h₁ : (headMarks wide arcs).Nodup) (h₂ : ∀ m, m ∈ headMarks wide arcs)
    (h₃ : (tailMarks wide arcs).Nodup) (h₄ : ∀ m, m ∈ tailMarks wide arcs)
    (h₅ : IsPlanar wide arcs) : (mk wide arcs loops h₁ h₂ h₃ h₄ h₅).arcs = arcs :=
  rfl

@[simp]
theorem loops_mk (wide : List (Fin 4 → M)) (arcs : List (M × M)) (loops : ℕ)
    (h₁ : (headMarks wide arcs).Nodup) (h₂ : ∀ m, m ∈ headMarks wide arcs)
    (h₃ : (tailMarks wide arcs).Nodup) (h₄ : ∀ m, m ∈ tailMarks wide arcs)
    (h₅ : IsPlanar wide arcs) : (mk wide arcs loops h₁ h₂ h₃ h₄ h₅).loops = loops :=
  rfl

/-- No two pieces end at the same mark. -/
theorem nodup_headMarks (Γ : ClosedGraph M) : (headMarks Γ.wide Γ.arcs).Nodup :=
  Γ.2.1

/-- At every mark a piece ends. -/
theorem mem_headMarks (Γ : ClosedGraph M) (m : M) : m ∈ headMarks Γ.wide Γ.arcs :=
  Γ.2.2.1 m

/-- No two pieces start at the same mark. -/
theorem nodup_tailMarks (Γ : ClosedGraph M) : (tailMarks Γ.wide Γ.arcs).Nodup :=
  Γ.2.2.2.1

/-- At every mark a piece starts. -/
theorem mem_tailMarks (Γ : ClosedGraph M) (m : M) : m ∈ tailMarks Γ.wide Γ.arcs :=
  Γ.2.2.2.2.1 m

/-- The wide edges and arcs of a closed graph are those of a planar graph. -/
theorem isPlanar (Γ : ClosedGraph M) : IsPlanar Γ.wide Γ.arcs :=
  Γ.2.2.2.2.2

end ClosedGraph

/-- The tensor product of a finite sequence of graded factorizations, a factorization of the sum
of their potentials.  For the empty sequence it is the polynomial ring in parity `0` and degree
`0`, with zero differential. -/
noncomputable def tensorList {ι : Type} (n : ℕ) :
    (l : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) →
      GradedFactorization ι n (l.map Sigma.fst).sum
  | [] => GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) (fun _ => 0)
  | p :: l => p.2.tensor (tensorList n l)

namespace ClosedGraph

/-- The factorizations of the pieces of a closed graph, over the polynomial ring in the variables
at all the marks: the factorization of each wide edge, the factorization of each arc, and the
factorization of a circle for each loop without marks. -/
noncomputable def pieces (Γ : ClosedGraph M) (n : ℕ) :
    List (Σ w : MvPolynomial M ℚ, GradedFactorization M n w) :=
  Γ.wide.map (fun t => ⟨_, resolutionOne n (t 0) (t 1) (t 2) (t 3)⟩) ++
    Γ.arcs.map (fun a => ⟨_, arcFactorizationB n a.1 a.2⟩) ++
    List.replicate Γ.loops ⟨0, loopFactor M n⟩

/-- The potentials of the wide edges and arcs add up to the sum of the powers of the variables at
the ends of the pieces minus the sum of the powers of the variables at their starts. -/
theorem sum_potential (wide : List (Fin 4 → M)) (arcs : List (M × M)) (n : ℕ) :
    (wide.map fun t => crossingPotential n (t 0) (t 1) (t 2) (t 3)).sum
      + (arcs.map fun a => (MvPolynomial.X a.1 : MvPolynomial M ℚ) ^ (n + 1)
          - MvPolynomial.X a.2 ^ (n + 1)).sum
      = ((headMarks wide arcs).map fun m => (MvPolynomial.X m : MvPolynomial M ℚ) ^ (n + 1)).sum
        - ((tailMarks wide arcs).map
            fun m => (MvPolynomial.X m : MvPolynomial M ℚ) ^ (n + 1)).sum := by
  induction wide with
  | nil =>
    induction arcs with
    | nil => simp [headMarks, tailMarks]
    | cons a arcs ih =>
      simp only [headMarks, tailMarks, List.map_nil, List.sum_nil, zero_add, List.flatMap_nil,
        List.nil_append, List.map_cons, List.sum_cons, List.map_map] at ih ⊢
      rw [ih]
      ring
  | cons t wide ih =>
    simp only [headMarks, tailMarks, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.cons_append, List.nil_append, List.map_append, List.sum_append] at ih ⊢
    rw [add_assoc, ih]
    unfold crossingPotential
    ring

/-- The potentials of the pieces of a closed graph add up to zero. -/
theorem sum_pieces (Γ : ClosedGraph M) (n : ℕ) : ((Γ.pieces n).map Sigma.fst).sum = 0 := by
  have h := sum_potential Γ.wide Γ.arcs n
  have hp : (headMarks Γ.wide Γ.arcs).Perm (tailMarks Γ.wide Γ.arcs) :=
    (List.perm_ext_iff_of_nodup Γ.nodup_headMarks Γ.nodup_tailMarks).2
      fun m => ⟨fun _ => Γ.mem_tailMarks m, fun _ => Γ.mem_headMarks m⟩
  rw [(hp.map _).sum_eq, sub_self] at h
  simp only [pieces, List.map_append, List.map_map, List.sum_append, List.map_replicate,
    List.sum_replicate, smul_zero, add_zero]
  exact h

/-- The factorization `C(Γ)` of a closed marked graph `Γ`: the tensor product, over the polynomial
ring in the variables at all the marks, of the factorizations `C_t` of the wide edges `t`, of the
factorizations `L^i_j` of the arcs and of the factorizations `A⟨1⟩` of the loops without marks,
regarded as a graded factorization over the polynomial ring in the variables at the boundary
points.  As a closed graph has no boundary points, this ring is `ℚ` and the potential is zero: the
factorization `C(Γ)` is a 2-periodic complex of graded rational vector spaces.

See more: khovanov-rozansky-matrix-factorizations-i p.50
See more: khovanov-rozansky-matrix-factorizations-i p.79
Convention: C(Γ) is taken as p.50 treats it, a graded factorization over the ring R′ of the boundary variables, for a closed graph R′ = ℚ, of infinite rank when there are marks; the action of the internal marks, over which the tensor product is formed, is forgotten. -/
noncomputable def factorization (Γ : ClosedGraph M) (n : ℕ) : GradedFactorization Empty n 0 :=
  ((tensorList n (Γ.pieces n)).ofEq
    ((Γ.sum_pieces n).trans (map_zero (MvPolynomial.rename Empty.elim)).symm)).restrict
      Empty.elim (Function.injective_of_subsingleton _)

/-- The mark `m'` follows the mark `m` in the modification of the graph that puts two oriented
arcs in place of each wide edge: an arc of the graph runs from `m` to `m'`, or `m` and `m'` are
the marks `x₄` and `x₁`, or the marks `x₃` and `x₂`, at a wide edge. -/
def Follows (Γ : ClosedGraph M) (m m' : M) : Prop :=
  (m', m) ∈ Γ.arcs ∨ ∃ t ∈ Γ.wide, (t 3 = m ∧ t 0 = m') ∨ (t 2 = m ∧ t 1 = m')

/-- The parity `p(Γ)` of a closed graph: the number of circles in the modification of `Γ` that
erases a neighbourhood of each wide edge and adds in its place two oriented arcs, one from `x₄`
to `x₁` and one from `x₃` to `x₂`.  The circles through marks are the classes of marks that
follow one another, and each loop without marks is one more circle.  A closed graph has finitely
many marks, so the classes are counted in a finite set.

See more: khovanov-rozansky-matrix-factorizations-i p.79 -/
noncomputable def parity (Γ : ClosedGraph M) : ℕ :=
  Nat.card (Quot Γ.Follows) + Γ.loops

/-- The marks `m` and `m'` are joined in the diagram that is left when the wide edges are
deleted: they bound an arc of the graph, or they are the marks `x₁` and `x₂`, or the marks `x₃`
and `x₄`, at a wide edge. -/
def Joined (Γ : ClosedGraph M) (m m' : M) : Prop :=
  (m', m) ∈ Γ.arcs ∨ ∃ t ∈ Γ.wide, (t 0 = m ∧ t 1 = m') ∨ (t 2 = m ∧ t 3 = m')

/-- The number `k` of circles that are left when all the wide edges of a closed graph are
deleted.  Deleting a wide edge joins the two thin edges that leave it into one curve, and the
two thin edges that enter it into another.  The circles through marks are the classes of marks
joined to one another, and each loop without marks is one more circle.  A closed graph has
finitely many marks, so the classes are counted in a finite set.

See more: khovanov-rozansky-matrix-factorizations-i p.11
Convention: at a deleted wide edge the two leaving thin edges are joined to each other and the two entering thin edges to each other; the parity `p(Γ)` counts other circles, those of the modification that joins each entering edge to a leaving one. -/
noncomputable def numCirclesDeletingWideEdges (Γ : ClosedGraph M) : ℕ :=
  Nat.card (Quot Γ.Joined) + Γ.loops

/-- The cohomology `Hʲ(Γ)` of a closed graph in degree `j`, a rational vector space: the
cohomology of the 2-periodic complex `C(Γ)` in the parity `p(Γ)` and in the degree `j` of the
internal grading.  The graded rational vector space `H(Γ)` is the direct sum of the `Hʲ(Γ)`.

See more: khovanov-rozansky-matrix-factorizations-i p.79
See more: khovanov-rozansky-matrix-factorizations-i p.11
Convention: only the cohomology in the parity `p(Γ)` is taken, as in the source's formula `H(Γ) = H^{p(Γ)}(C(Γ))`; that `C(Γ)` has no cohomology in the other parity is a result of the source and no part of this definition.
-/
noncomputable def cohomology (Γ : ClosedGraph M) (n : ℕ) (j : ℤ) : ModuleCat ℚ :=
  ModuleCat.of ℚ ((Γ.factorization n).cohomology (Γ.parity : ZMod 2) j)

end ClosedGraph

end KhovanovRozansky
