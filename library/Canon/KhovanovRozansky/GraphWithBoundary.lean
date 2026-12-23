import Canon.KhovanovRozansky.ClosedGraph
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The factorization of a marked graph with boundary

Khovanov and Rozansky attach a graded factorization `C(Γ)` to a planar graph `Γ` in a disc, with
wide edges, oriented thin edges, oriented loops and marks, some of the marks being the points
where thin edges meet the boundary of the disc.  It is the tensor product, over the polynomial
ring in the variables at all the marks, of the factorizations of the wide edges, of the arcs
between consecutive marks and of the loops without marks.  Its potential is a signed sum of powers
of the variables at the boundary points only, and `C(Γ)` is regarded as a factorization over the
polynomial ring in these variables.

A graph with boundary is recorded, as a closed graph is, by its pieces between marks.  That these
pieces fit together to a graph drawn in the disc, with the boundary points on its boundary circle,
is Euler's formula (`KhovanovRozansky.IsPlanarInDisc`).

## Main definitions

* `KhovanovRozansky.IsPlanarInDisc`: the wide edges and arcs are those of a graph in the disc.
* `KhovanovRozansky.GraphWithBoundary`: a marked graph with boundary, for a given family of
  boundary points among the marks.
* `KhovanovRozansky.GraphWithBoundary.potential`: the potential `Σ_b ε_b x_bⁿ⁺¹`.
* `KhovanovRozansky.GraphWithBoundary.factorization`: the factorization `C(Γ)`.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {M B : Type}

/-- The side `a` of the thin edge at a boundary point comes after this point when the boundary
circle of the disc is run through counterclockwise: it is the left side of an edge that leaves the
disc, or the right side of an edge that enters it.  The other side of the edge comes before the
boundary point. -/
def IsAfterPoint (wide : List (Fin 4 → M)) (arcs : List (M × M)) (a : M × Bool) : Prop :=
  a.2 = true ∧ a.1 ∈ headMarks wide arcs ∨ a.2 = false ∧ a.1 ∈ tailMarks wide arcs

/-- The sides of the thin edges at two marks lie along one face of a marked graph in the disc, next
to each other, when the boundary points follow one another on the boundary circle, run through
counterclockwise, in the order `next`: they do so along the graph, or the boundary circle leads from
the one, after the boundary point `b`, to the other, before the boundary point `next b`. -/
def AlongDiscFace (bdry : B → M) (next : Equiv.Perm B) (wide : List (Fin 4 → M))
    (arcs : List (M × M)) (a a' : M × Bool) : Prop :=
  AlongFace wide arcs a a' ∨
    ∃ b, (a.1 = bdry b ∧ IsAfterPoint wide arcs a) ∧
      a'.1 = bdry (next b) ∧ IsAfterPoint wide arcs (a'.1, !a'.2)

/-- Two marks lie on one connected piece of a marked graph in the disc together with the boundary
circle, next to each other: they do so on the graph, or both are boundary points. -/
def OnDiscPiece (bdry : B → M) (wide : List (Fin 4 → M)) (arcs : List (M × M)) (m m' : M) : Prop :=
  OnPiece wide arcs m m' ∨ (∃ b, bdry b = m) ∧ ∃ b, bdry b = m'

section Decidable

variable [DecidableEq M] [Fintype B] (bdry : B → M) (wide : List (Fin 4 → M)) (arcs : List (M × M))

instance (next : Equiv.Perm B) : DecidableRel (AlongDiscFace bdry next wide arcs) := fun a a' => by
  unfold AlongDiscFace IsAfterPoint
  infer_instance

instance : DecidableRel (OnDiscPiece bdry wide arcs) := fun m m' => by
  unfold OnDiscPiece
  infer_instance

end Decidable

/-- The wide edges and arcs are those of a graph drawn in the disc, with the sides left and right at
the wide edges as listed and with the boundary points `bdry b` on the boundary circle, where they
follow one another in some cyclic order `next`.  When every wide edge is shrunk to a point, and the
outside of the disc to one more point if there are boundary points, the pieces fit together to a
graph on a closed oriented surface.  With `w` wide edges and `β` boundary points it has `w` vertices
of degree four, for `β > 0` one more of degree `β`, and half of `4 w + β` edges.  By Euler's formula
the vertices and faces number the edges plus twice the connected pieces exactly when every connected
piece lies on a sphere, so that the graph is drawn in the disc. -/
def IsPlanarInDisc (bdry : B → M) (wide : List (Fin 4 → M)) (arcs : List (M × M)) : Prop :=
  ∃ next : Equiv.Perm B, (∀ b b', next.SameCycle b b') ∧
    2 * (wide.length + min 1 (Nat.card B) + Nat.card (Quot (AlongDiscFace bdry next wide arcs))) =
      4 * wide.length + Nat.card B + 4 * Nat.card (Quot (OnDiscPiece bdry wide arcs))

/-- A marked graph with boundary, with set of marks `M`, the boundary points being the marks
`bdry b`.  Such a graph lies in a disc and has wide edges, oriented thin edges and oriented loops,
with marks on the thin edges and possibly on the loops; the ends of thin edges on the boundary of
the disc are the boundary points, and they are marks.  The marks cut the thin edges and the marked
loops into pieces, and the graph is given by these pieces as a closed graph is: the four marks
`x₁`, `x₂`, `x₃`, `x₄` around every wide edge, `x₁` on the left of the two edges that leave it and
`x₄` on the left of the two that enter it, the pair `(i, j)` for every arc from the mark `j` to the
mark `i`, and the number of loops without marks.

Different boundary points are different marks; no two pieces end at the same mark and no two
start at the same mark; at a mark which is not a boundary point one piece ends and one piece
starts; and a boundary point is either the end of a piece or the start of a piece, not both.  That
the pieces are those of a graph in the disc is Euler's formula
(`KhovanovRozansky.IsPlanarInDisc`). -/
def GraphWithBoundary (bdry : B → M) : Type :=
  {Γ : List (Fin 4 → M) × List (M × M) × ℕ //
    Function.Injective bdry ∧ (headMarks Γ.1 Γ.2.1).Nodup ∧ (tailMarks Γ.1 Γ.2.1).Nodup ∧
      (∀ m, m ∉ Set.range bdry → m ∈ headMarks Γ.1 Γ.2.1 ∧ m ∈ tailMarks Γ.1 Γ.2.1) ∧
        (∀ b, Xor (bdry b ∈ headMarks Γ.1 Γ.2.1) (bdry b ∈ tailMarks Γ.1 Γ.2.1)) ∧
          IsPlanarInDisc bdry Γ.1 Γ.2.1}

namespace GraphWithBoundary

variable {bdry : B → M}

/-- The graph with boundary that has the given wide edges, arcs and number of loops without
marks, when these satisfy the conditions on the marks and are those of a graph in the disc. -/
def mk (wide : List (Fin 4 → M)) (arcs : List (M × M)) (loops : ℕ)
    (injective : Function.Injective bdry) (nodup_headMarks : (headMarks wide arcs).Nodup)
    (nodup_tailMarks : (tailMarks wide arcs).Nodup)
    (mem_of_notMem_range :
      ∀ m, m ∉ Set.range bdry → m ∈ headMarks wide arcs ∧ m ∈ tailMarks wide arcs)
    (xor_mem : ∀ b, Xor (bdry b ∈ headMarks wide arcs) (bdry b ∈ tailMarks wide arcs))
    (isPlanarInDisc : IsPlanarInDisc bdry wide arcs) : GraphWithBoundary bdry :=
  ⟨(wide, arcs, loops), injective, nodup_headMarks, nodup_tailMarks, mem_of_notMem_range,
    xor_mem, isPlanarInDisc⟩

/-- The wide edges, each given by the four marks `x₁`, `x₂`, `x₃`, `x₄` that bound it: `x₁`, `x₂`
on the thin edges that leave it and `x₃`, `x₄` on the thin edges that enter it. -/
def wide (Γ : GraphWithBoundary bdry) : List (Fin 4 → M) :=
  Γ.1.1

/-- The arcs between consecutive marks: the pair `(i, j)` is an arc from `j` to `i`. -/
def arcs (Γ : GraphWithBoundary bdry) : List (M × M) :=
  Γ.1.2.1

/-- The number of oriented loops without marks. -/
def loops (Γ : GraphWithBoundary bdry) : ℕ :=
  Γ.1.2.2

/-- Different boundary points are different marks. -/
theorem injective (Γ : GraphWithBoundary bdry) : Function.Injective bdry :=
  Γ.2.1

/-- No two pieces end at the same mark. -/
theorem nodup_headMarks (Γ : GraphWithBoundary bdry) : (headMarks Γ.wide Γ.arcs).Nodup :=
  Γ.2.2.1

/-- No two pieces start at the same mark. -/
theorem nodup_tailMarks (Γ : GraphWithBoundary bdry) : (tailMarks Γ.wide Γ.arcs).Nodup :=
  Γ.2.2.2.1

/-- At a mark which is not a boundary point a piece ends and a piece starts. -/
theorem mem_of_notMem_range (Γ : GraphWithBoundary bdry) {m : M} (hm : m ∉ Set.range bdry) :
    m ∈ headMarks Γ.wide Γ.arcs ∧ m ∈ tailMarks Γ.wide Γ.arcs :=
  Γ.2.2.2.2.1 m hm

/-- A boundary point is the end of a piece or the start of a piece, and not both. -/
theorem xor_mem (Γ : GraphWithBoundary bdry) (b : B) :
    Xor (bdry b ∈ headMarks Γ.wide Γ.arcs) (bdry b ∈ tailMarks Γ.wide Γ.arcs) :=
  Γ.2.2.2.2.2.1 b

/-- The wide edges and arcs of a graph with boundary are those of a graph in the disc. -/
theorem isPlanarInDisc (Γ : GraphWithBoundary bdry) : IsPlanarInDisc bdry Γ.wide Γ.arcs :=
  Γ.2.2.2.2.2.2

open scoped Classical in
/-- The sign `ε_b` of a boundary point `b`: it is `1` when the thin edge at `b` is oriented out
of the disc, that is, when a piece of the graph ends at `b`, and `-1` when the edge is oriented
into the disc, that is, when a piece starts at `b`. -/
noncomputable def boundarySign (Γ : GraphWithBoundary bdry) (b : B) : ℤ :=
  if bdry b ∈ headMarks Γ.wide Γ.arcs then 1 else -1

/-- The potential `w = Σ_b ε_b x_bⁿ⁺¹` of a graph with boundary, a polynomial in the variables at
the boundary points `b`. -/
noncomputable def potential [Fintype B] (Γ : GraphWithBoundary bdry) (n : ℕ) :
    MvPolynomial B ℚ :=
  ∑ b, Γ.boundarySign b • (MvPolynomial.X b : MvPolynomial B ℚ) ^ (n + 1)

/-- The factorizations of the pieces of a graph with boundary, over the polynomial ring in the
variables at all the marks: the factorization `C_t` of each wide edge `t`, the factorization
`L^i_j` of each arc from `j` to `i`, and the factorization `A⟨1⟩` of a circle for each loop
without marks. -/
noncomputable def pieces (Γ : GraphWithBoundary bdry) (n : ℕ) :
    List (Σ w : MvPolynomial M ℚ, GradedFactorization M n w) :=
  Γ.wide.map (fun t => ⟨_, resolutionOne n (t 0) (t 1) (t 2) (t 3)⟩) ++
    Γ.arcs.map (fun a => ⟨_, arcFactorizationB n a.1 a.2⟩) ++
    List.replicate Γ.loops ⟨0, loopFactor M n⟩

/-- The sum of the powers of the variables at the ends of the pieces minus the sum of the powers
of the variables at their starts is the potential of the graph: the terms of the marks that are
not boundary points cancel. -/
theorem sum_headMarks_sub_sum_tailMarks [Fintype B] (Γ : GraphWithBoundary bdry) (n : ℕ) :
    ((headMarks Γ.wide Γ.arcs).map fun m => (MvPolynomial.X m : MvPolynomial M ℚ) ^ (n + 1)).sum
      - ((tailMarks Γ.wide Γ.arcs).map
          fun m => (MvPolynomial.X m : MvPolynomial M ℚ) ^ (n + 1)).sum
      = MvPolynomial.rename bdry (Γ.potential n) := by
  classical
  set H := headMarks Γ.wide Γ.arcs with hH
  set T := tailMarks Γ.wide Γ.arcs with hT
  set g : M → MvPolynomial M ℚ := fun m => MvPolynomial.X m ^ (n + 1) with hg
  have hHT : H.toFinset \ T.toFinset = (Finset.univ.filter fun b => bdry b ∈ H).image bdry := by
    ext m
    simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h₁, h₂⟩
      by_contra hb
      have hm : m ∉ Set.range bdry := fun ⟨b, e⟩ => hb ⟨b, e ▸ h₁, e⟩
      exact h₂ (Γ.mem_of_notMem_range hm).2
    · rintro ⟨b, hb, rfl⟩
      exact ⟨hb, (Γ.xor_mem b).elim (fun h => h.2) fun h => absurd hb h.2⟩
  have hTH : T.toFinset \ H.toFinset = (Finset.univ.filter fun b => bdry b ∉ H).image bdry := by
    ext m
    simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h₁, h₂⟩
      by_contra hb
      have hm : m ∉ Set.range bdry := fun ⟨b, e⟩ => hb ⟨b, e ▸ h₂, e⟩
      exact h₂ (Γ.mem_of_notMem_range hm).1
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(Γ.xor_mem b).elim (fun h => absurd h.1 hb) fun h => h.1, hb⟩
  have h₁ : (H.map g).sum = ∑ m ∈ H.toFinset, g m := (List.sum_toFinset g Γ.nodup_headMarks).symm
  have h₂ : (T.map g).sum = ∑ m ∈ T.toFinset, g m := (List.sum_toFinset g Γ.nodup_tailMarks).symm
  have h₃ : ∑ m ∈ H.toFinset, g m - ∑ m ∈ T.toFinset, g m
      = ∑ m ∈ H.toFinset \ T.toFinset, g m - ∑ m ∈ T.toFinset \ H.toFinset, g m := by
    rw [← Finset.sum_inter_add_sum_sdiff H.toFinset T.toFinset g,
      ← Finset.sum_inter_add_sum_sdiff T.toFinset H.toFinset g, Finset.inter_comm]
    ring
  rw [h₁, h₂, h₃, hHT, hTH, Finset.sum_image fun _ _ _ _ e => Γ.injective e,
    Finset.sum_image fun _ _ _ _ e => Γ.injective e, potential, map_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ fun b => bdry b ∈ H, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun b hb => ?_) (Finset.sum_congr rfl fun b hb => ?_)
  · rw [boundarySign, if_pos (Finset.mem_filter.1 hb).2, one_smul, map_pow,
      MvPolynomial.rename_X]
  · rw [boundarySign, if_neg (Finset.mem_filter.1 hb).2, neg_smul, one_smul, map_neg, map_pow,
      MvPolynomial.rename_X]

/-- The potentials of the pieces of a graph with boundary add up to its potential, seen as a
polynomial in the variables at all the marks. -/
theorem sum_pieces [Fintype B] (Γ : GraphWithBoundary bdry) (n : ℕ) :
    ((Γ.pieces n).map Sigma.fst).sum = MvPolynomial.rename bdry (Γ.potential n) := by
  rw [← Γ.sum_headMarks_sub_sum_tailMarks n, ← ClosedGraph.sum_potential Γ.wide Γ.arcs n]
  simp only [pieces, List.map_append, List.map_map, List.sum_append, List.map_replicate,
    List.sum_replicate, smul_zero, add_zero]
  rfl

/-- The factorization `C(Γ)` of a marked graph `Γ` with boundary: the tensor product, over the
polynomial ring in the variables at all the marks, of the factorizations `C_t` of the wide edges
`t`, of the factorizations `L^i_j` of the arcs and of the factorizations `A⟨1⟩` of the loops
without marks, regarded as a graded factorization over the polynomial ring in the variables at
the boundary points alone.  Its potential is `Σ_b ε_b x_bⁿ⁺¹`, the sum over the boundary points
`b`, where `ε_b` is `1` if the edge at `b` is oriented out of the disc and `-1` if it is oriented
into the disc.

See more: standard textbooks
See more: khovanov-rozansky-matrix-factorizations-i p.48
See more: khovanov-rozansky-matrix-factorizations-i p.50
See more: khovanov-rozansky-matrix-factorizations-i p.8
Convention: the graph in the disc is given by its pieces between marks, up to isotopy and the places of its connected pieces, and that it can be drawn in the disc is Euler's formula `V - E + F = 2` for each connected piece, the boundary points having some cyclic order on the boundary circle; the boundary points are an injective family `bdry` of marks, indexed by a finite type; `n` may be any natural number, where the source takes `n ≥ 1`. -/
noncomputable def factorization [Fintype B] (Γ : GraphWithBoundary bdry) (n : ℕ) :
    GradedFactorization B n (Γ.potential n) :=
  ((tensorList n (Γ.pieces n)).ofEq (Γ.sum_pieces n)).restrict bdry Γ.injective

end GraphWithBoundary

end KhovanovRozansky
