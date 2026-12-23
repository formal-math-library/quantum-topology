/-
Wirings of a planar surface with distinguished boundary points into a larger planar surface, after
Aiston and Morton, Idempotents of Hecke algebras of type A, section 2.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Wirings of a planar surface into a planar surface

Let `F` be a planar surface that lies in a planar surface `F'`. Each of them has finitely many
distinguished points on its boundary: the inputs, where arcs of the oriented diagrams in the surface
begin, and the outputs, where they end. A wiring of `F` into `F'` is an oriented diagram in the part
of `F'` outside `F`: arcs and closed curves that meet only in crossings, at each of which one strand
passes over the other, such that the ends of the arcs are exactly the distinguished points of the
two surfaces. An arc takes over at each output of `F` and leads to each input of `F`, so that every
oriented diagram in `F` is completed to an oriented diagram in `F'`.

## Main definitions

* `Knot.IsPlanarSurface F`: the subset `F` of the plane is a compact surface with boundary.
* `Knot.SurfaceWiring F Qin Qout F' Qin' Qout'`: the wirings of the surface `F` with the inputs
  `Qin` and the outputs `Qout` into the surface `F'` with the inputs `Qin'` and the outputs `Qout'`.
-/

open Set
open scoped ContDiff

namespace Knot

/-- The subset `F` of the plane is a planar surface: a compact surface with boundary in the plane.
It is compact, it is the closure of its interior, and its frontier, the boundary of the surface,
is the union of finitely many simple closed curves that do not meet: the curve `γ k` is a
continuous map of period `1` that is injective on `[0, 1)`. -/
def IsPlanarSurface (F : Set ℂ) : Prop :=
  IsCompact F ∧ closure (interior F) = F ∧
    ∃ (n : ℕ) (γ : Fin n → ℝ → ℂ), (∀ k, Continuous (γ k)) ∧
      (∀ k, Function.Periodic (γ k) 1) ∧
      (∀ k k', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, γ k t = γ k' t' → k = k' ∧ t = t') ∧
      frontier F = ⋃ k, range (γ k)

/-- The parameters of a strand of a diagram with `m` arcs and `n` closed curves: the interval
`[0, 1]` for an arc and, a closed curve being run through once in a period, the interval `[0, 1)`
for a closed curve. -/
def strandDomain {m n : ℕ} : Fin m ⊕ Fin n → Set ℝ :=
  Sum.elim (fun _ => Icc 0 1) fun _ => Ico 0 1

/-- A wiring of a surface `F` into a surface `F'`, each a planar surface or the whole plane, with
`F` a subset of `F'`. The distinguished points on the boundary of `F` are its inputs `Qin`, where
the arcs of the oriented diagrams in `F` begin, and its outputs `Qout`, where they end; those of
`F'` are `Qin'` and `Qout'`. No point is distinguished for both surfaces.

The wiring is an oriented diagram of arcs and closed curves in `F'` outside `F`. Its strands are
finitely many arcs, the images of `[0, 1]` under the smooth immersions `arc i`, and finitely many
closed curves, the images of the smooth immersions `circle j` of period `1`, all directed by their
parameters. Apart from the ends of the arcs the strands lie in the interior of `F'` and outside `F`.
The ends of the arcs are exactly the distinguished points of `F` and of `F'`, and every
distinguished point is the end of exactly one arc. The arcs begin at the outputs of `F`, where
strands of the diagrams in `F` arrive, and at the inputs of `F'`; they end at the inputs of `F` and
at the outputs of `F'`. The strands are in general position: where two different parameters give the
same point of the plane the two velocities are linearly independent, so that the strands cross
there, and no point is met three times. The diagram records which strand is over at each crossing:
`over` is a set of parameters of crossings that contains, for each crossing, exactly one of its two
parameters, that of the strand that passes over the other.

See more: standard textbooks
See more: aiston-morton-idempotents-hecke p.3
See more: aiston-morton-idempotents-hecke p.5
Convention: a planar surface is the plane `ℂ` or a compact surface with boundary in it, its inclusion `F ⊆ F'`; diagrams are oriented, so distinguished points are inputs or outputs, none for both surfaces; strands are smooth immersed arcs and circles in general position, `over` the parameters of those above.
-/
structure SurfaceWiring (F Qin Qout F' Qin' Qout' : Set ℂ) where
  isPlanarSurface : IsPlanarSurface F ∨ F = univ
  isPlanarSurface' : IsPlanarSurface F' ∨ F' = univ
  subset : F ⊆ F'
  marked_subset : Qin ∪ Qout ⊆ frontier F
  marked_subset' : Qin' ∪ Qout' ⊆ frontier F'
  marked_disjoint : Disjoint (Qin ∪ Qout) (Qin' ∪ Qout')
  /-- The number of arcs. -/
  arcs : ℕ
  /-- The number of closed curves. -/
  circles : ℕ
  /-- The arcs; only the restriction of `arc i` to `[0, 1]` matters. -/
  arc : Fin arcs → ℝ → ℂ
  /-- The closed curves, as maps of period `1`. -/
  circle : Fin circles → ℝ → ℂ
  /-- The parameters, at the crossings, of the strands that pass over. -/
  over : Set ((Fin arcs ⊕ Fin circles) × ℝ)
  arc_contDiff : ∀ i, ContDiff ℝ ∞ (arc i)
  circle_contDiff : ∀ j, ContDiff ℝ ∞ (circle j)
  circle_periodic : ∀ j, Function.Periodic (circle j) 1
  arc_deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (arc i) t ≠ 0
  circle_deriv_ne_zero : ∀ j t, deriv (circle j) t ≠ 0
  arc_mem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, arc i t ∈ interior F' \ F
  circle_mem : ∀ j t, circle j t ∈ interior F' \ F
  range_arc_zero : range (fun i => arc i 0) = Qout ∪ Qin'
  range_arc_one : range (fun i => arc i 1) = Qin ∪ Qout'
  arc_ends_injective : ∀ i i', ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ),
    arc i s = arc i' t → i = i' ∧ s = t
  transverse : ∀ a b, ∀ s ∈ strandDomain a, ∀ t ∈ strandDomain b, (a, s) ≠ (b, t) →
    Sum.elim arc circle a s = Sum.elim arc circle b t →
    LinearIndependent ℝ ![deriv (Sum.elim arc circle a) s, deriv (Sum.elim arc circle b) t]
  no_triple : ∀ a b d, ∀ s ∈ strandDomain a, ∀ t ∈ strandDomain b, ∀ u ∈ strandDomain d,
    (a, s) ≠ (b, t) → (a, s) ≠ (d, u) → (b, t) ≠ (d, u) →
    Sum.elim arc circle a s = Sum.elim arc circle b t →
    Sum.elim arc circle a s ≠ Sum.elim arc circle d u
  over_xor : ∀ a b, ∀ s ∈ strandDomain a, ∀ t ∈ strandDomain b, (a, s) ≠ (b, t) →
    Sum.elim arc circle a s = Sum.elim arc circle b t → Xor ((a, s) ∈ over) ((b, t) ∈ over)
  over_subset : ∀ x ∈ over, x.2 ∈ strandDomain x.1 ∧ ∃ b, ∃ t ∈ strandDomain b, x ≠ (b, t) ∧
    Sum.elim arc circle x.1 x.2 = Sum.elim arc circle b t

end Knot
