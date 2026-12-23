/-
Singular links of a given pattern in a manifold with boundary, after Habiro, Claspers and finite
type invariants of links, §6.1.
-/
import Canon.Clasper.CurveSystem

/-!
# Singular links of a pattern

A link of a pattern is a proper embedding of some intervals and circles in a manifold with
boundary.  A singular link of the same pattern is a proper immersion that is allowed to fail to be
an embedding in the mildest way: finitely many points of the manifold are the image of two points
of the source, and there the two strands cross with different tangent directions.  Singular links
with `k` double points are the objects on which the `k`-th term of the Vassiliev–Goussarov
filtration is built.

## Main definitions

* `Clasper.SingularLink I M P c`: singular links in `M` of the pattern formed by `a` intervals
  and `c` circles and by the map `P : Fin a × Bool → M`, which places the end points of the
  intervals.  The finite set of double points is `Clasper.SingularLink.doublePoints`.
* `Clasper.SingularLink.component`: the components of a singular link, one for each interval
  and each circle of the source.
-/

open scoped Manifold ContDiff
open Set

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-- A singular link of the pattern `(a, c, P)` in the Hausdorff smooth manifold `M` (modelled on
`I`, possibly with boundary): a proper smooth immersion into `M` of the disjoint union of `a`
copies of the interval `[0, 1]` and of `c` circles which restricts on the `2a` boundary points to
the injective map `P`, and whose singularities are finitely many transverse double points.

That the charts of `M` are smoothly compatible and that `M` is Hausdorff belongs to the structure
(the fields `isManifold` and `t2Space`): smoothness, the immersion condition and transversality
are then the same in whichever charts they are read.  A charted space without these two
properties carries no singular link.

The immersion is the curve system `curves`: a map on the parameter space `CurveParam a c` that
takes the same value on parameters standing for the same point of a circle, whose arcs and
closed curves are smooth and whose velocity vanishes nowhere.  It sits properly in `M`
(`Clasper.IsProper`), as a link of a pattern does: the arcs meet the boundary of `M` in their end
points only and are not tangent to it there, and the circles lie in the interior.  The `i`-th arc
runs from the point `P (i, false)` to the point `P (i, true)`, and these `2a` points are pairwise
distinct.

The finite set `doublePoints` consists of the points of `M` that are the image of two different
points of the source.  No three different points of the source have the same image, so each
double point is the image of exactly two of them, and the velocities of the two strands through
a double point are linearly independent.

See more: habiro-claspers p.46
See more: habiro-claspers p.46
Convention: the 1-manifold is a intervals and c circles (the line modulo 2π); M is any Hausdorff smooth manifold, the source's being a compact connected oriented 3-manifold; proper means, as for links of a pattern, that the curves meet the boundary of M exactly in the end points of the arcs, transversally. -/
structure SingularLink (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] {a : ℕ} (P : Fin a × Bool → M) (c : ℕ) where
  /-- The charts of the ambient space are smoothly compatible: it is a smooth manifold. -/
  [isManifold : IsManifold I ∞ M]
  /-- The ambient space is Hausdorff. -/
  [t2Space : T2Space M]
  /-- The immersion, as a system of `a` arcs and `c` closed curves. -/
  curves : CurveParam a c → M
  /-- The double points. -/
  doublePoints : Finset M
  /-- Parameters standing for the same point of a circle have the same image. -/
  curves_eq_of_sameParam : ∀ x y, SameParam x y → curves x = curves y
  /-- Each arc is a smooth map of the interval. -/
  arc_contMDiff : ∀ i : Fin a,
    ContMDiff (𝓡∂ 1) I ∞ fun t : Icc (0 : ℝ) 1 => curves (Sum.inl (i, t))
  /-- Each closed curve is a smooth map of the line. -/
  circle_contMDiff : ∀ j : Fin c, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => curves (Sum.inr (j, s))
  /-- The velocity vanishes nowhere. -/
  velocity_ne_zero : ∀ x, velocity I curves x ≠ 0
  /-- The arcs end transversally on the boundary of `M`, and nothing else meets the boundary. -/
  isProper : IsProper I curves
  /-- The `i`-th arc starts at the point `P (i, false)` of the pattern. -/
  arc_zero : ∀ i, curves (Sum.inl (i, 0)) = P (i, false)
  /-- The `i`-th arc ends at the point `P (i, true)` of the pattern. -/
  arc_one : ∀ i, curves (Sum.inl (i, 1)) = P (i, true)
  /-- The pattern places the end points of the intervals at pairwise distinct points. -/
  pattern_injective : Function.Injective P
  /-- The double points are the images of two different points of the source. -/
  mem_doublePoints : ∀ p, p ∈ doublePoints ↔
    ∃ x y, ¬ SameParam x y ∧ curves x = p ∧ curves y = p
  /-- No three different points of the source have the same image. -/
  sameParam_of_eq : ∀ x y z, curves x = curves y → curves y = curves z →
    SameParam x y ∨ SameParam y z ∨ SameParam x z
  /-- The two strands through a double point have linearly independent velocities there. -/
  linearIndependent_velocity : ∀ x y, ¬ SameParam x y → curves x = curves y →
    LinearIndependent ℝ ![velocity I curves x, velocity I curves y]

namespace SingularLink

/-- The components of a singular link: the image of the `i`-th interval of the source, for the
index `Sum.inl i`, and the image of the `j`-th circle, for the index `Sum.inr j`.  Different
components may meet, in double points of the singular link.

See more: habiro-claspers p.46
Convention: the connected components of the source are named by indices, `Sum.inl i` for the `i`-th interval and `Sum.inr j` for the `j`-th circle. -/
def component (γ : SingularLink I M P c) : Fin a ⊕ Fin c → Set M :=
  Sum.elim (fun i => range fun t : Icc (0 : ℝ) 1 => γ.curves (Sum.inl (i, t)))
    (fun j => range fun s : ℝ => γ.curves (Sum.inr (j, s)))

end SingularLink

end Clasper
