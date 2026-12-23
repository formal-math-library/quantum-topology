/-
Oriented triangulations of an oriented manifold and the fundamental chains of a bordism between
cycles of its ends.
-/
import Canon.Bordism.Ends
import Canon.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Manifold.LocalCycle
import Canon.Triangulation.ChainBetween

/-!
# Fundamental chains of triangulated manifolds and of bordisms

An orientation of a triangulation of a closed manifold gives signs to the top-dimensional simplices.
They agree with an orientation of the manifold when every simplex, with its sign, represents
that orientation at the points of its interior.  On a manifold without boundary the chain
`∑ sign Δ • Δ` is then a fundamental cycle, and conversely.

The action of a field on a compact oriented manifold with boundary is an integral over a chain
that represents the fundamental class relative to the boundary and restricts to a chosen cycle
on the boundary.  For a bordism and fundamental cycles of its two ends these are the fundamental
chains whose boundary is the cycle of the outgoing end minus the cycle of the incoming end.

## Main definitions

* `TriangulationB.Orientation.IsFundamental o or`: the signs of the oriented triangulation agree
  with the orientation `or` of the manifold.
* `BordismB.FundamentalChain W y₀ y₁`: the chains of the bordism `W` that represent its
  fundamental class relative to the boundary and have the fundamental cycle `y₁` of the
  outgoing end minus the fundamental cycle `y₀` of the incoming end as boundary.
-/

open CategoryTheory Simplicial Opposite

namespace TriangulationB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Let `M` be a manifold without boundary — a closed one, for a space with a finite triangulation
is compact — and `or` an orientation of it.  An oriented triangulation of `M` records a sign for
each `d`-simplex: `1` when listing the vertices in increasing order gives the orientation of the
simplex, `-1` when it gives the opposite one.  These signs **agree with the orientation** `or` when
`d` is the dimension of `M` and each simplex is oriented by `M`: at every point with positive
barycentric coordinates in a simplex `Δ`, the singular simplex `Δ` with coefficient `sign Δ`
represents the local orientation class of `M`, as a positively oriented affine simplex around the
point does in a chart.  Local homology is used because the triangulation is only a homeomorphism.

In a combinatorial manifold, which by definition has no boundary, every codimension-one simplex
lies on two top simplices and an orientation induces opposite orientations on it, so the signs of
an oriented triangulation of `M` are a `TriangulationB.Orientation`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.63
See more: douglas-reutter-fusion-2-categories-4-manifolds p.60
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
Convention: the orientation of the combinatorial manifold is read as that of the manifold which it triangulates, in local homology at points of positive barycentric coordinates; every dimension `d`, the sign of a point being its orientation. -/
def Orientation.IsFundamental [BoundarylessManifold I M] {T : TriangulationB M} {d : ℕ}
    (o : T.Orientation d) (or : Manifold.Orientation I M) : Prop :=
  Module.finrank ℝ E = d ∧
    ∀ (s : T.Simplex d) (b : stdSimplex ℝ (Fin (d + 1))), (∀ i, 0 < b i) →
      Manifold.IsLocalCycleAt or (Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ)) (s.toSingular b)

end TriangulationB

namespace BordismB

/-- The chains of the bordism `W` from `M` to `N` which **represent the fundamental class
`[W, ∂W]` and satisfy `∂ chain = z`**, for a fixed cycle `z` that represents the fundamental
class of the boundary: `chain` is an integral singular chain of `W`, of dimension `m + 1`, which
represents the fundamental class of the oriented manifold `W` relative to its boundary, and its
boundary is the cycle `z` given by fundamental cycles `y₀` of `M` and `y₁` of `N`, namely `y₁`,
carried into `W` by the inclusion of the outgoing end `N`, minus `y₀`, carried into `W` by the
inclusion of the incoming end `M`.  There is always such a chain, and two of them differ by a
boundary.  Over these chains a cocycle is integrated to define the action on a manifold with
boundary, as a function of the cycle chosen on the boundary.

See more: freed-quinn-finite-gauge-group p.41
Convention: the source has a surface with parametrised boundary circles giving `z`; here a bordism of any dimension, and `z` is a fundamental cycle of the outgoing end minus one of the incoming end, the boundary orientation, each carried into the bordism; chains are finite integer sums of singular simplices. -/
structure FundamentalChain {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)
    (y₀ : FundamentalCycle M) (y₁ : FundamentalCycle N) extends
    AlgebraicTopology.ChainBetween (y₀.push W.inEnd) (y₁.push W.outEnd) where
  /-- The chain represents the fundamental class of the bordism relative to its boundary. -/
  isFundamentalCycle : Manifold.IsFundamentalCycle W.orientation chain

end BordismB
