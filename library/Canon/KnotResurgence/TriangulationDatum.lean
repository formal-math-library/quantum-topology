/-
Neumann–Zagier data of ideal triangulations of knot complements.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.KnotResurgence.NeumannZagier
import Canon.KnotResurgence.GluingRows
import Canon.Knot.Sphere
import Canon.Knot.Tube

/-!
# Neumann–Zagier data of ideally triangulated knot complements

A knot complement is triangulated here through the exterior of a tube of the knot: the boundary
torus is tiled by the truncation triangles.  The rows of the Neumann–Zagier matrices come from
all edges but one and from a meridian loop on that torus.

## Main definitions

* `TuraevViro.GluedTetrahedra.IsNeumannZagierDatum`: the data read off from a triangulation and
  a cusp loop.
* `Knot.Tube.IsMeridianLoop`: cusp loops that represent the meridian of the knot.
-/

noncomputable section

open scoped Manifold
open Finset

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) [DecidableEq T.Tet]

/-- `D` is a **Neumann–Zagier datum of the one-cusped triangulation** with respect to the
peripheral simple closed curve recorded by `L`: the rows are those of all edges but one and of
`L` (`HasNeumannZagierRows`), so that the equations of `D` at its shapes are the gluing equations
and that of `L` (theorem `TuraevViro.GluedTetrahedra.IsNeumannZagierDatum.equation_iff`), and the
flattening of `D` is one of the triangulation along `L`. These are the tuples `(z, A, B, f)` of a
solution `z` of the gluing equations of all edges and of the curve, the matrices `A`, `B` of these
equations and a combinatorial flattening:
`TuraevViro.GluedTetrahedra.exists_isNeumannZagierDatum_iff`.

See more: dimofte-garoufalidis-quantum-content-gluing p.10
See more: dimofte-garoufalidis-quantum-content-gluing p.4
See more: dimofte-garoufalidis-quantum-content-gluing p.6
Convention: quad types other than `{0,1}`, `{2,3}` come from renumbering vertices, and `det B` may vanish, as p.4 allows; `L` is the chosen curve `μ`, for a knot complement a meridian (`Knot.Tube.IsMeridianLoop`); any edge may be omitted. -/
def IsNeumannZagierDatum (L : T.CuspLoop) (D : NeumannZagierDatum T.Tet) : Prop :=
  T.IsOneCusped ∧ L.IsPeripheralCurve ∧
    T.HasNeumannZagierRows (Equiv.refl T.Tet) L D.A D.B D.ν ∧
    T.IsCombinatorialFlattening L fun t => ![D.f t, 1 - D.f t - D.f'' t, D.f'' t]

end TuraevViro.GluedTetrahedra

namespace Knot.Tube

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (N : Tube K)

/-- The closed path lies on the boundary torus of the tube and winds there `p` times around the
knot and `q` times along it: its tube coordinates lift to real functions that grow by `2 π p` and
`2 π q`. -/
def HasWinding {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (γ : Path x x) (p q : ℤ) :
    Prop :=
  ∃ a b : C(unitInterval, ℝ), a 1 - a 0 = q * (2 * Real.pi) ∧ b 1 - b 0 = p * (2 * Real.pi) ∧
    ∀ s, γ s = N 0 (a s, Complex.exp (b s * Complex.I))

/-- The closed path winds once around the knot, in either sense, and zero times along it. -/
def IsMeridianPath {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (γ : Path x x) : Prop :=
  N.HasWinding γ 1 0 ∨ N.HasWinding γ (-1) 0

/-- A cusp loop of a triangulation of the exterior of a tube is a **meridian loop** when it is that
of a simple closed curve on the boundary torus of the tube, in general position with the
triangulation of the torus, which winds once around the knot, in either sense, and zero times along
it: a simple closed curve that represents the meridian `[μ]`.  Equivalently, this simple closed
curve bounds a disc in the solid torus `N(K)` and none on its boundary torus
(`Knot.Tube.isMeridianLoop_iff_boundsDisk`), which is how the source defines the meridian.  For an
ideal triangulation the curve may be any simple closed curve that cuts off the corners of the loop
(`Knot.Tube.isMeridianLoop_iff_cutsOff`), and each of these curves decides
(`Knot.Tube.isMeridianLoop_iff_of_cutsOff`).

See more: purcell-hyperbolic-knot-theory p.326
See more: purcell-hyperbolic-knot-theory p.327
See more: dimofte-garoufalidis-quantum-content-gluing p.10
Convention: either orientation; the curve runs straight through each triangle, which an isotopy fixing the sides achieves for every simple normal curve. -/
def IsMeridianLoop (T : TuraevViro.GluedTetrahedra ↥N.exterior) (L : T.CuspLoop) : Prop :=
  ∃ (x : ↥N.exterior) (γ : Path x x), L.IsSimpleRealization γ ∧
    N.IsMeridianPath (γ.map continuous_subtype_val)

end Knot.Tube

end
