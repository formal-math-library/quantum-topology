/-
The rows of the Neumann–Zagier matrices of an ideal triangulation.
-/
import Canon.KnotResurgence.PeripheralCurve
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The rows of the Neumann–Zagier matrices

The Neumann–Zagier matrices of a one-cusped ideal triangulation have a row for every edge but one
and a row for a peripheral simple closed curve.  The two conditions here are shared by the data
`NeumannZagierDatum` and by `TuraevViro.GluedTetrahedra.IsNeumannZagierDatum`.

## Main definitions

* `TuraevViro.GluedTetrahedra.HasNeumannZagierRows`: matrices read off from a triangulation and a
  loop.
* `TuraevViro.IsAttachedToTriangulation`: matrices read off from some one-cusped ideal
  triangulation and some peripheral simple closed curve on it.
-/

noncomputable section

open Finset

namespace TuraevViro

namespace GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) {ι : Type*}

/-- With the tetrahedra numbered by `tet`, the rows of `(A B)` and `ν` are those of all edges but
one, `e i₀`, which gives place to the loop `L`: with `G`, `G'`, `G''` the incidence numbers,
`A = G - G'`, `B = G'' - G'`, and `ν = 2 - ΣG'` at an edge, `ν = -ΣG'` at the loop. Turning the quad
types of some tetrahedra puts `B - A` and `-A` in the place of their columns of `A` and `B`
(`FurtherTheory.QuadType.hasNeumannZagierRows_turnOn`).

See more: dimofte-garoufalidis-quantum-content-gluing p.10
Convention: the loop is given, meant a peripheral simple closed curve as `IsAttachedToTriangulation` asks; any edge may be omitted, and rows, edges and tetrahedra are numbered by `ι`; the quad types are those of the numbering of the vertices, the others come from renumbering. -/
def HasNeumannZagierRows (tet : ι ≃ T.Tet) (L : T.CuspLoop) (A B : Matrix ι ι ℤ) (ν : ι → ℤ) :
    Prop :=
  ∃ (e : ι ≃ T.Edge) (i₀ : ι), ∀ i,
    (i ≠ i₀ →
      (∀ j, A i j = (T.edgeCount (e i) (tet j) 0 : ℤ) - T.edgeCount (e i) (tet j) 1 ∧
        B i j = (T.edgeCount (e i) (tet j) 2 : ℤ) - T.edgeCount (e i) (tet j) 1) ∧
      ν i = 2 - ∑ t, (T.edgeCount (e i) t 1 : ℤ)) ∧
    (i = i₀ →
      (∀ j, A i j = L.cornerCount (tet j) 0 - L.cornerCount (tet j) 1 ∧
        B i j = L.cornerCount (tet j) 2 - L.cornerCount (tet j) 1) ∧
      ν i = -∑ t, L.cornerCount t 1)

end GluedTetrahedra

/-- The matrices are read off from a one-cusped oriented ideal triangulation with its tetrahedra
indexed by `ι`, one of its edges omitted, and a peripheral simple closed curve on it.  By
`TuraevViro.isAttachedToTriangulation_iff` these are the matrices of the source for all one-cusped
oriented ideal triangulations, all quad types, peripheral simple closed curves and omitted edges.
Then `A` and `B` are the upper half of a symplectic matrix with rational entries
(`TuraevViro.IsAttachedToTriangulation.exists_fromBlocks_mem_symplecticGroup`): `A Bᵀ` is symmetric
(`TuraevViro.IsAttachedToTriangulation.mul_transpose_eq`) and the rows of `(A B)` are independent.

See more: dimofte-garoufalidis-quantum-content-gluing p.10
Convention: the triangulation, quad types, edge and curve are existential; the curve is any peripheral simple closed one, a meridian only where a knot complement asks it (`Knot.Tube.IsMeridianLoop`). -/
def IsAttachedToTriangulation {ι : Type*} (A B : Matrix ι ι ℤ) (ν : ι → ℤ) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (T : GluedTetrahedra M) (tet : ι ≃ T.Tet) (L : T.CuspLoop),
    T.IsOneCusped ∧ L.IsPeripheralCurve ∧ T.HasNeumannZagierRows tet L A B ν

end TuraevViro

end
