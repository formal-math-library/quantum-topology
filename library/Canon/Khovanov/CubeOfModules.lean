/-
The cube of modules of a link diagram: a module at every vertex of the cube of resolutions and a
linear map along every edge.
-/
import Canon.Khovanov.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The cube of modules of a link diagram

Khovanov's Frobenius algebra `A = ℚ[x]/(x²)` has the basis `1`, `x`, the multiplication `m` and
the comultiplication `Δ`.  The cube of modules of a link diagram `D` attaches to every vertex `J`
of the cube of resolutions the tensor product of copies of `A`, one for each component of the
resolution `D(J)`, and to every edge of the cube, which changes one crossing from the
0-resolution to the 1-resolution and so merges two components or splits one, the map that
applies `m` or `Δ` to the factors of these components and is the identity on the others.

## Main definition

* `KhovanovB.cubeOfModules D J c`: the map of the edge of the cube of modules of `D` that starts
  at the vertex `J` and changes the crossing `c`, between the modules of its two ends.
-/

namespace KhovanovB

open Diagram

/-- The cube of modules of the link diagram `D`, over the rational numbers.  A vertex `J` of the
cube of resolutions is a state of `D`, the choice of the 0-resolution (`false`) or the
1-resolution (`true`) at every crossing, and `D(J)` is the resolution of `D` at `J`, a collection
of circles.  The module `M_J(D)` of the vertex `J` is the tensor product of copies of the algebra
`A = ℚ[x]/(x²)`, one factor for each circle of `D(J)`; with the basis `1`, `x` of `A` it has as
basis the labellings of the circles of `D(J)` by `1` and `x`, a labelling standing for the tensor
of its labels, and it is given as the space of the rational functions on these labellings.

The value `cubeOfModules D J c` is the map `d_{J→J'} : M_J(D) → M_{J'}(D)` of the edge of the
cube from `J`, in which the crossing `c` has the 0-resolution, to the vertex `J'` that differs
from `J` in the 1-resolution at `c`.  The circles of `D(J)` that do not pass through `c` are
also circles of `D(J')`, and the map keeps their labels.  If two circles of `D(J)` pass through
`c`, they merge into one circle of `D(J')`, and the map applies the multiplication
`m(1 ⊗ 1) = 1`, `m(1 ⊗ x) = m(x ⊗ 1) = x`, `m(x ⊗ x) = 0` to their labels; if one circle of
`D(J)` passes through `c`, it splits into two circles of `D(J')`, and the map applies the
comultiplication `Δ(1) = 1 ⊗ x + x ⊗ 1`, `Δ(x) = x ⊗ x` to its label.  So the coefficient of
the labelling `ℓ'` of `D(J')` in the image of the labelling `ℓ` of `D(J)` is the entry
`KhovanovB.edgeIncidence` of the matrix of the edges that change `c`, with the structure
constants of `m` and `Δ`, at the enhanced states `(J, ℓ)` and `(J', ℓ')`.

See more: lawson-lipshitz-sarkar-burnside p.8
See more: lawson-lipshitz-sarkar-burnside p.8
Convention: `M_J(D)` is the space of the functions on the labellings of the circles of `D(J)`, the label `false` being `1` and `true` being `x`; the map is given for every vertex `J` and crossing `c`, and is zero when `c` has the 1-resolution in `J`, where the cube has no edge. -/
def cubeOfModules (D : PD) (J : D.State) (c : D.Crossing) :
    ((D.Circle J → Bool) → ℚ) →ₗ[ℚ] ((D.Circle (Function.update J c true) → Bool) → ℚ) :=
  Matrix.vecMulLinear (Matrix.of fun (ℓ : D.Circle J → Bool)
      (ℓ' : D.Circle (Function.update J c true) → Bool) =>
    ((edgeIncidence mulCoeff comulCoeff D c ⟨J, ℓ⟩ ⟨Function.update J c true, ℓ'⟩ : ℤ) : ℚ))

end KhovanovB
