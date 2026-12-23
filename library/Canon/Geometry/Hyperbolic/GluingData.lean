import Canon.Geometry.Hyperbolic.TetrahedronShape
import Canon.KnotResurgence.PeripheralCurve
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Thurston's gluing and completeness equations

An ideal triangulation of a knot complement whose tetrahedra are decorated by variables `z_k`
gives two groups of equations on these variables: one for each edge of the triangulation, read off
from the edges of the tetrahedra glued there, and one for each of a meridian and a longitude on the
torus tiled by the truncation triangles, read off from the corners that the curve cuts off.

## Main definitions

* `GluingData`: a decorated ideal triangulation with a meridian and a longitude on its cusp.
* `GluingData.EdgeEquations`: the gluing equations, one for each edge.
* `GluingData.CuspEquations`: the completeness equations of the cusp torus.
-/

open TuraevViro UpperHalfSpace

/-- What **Thurston's equations** are read off from: an ideal triangulation of a knot complement
`M` by truncated tetrahedra, whose truncation triangles form a torus, a meridian and a longitude
there, two simple closed curves that together generate its first homology, and the decoration of
each tetrahedron by the variables `z_1, …, z_c`, attached to the arcs of a diagram of the knot: its
shape parameter is one of them, the inverse of one, or the quotient of two.

See more: murakami-intro-volume-conjecture p.28
See more: murakami-intro-volume-conjecture p.27
See more: murakami-intro-volume-conjecture p.27
Convention: widened: any one-cusped oriented ideal triangulation stands for the octahedral one (five tetrahedra per crossing), with any decoration by `z_k`, `1/z_k`, `z_k/z_l`, the quotient of any two variables, not only of the two at a crossing; any two simple cusp curves generating its homology stand for meridian and longitude. -/
structure GluingData (M : Type*) [TopologicalSpace M] (c : ℕ) where
  /-- The triangulation by truncated tetrahedra. -/
  triangulation : GluedTetrahedra M
  /-- It is oriented and ideal, and the truncation triangles form one torus. -/
  isOneCusped : triangulation.IsOneCusped
  /-- The meridian, by the corners that it cuts off. -/
  meridian : triangulation.CuspLoop
  /-- The longitude, by the corners that it cuts off. -/
  longitude : triangulation.CuspLoop
  /-- The meridian is a simple closed curve, not null-homologous on the torus. -/
  isPeripheralCurve_meridian : meridian.IsPeripheralCurve
  /-- The longitude is a simple closed curve, not null-homologous on the torus. -/
  isPeripheralCurve_longitude : longitude.IsPeripheralCurve
  /-- The meridian and the longitude generate the first homology of the torus. -/
  generates : ∀ φ ∈ triangulation.peripheralCycles, ∃ m n : ℤ,
    φ - (m • meridian.flux + n • longitude.flux) ∈ triangulation.peripheralBoundaries
  /-- The shape parameter of each tetrahedron at values of the variables. -/
  shape : (Fin c → ℂ) → triangulation.Tet → ℂ
  /-- It is one of the variables, the inverse of one, or the quotient of two. -/
  isDecoration : ∀ t, (∃ k, ∀ z, shape z t = z k) ∨ (∃ k, ∀ z, shape z t = (z k)⁻¹) ∨
    ∃ k l, ∀ z, shape z t = z k / z l

namespace GluingData

variable {M : Type*} [TopologicalSpace M] {c : ℕ} (D : GluingData M c)

/-- **Thurston's gluing equations** on the variables `z`: the shapes that the decoration
prescribes avoid `0` and `1`, and around every edge of the triangulation the parameters that the
tetrahedra have at their edges glued there multiply to `1`, their principal logarithms adding up to
`2 π i`; so their arguments, the dihedral angles, add up to `2 π`.

See more: murakami-intro-volume-conjecture p.28
See more: murakami-intro-volume-conjecture p.27
See more: murakami-intro-volume-conjecture p.28
Convention: a tetrahedron counts once for each of its edges glued to the edge; flat and negatively oriented tetrahedra are allowed, positive meaning positive for the numbering of the vertices. -/
def EdgeEquations (z : Fin c → ℂ) : Prop :=
  (∀ t, D.shape z t ≠ 0 ∧ D.shape z t ≠ 1) ∧
    ∀ e, ∏ t, ∏ j, edgeParameters (D.shape z t) j ^ D.triangulation.edgeCount e t j = 1 ∧
      ∑ t, ∑ j, (D.triangulation.edgeCount e t j : ℂ) *
        Complex.log (edgeParameters (D.shape z t) j) = 2 * Real.pi * Complex.I

/-- **Thurston's completeness equations** on the variables `z`: the shapes avoid `0` and `1`, and
along the meridian and along the longitude the product of the parameters of the corners of the
truncation triangles that the curve passes, each to the power `±1` by its side of the curve, is
`1`, so that the similarity structure of the torus has holonomy by translations.

See more: murakami-intro-volume-conjecture p.28
See more: murakami-intro-volume-conjecture p.27
See more: murakami-intro-volume-conjecture p.28
Convention: the product is `CuspLoop.holonomy`; its two values `1` mean a Euclidean torus once the gluing equations hold, the group being stated separately from those. -/
def CuspEquations (z : Fin c → ℂ) : Prop :=
  (∀ t, D.shape z t ≠ 0 ∧ D.shape z t ≠ 1) ∧
    D.meridian.holonomy (D.shape z) = 1 ∧ D.longitude.holonomy (D.shape z) = 1

end GluingData
