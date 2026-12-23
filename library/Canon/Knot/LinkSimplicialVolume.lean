/-
The simplicial volume (Gromov norm) of a link in the 3-sphere.
-/
import Canon.Hyperbolic.IdealTetrahedron
import Canon.Knot.JSJDecomposition
import Canon.Manifold3.GeometricVolume

/-!
# The simplicial volume of a link

The simplicial volume, or Gromov norm, of a link of the 3-sphere is read off the torus
decompositions of the complements of its split components: the hyperbolic volumes of the
hyperbolic pieces are added up and the sum is divided by the volume `v₃` of the regular ideal
tetrahedron.

## Main definition

* `Knot.Link.simplicialVolume L`: the simplicial volume `‖L‖` of the link `L`, a real number.
  The sum of the hyperbolic volumes of the hyperbolic pieces of the torus decomposition of a
  complement is `Manifold3.jsjVolume`.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Link

/-- The **simplicial volume**, or **Gromov norm**, `‖L‖` of the link `L` of the 3-sphere, a real
number.

The split components of `L` are its maximal non-split sublinks, given by the sets `s` of their
components; a non-split link has one, itself. For each split component `s` take the complement
of that sublink in the sphere, the open 3-manifold `S³ ∖ ⋃ i ∈ s, L i`, and its torus
decomposition: the family of Jaco-Shalen-Johannson tori cuts it into pieces each of which is
Seifert fibred or hyperbolic, that is, carries a complete hyperbolic structure of finite volume.
The number `Manifold3.jsjVolume` of that complement is the sum of the hyperbolic volumes of the
hyperbolic pieces, taken as the least such sum over the minimal families of tori; the sums are
equal when the family is unique up to a homeomorphism of the complement.
The simplicial volume of `L` is the sum of these numbers over the split components of `L`,
divided by the volume `v₃` of the regular ideal tetrahedron of hyperbolic 3-space. It is `0`
when no piece is hyperbolic.

See more: murakami-murakami-colored-jones-volume p.15
See more: detcherry-kalfagianni-gromov-norm p.5
Convention: the complement of a split component is the open one, the sphere without that sublink; `Manifold3.jsjVolume` is an extended real read as a real number, so a complement without torus decomposition would count `0` (there is none for a non-split sublink, by geometrization).
-/
noncomputable def simplicialVolume {n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : ℝ :=
  (∑ᶠ (s : Set (Fin n)) (_ : L.IsSplitComponent s),
    (Manifold3.jsjVolume ↥(⋃ i ∈ s, Set.range (L i))ᶜ).toReal) / Hyperbolic.v3

end Link

end Knot
