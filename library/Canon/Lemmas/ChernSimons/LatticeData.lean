/-
The lattice of the three-torus as a Lie group.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.FlatTorusBundle
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# The lattice `ℤ³`

The lattice of the three-torus is a discrete Lie group.

## Main definitions

* `ChernSimons.ThreeLattice.Lattice`: the lattice.
* `ChernSimons.ThreeLattice.vec`: the vector of an element.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.ThreeLattice

/-- The lattice of the three-torus, written multiplicatively. -/
abbrev Lattice : Type := Multiplicative (FlatTorus.projHom 3).ker

/-- Space, as the total space of the covering of the three-torus. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The lattice is discrete. -/
instance : DiscreteTopology Lattice := FlatTorus.discreteTopology_ker_projHom 3

/-- The charts of the lattice. -/
@[instance_reducible]
def charts : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Lattice := ChartedSpace.ofDiscreteTopology

attribute [local instance] charts

/-- The lattice is a Lie group. -/
theorem lieGroup : LieGroup (𝓡 0) ∞ Lattice :=
  have := IsManifold.of_discreteTopology (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)) ∞ (M := Lattice)
  { contMDiff_mul := contMDiff_of_discreteTopology
    contMDiff_inv := contMDiff_of_discreteTopology }

attribute [local instance] lieGroup

/-- The vector of an element of the lattice. -/
def vec (g : Lattice) : Space := ((Multiplicative.toAdd g : (FlatTorus.projHom 3).ker) : Space)

/-- The vector of a product is the sum. -/
theorem vec_mul (g h : Lattice) : vec (g * h) = vec g + vec h := rfl

/-- The vector of an inverse is the negative. -/
theorem vec_inv (g : Lattice) : vec g⁻¹ = -vec g := rfl

end ChernSimons.ThreeLattice
