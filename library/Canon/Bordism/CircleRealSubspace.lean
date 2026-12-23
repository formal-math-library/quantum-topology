/-
The real subspace of the Hilbert space of the circle of a unitary surface theory.
-/
import Canon.Bordism.CircleHilbertSpace

/-!
# The real subspace of the Hilbert space of the circle

The Hilbert space `H` of the circle of a unitary topological quantum field theory in two
dimensions carries a conjugate-linear involution `x ↦ x*`.  Its fixed vectors form a real
subspace `H_R`, and `H` is the direct sum of `H_R` and `i H_R`.

## Main definition

* `BordismB.UnitarySurfaceTheory.realSubspace T`: the subspace `H_R` of `T`.
-/

noncomputable section

namespace BordismB

namespace UnitarySurfaceTheory

/-- The **real subspace** `H_R` of the Hilbert space `H` of the circle of a unitary topological
quantum field theory `T` in two dimensions: the vectors fixed by the conjugate-linear involution
`x ↦ x*` of `circleSpace T`, a subspace over the real numbers.

See more: durhuus-jonsson-unitary-2d-tft p.6
See more: durhuus-jonsson-unitary-2d-tft p.5 -/
def realSubspace (T : UnitarySurfaceTheory) : Submodule ℝ (T.H circle) where
  carrier := {x | T.circleSpace.1.2.2 x = x}
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, map_add, hx, hy]
  zero_mem' := map_zero _
  smul_mem' r x hx := by
    rw [Set.mem_ofPred_eq, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smulₛₗ, hx,
      RCLike.conj_ofReal]

end UnitarySurfaceTheory

end BordismB
