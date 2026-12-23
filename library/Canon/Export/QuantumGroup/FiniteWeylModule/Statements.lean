/-
Weyl modules of quantum groups of finite type.
-/
import Canon.Tilting.WeylModule
import Canon.RootSystem.Alcove

/-!
# Weyl modules of finite-type quantum groups are finite-dimensional
-/

namespace Export

open QuantumGroup

/-- For a Cartan datum `C` of finite type, a field `k`, an invertible parameter `ζ` of `k` and a
dominant integral weight `x`, the Weyl module of highest weight `x` of the quantum group at `ζ`,
the specialisation at `ζ` of the integral form of the simple module of highest weight `x` of the
generic quantum group, is finite-dimensional over `k`.

Catalogue: qt-thm-w-export-finitedimensional-weylmodule
Convention: the parameter is invertible, as specialisation from Laurent polynomials requires; a weight is the vector of its coordinates in the fundamental weights, and the quantum group has the root lattice as its torus. -/
theorem finiteDimensional_weylModule {I : Type*} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (k : Type*) [Field k] (ζ : kˣ) (x : I → ℤ) (hx : C.IsDominant x) :
    FiniteDimensional k (Tilting.WeylModule C k ζ x) :=
  sorry

end Export
