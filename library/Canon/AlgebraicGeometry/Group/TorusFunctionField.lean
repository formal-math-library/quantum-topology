import Canon.AlgebraicGeometry.Group.LatticeTorus
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Rational functions on the torus of a lattice

The torus `X_Λ` of a lattice `Λ` is an integral scheme, the spectrum of the domain `ℤ[Λ]`, and
has a field of rational functions. The elements of `ℤ[Λ]`, the regular functions on the torus,
are rational functions.

## Main definitions

* `AlgebraicGeometry.torusOfLattice.toFunctionField`: the map from the ring `ℤ[Λ]` of regular
  functions on the torus to its field of rational functions.
* `AlgebraicGeometry.torusOfLattice.coordinateAlong`: the rational function given by a rational
  map to the multiplicative group.
-/

namespace AlgebraicGeometry.torusOfLattice

variable (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ]

/-- The group algebra `ℤ[Λ]` of a free abelian group `Λ` is a domain. -/
theorem isDomain_functions : IsDomain (AddMonoidAlgebra ℤ Λ) :=
  haveI : UniqueSums Λ :=
    .of_injective_addHom ⟨Module.Free.chooseBasis ℤ Λ |>.repr, map_add _⟩
      (Module.Free.chooseBasis ℤ Λ).repr.injective inferInstance
  NoZeroDivisors.to_isDomain _

/-- The torus of a free abelian group is an integral scheme. -/
instance isIntegral_left : IsIntegral (torusOfLattice Λ).X.left :=
  haveI := isDomain_functions Λ
  inferInstanceAs (IsIntegral (Spec (CommRingCat.of (AddMonoidAlgebra ℤ Λ))))

/-- The regular functions on the torus `X_Λ`, the elements of `ℤ[Λ]`, as rational functions:
the map from the ring `ℤ[Λ]` to the field of rational functions of the torus, the local ring at
the generic point. The basis element of `v ∈ Λ` goes to the character `X_v` seen as a rational
function. -/
noncomputable def toFunctionField :
    AddMonoidAlgebra ℤ Λ →+* (torusOfLattice Λ).X.left.functionField :=
  haveI := isDomain_functions Λ
  @algebraMap (CommRingCat.of (AddMonoidAlgebra ℤ Λ))
    (Spec (CommRingCat.of (AddMonoidAlgebra ℤ Λ))).functionField _ _
    (instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (AddMonoidAlgebra ℤ Λ)))

/-- The rational function on an irreducible scheme `X` given by a rational map `g` from `X` to
the multiplicative group: the pullback by `g` of the coordinate function of the multiplicative
group, which is the coordinate of the value of `g` at the generic point of `X`. -/
noncomputable def coordinateAlong {X : Scheme.{0}} [IrreducibleSpace X]
    (g : X ⤏ (torusOfLattice ℤ).X.left) : X.functionField :=
  (Spec.preimage (R := CommRingCat.of (AddMonoidAlgebra ℤ ℤ)) (S := X.functionField)
    g.fromFunctionField).hom (AddMonoidAlgebra.single 1 1)

end AlgebraicGeometry.torusOfLattice
