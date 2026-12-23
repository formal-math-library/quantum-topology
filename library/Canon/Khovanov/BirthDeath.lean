/-
The chain maps of the birth and of the death of a circle on the Khovanov chains.
-/
import Canon.Khovanov.CircleTensor
import Canon.Khovanov.Frobenius
import Canon.Lemmas.Khovanov.KinkDecomposition

/-!
# Birth and death of a circle in the Khovanov complex

A link cobordism is presented by a list of diagrams in which consecutive diagrams differ by a
Reidemeister move or by one of the moves of Morse theory.  Two of these are the birth of a
circle, which adds a circle without crossings away from the rest of the diagram, and the death
of a circle, which deletes one.  The chains of the larger diagram are the chains of the smaller
one tensor the algebra `A = R[ε]` of the circle (`KhovanovB.circleTensor`), and the two moves act
on this tensor factor by the unit and by the counit of `A`.

## Main definitions

* `KhovanovB.birthMap R D`: the map `y ↦ y ⊗ 1` from the chains of `D` to the chains of
  `D.addLoop`.
* `KhovanovB.deathMap R D`: the map `y ⊗ a ↦ ε(a) y` from the chains of `D.addLoop` to the chains
  of `D`.
-/

namespace KhovanovB

open Diagram TensorProduct

variable (R : Type*) [CommRing R] (D : PD)

/-- The chain map of the birth move.  The move adds to the diagram `D` one circle without
crossings, disjoint from `D`; the chains of the new diagram `D.addLoop` are the chains of `D`
tensor the algebra `A` of the new circle (`KhovanovB.circleTensor`, with `A` the dual numbers
`R[ε]`), and the map sends a chain `y` of `D` to `y ⊗ ι(1)`, for the unit `ι : R → A`: it is
the identity of the chains of `D` tensor `ι`, after the identification of the chains of `D` with
their tensor product with `R`.

See more: standard textbooks
Convention: diagrams are given by their codes; the complex is taken before the shifts by the numbers of positive and negative crossings, which the move keeps, so no orientation enters; the new circle is the last component without crossings. -/
noncomputable def birthMap : (EnhancedState D → R) →ₗ[R] (EnhancedState D.addLoop → R) :=
  circleTensor R D ∘ₗ
    LinearMap.lTensor (EnhancedState D → R) (Algebra.linearMap R (DualNumber R)) ∘ₗ
      (TensorProduct.rid R (EnhancedState D → R)).symm.toLinearMap

/-- The chains of the diagram with a circle added as the tensor product of the chains of the
diagram with the algebra of the added circle: the map `KhovanovB.circleTensor` as a linear
equivalence. -/
noncomputable def circleTensorEquiv :
    (EnhancedState D → R) ⊗[R] DualNumber R ≃ₗ[R] (EnhancedState D.addLoop → R) :=
  LinearEquiv.ofBijective (circleTensor R D) (circleTensor_bijective R D)

/-- The chain map of the death move.  The move deletes from the diagram `D.addLoop` its added
circle, a circle without crossings disjoint from the rest, and leaves `D`; the chains of
`D.addLoop` are the chains of `D` tensor the algebra `A` of that circle
(`KhovanovB.circleTensor`, with `A` the dual numbers `R[ε]`), and the map applies the counit
`ε : A → R` (`KhovanovB.counit`) to this tensor factor: `y ⊗ a` is sent to `ε(a) y`.

See more: standard textbooks
Convention: diagrams are given by their codes; the complex is taken before the shifts by the numbers of positive and negative crossings, which the move keeps, so no orientation enters; the deleted circle is the last component without crossings of the larger diagram. -/
noncomputable def deathMap : (EnhancedState D.addLoop → R) →ₗ[R] (EnhancedState D → R) :=
  (TensorProduct.rid R (EnhancedState D → R)).toLinearMap ∘ₗ
    LinearMap.lTensor (EnhancedState D → R) (counit R) ∘ₗ
      (circleTensorEquiv R D).symm.toLinearMap

end KhovanovB
