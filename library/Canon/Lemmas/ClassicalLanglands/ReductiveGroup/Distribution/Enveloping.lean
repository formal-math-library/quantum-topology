/-
The enveloping algebra of the Lie algebra of an affine group scheme, as distributions at the unit.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Translation
import Mathlib.Algebra.Lie.UniversalEnveloping

/-!
# The enveloping algebra as distributions at the unit

The Lie algebra of `Spec H` is a Lie subalgebra of the convolution algebra of linear forms, so
the universal enveloping algebra maps to that algebra: an element acts on a function by
differentiating it at the unit.

## Main results

* `HopfAlgebra.distribution`: the map `U(Lie G) → H^*`.
* `HopfAlgebra.distribution_ι`, `HopfAlgebra.distribution_mul_apply`.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The inclusion of the Lie algebra in the convolution algebra, a map of Lie algebras. -/
def PointDerivation.toConvLieHom : PointDerivation k H →ₗ⁅k⁆ WithConv (H →ₗ[k] k) :=
  (pointDerivationSubalgebra k H).incl

/-- The value of the inclusion. -/
theorem PointDerivation.toConvLieHom_apply (ξ : PointDerivation k H) :
    PointDerivation.toConvLieHom k H ξ = toConv (PointDerivation.toForm k H ξ) :=
  rfl

/-- An element of the enveloping algebra of the Lie algebra as a linear form on the functions:
the iterated derivative at the unit. -/
def distribution :
    UniversalEnvelopingAlgebra k (PointDerivation k H) →ₐ[k] WithConv (H →ₗ[k] k) :=
  UniversalEnvelopingAlgebra.lift k (PointDerivation.toConvLieHom k H)

variable {k H}

/-- On the Lie algebra the distribution is the point derivation. -/
theorem distribution_ι (ξ : PointDerivation k H) :
    distribution k H (UniversalEnvelopingAlgebra.ι k ξ) =
      toConv (PointDerivation.toForm k H ξ) :=
  UniversalEnvelopingAlgebra.lift_ι_apply k (PointDerivation.toConvLieHom k H) ξ

/-- The distribution of a product, at a function, is that of the first factor at the translate
by the second. -/
theorem distribution_mul_apply [Module.Projective k H]
    (u v : UniversalEnvelopingAlgebra k (PointDerivation k H)) (f : H) :
    (distribution k H (u * v)).ofConv f =
      (distribution k H u).ofConv (formTranslate k H (distribution k H v) f) := by
  rw [map_mul, apply_formTranslate]

/-- The distribution of `1` is the evaluation at the unit. -/
theorem distribution_one_apply (f : H) :
    (distribution k H 1).ofConv f = counit (R := k) f := by
  rw [map_one, LinearMap.convOne_def]
  rfl

end HopfAlgebra
