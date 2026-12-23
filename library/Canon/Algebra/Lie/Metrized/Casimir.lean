import Canon.Algebra.Lie.Metrized.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Equiv.Fin.Basic


open Module TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

variable {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

noncomputable def structureConstants (b : Basis ι R L) (i j k : ι) : R :=
  b.repr ⁅b i, b j⁆ k

end LieAlgebra

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

noncomputable def casimirTensor (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) : V ⊗[K] V :=
  ∑ i, finBasis K V i ⊗ₜ B.dualBasis hB (finBasis K V) i

end LinearMap.BilinForm

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

noncomputable def structureTensor (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) :
    L ⊗[K] L ⊗[K] L :=
  let c := TensorProduct.comm K L L (B.casimirTensor hB)
  TensorProduct.map LinearMap.id (TensorProduct.lift (ad K L).toLinearMap)
    (TensorProduct.tensorTensorTensorComm K L L L L (c ⊗ₜ c))

end LieAlgebra

namespace LieModule

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
variable (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
variable (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

noncomputable def casimirElement : Module.End K M :=
  TensorProduct.lift ((LinearMap.mul K (Module.End K M)).compl₁₂ (toEnd K L M).toLinearMap
    (toEnd K L M).toLinearMap) (B.casimirTensor hB)

/-- The **Casimir number** of a finite-dimensional representation `M`: the *trace* of its Casimir
element, as Chmutov, Duzhin and Mostovoy define it in the appendix of their book (p. 467).

It is not the scalar by which the Casimir element acts on an irreducible module.  Many authors call
that scalar the Casimir number, and so do the examples of the same book.  The scalar is this number
divided by the dimension of `M` (`ComplementaryLemmas.CasimirNumber.casimirElement_eq_smul`); for the
irreducible module of a given highest weight it is `Published2.CasimirNumber.casimirNumber`. -/
@[nolint unusedArguments]
noncomputable def casimirNumber [Module.Finite K M] : K :=
  LinearMap.trace K M (casimirElement B hB M)

end LieModule

namespace TensorPower

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

noncomputable def splitFactor {n : ℕ} (i : Fin (n + 1)) : ⨂[R]^(n + 1) M ≃ₗ[R] ⨂[R]^n M ⊗[R] M :=
  (PiTensorProduct.reindex R (fun _ => M)
      ((finSuccEquiv' i).trans (Equiv.optionEquivSumPUnit.{0} (Fin n)))).trans <|
    (PiTensorProduct.tmulEquiv R M).symm.trans <|
      TensorProduct.congr (LinearEquiv.refl R _) (PiTensorProduct.subsingletonEquiv PUnit.unit)

end TensorPower

abbrev MixedTensor (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V] (p q : ℕ) :
    Type _ :=
  ⨂[R]^p V ⊗[R] ⨂[R]^q (Module.Dual R V)

namespace MixedTensor

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

def rank {p q : ℕ} (_t : MixedTensor R V p q) : ℕ :=
  p + q

noncomputable def contract {p q : ℕ} (i : Fin (p + 1)) (j : Fin (q + 1)) :
    MixedTensor R V (p + 1) (q + 1) →ₗ[R] MixedTensor R V p q :=
  (TensorProduct.rid R (MixedTensor R V p q)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (contractRight R V) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R _ _ _ _).toLinearMap ∘ₗ
    TensorProduct.map (TensorPower.splitFactor R V i).toLinearMap
      (TensorPower.splitFactor R (Module.Dual R V) j).toLinearMap

end MixedTensor
