import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Trace.Defs

open Module TensorProduct

namespace Algebra

variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]

noncomputable def regularTrace : A →ₗ[k] k :=
  LinearMap.trace k A ∘ₗ LinearMap.mul k A

noncomputable def centralNormalizedTrace (K A : Type*) [Field K] [Ring A] [Algebra K A] : A →ₗ[K] K :=
  (finrank K A : K)⁻¹ • regularTrace K A

@[simp]
theorem regularTrace_apply (a : A) :
    regularTrace k A a = LinearMap.trace k A (LinearMap.mul k A a) :=
  rfl

@[simp]
theorem regularTrace_eq_trace (S : Type*) [CommRing S] [Algebra k S] :
    regularTrace k S = Algebra.trace k S :=
  rfl

@[simp]
theorem centralNormalizedTrace_apply (K : Type*) [Field K] [Algebra K A] (a : A) :
    centralNormalizedTrace K A a = (finrank K A : K)⁻¹ * regularTrace K A a :=
  rfl

end Algebra

namespace Ring

noncomputable def rankOverCenter (A : Type*) [Ring A] [IsDomain (Subring.center A)] :
    Cardinal :=
  Module.rank (FractionRing (Subring.center A))
    (FractionRing (Subring.center A) ⊗[Subring.center A] A)

end Ring

namespace LinearMap

structure IsSymmetricFrobenius {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (τ : A →ₗ[k] k) : Prop where
  finiteDimensional : FiniteDimensional k A
  map_mul_comm : ∀ a b : A, τ (a * b) = τ (b * a)
  nondegenerate : ∀ a : A, (∀ b : A, τ (a * b) = 0) → a = 0

end LinearMap
