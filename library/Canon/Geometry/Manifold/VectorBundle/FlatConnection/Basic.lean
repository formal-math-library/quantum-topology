import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Kaehler.Basic

open scoped TensorProduct

variable (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

structure Connection [IsScalarTower R A M] where
  toLinearMap : M →ₗ[R] Ω[A⁄R] ⊗[A] M
  leibniz : ∀ (a : A) (m : M),
    toLinearMap (a • m) = a • toLinearMap m + KaehlerDifferential.D R A a ⊗ₜ[A] m

structure LambdaConnection [IsScalarTower R A M] (t : R) where
  toLinearMap : M →ₗ[R] Ω[A⁄R] ⊗[A] M
  leibniz : ∀ (a : A) (m : M),
    toLinearMap (a • m) = a • toLinearMap m + t • KaehlerDifferential.D R A a ⊗ₜ[A] m

structure KoszulConnection where
  toLinearMap : Derivation R A A →ₗ[A] Module.End R M
  leibniz : ∀ (ξ : Derivation R A A) (a : A) (m : M),
    toLinearMap ξ (a • m) = a • toLinearMap ξ m + ξ a • m

variable {R A M}

def KoszulConnection.IsFlat (K : KoszulConnection R A M) : Prop :=
  ∀ ξ η : Derivation R A A,
    ⁅K.toLinearMap ξ, K.toLinearMap η⁆ = K.toLinearMap ⁅ξ, η⁆

variable (R A M) in
structure FlatKoszulConnection extends KoszulConnection R A M where
  isFlat : toKoszulConnection.IsFlat

variable (M) in
noncomputable def Derivation.contractKaehler (ξ : Derivation R A A) :
    Ω[A⁄R] ⊗[A] M →ₗ[A] M :=
  (TensorProduct.lid A M).toLinearMap ∘ₗ
    LinearMap.rTensor M ((KaehlerDifferential.linearMapEquivDerivation R A).symm ξ)

namespace Connection

variable (c : Connection R A M)

noncomputable def covariantDerivative (ξ : Derivation R A A) : Module.End R M :=
  (ξ.contractKaehler M).restrictScalars R ∘ₗ c.toLinearMap

noncomputable def curvature (ξ η : Derivation R A A) : Module.End R M :=
  ⁅c.covariantDerivative ξ, c.covariantDerivative η⁆ - c.covariantDerivative ⁅ξ, η⁆

def IsIntegrable : Prop :=
  ∀ ξ η : Derivation R A A, c.curvature ξ η = 0

end Connection

variable (R A M) in
structure VectorBundleConnection extends Connection R A M where
  finite : Module.Finite A M
  projective : Module.Projective A M

variable (R A M) in
structure IntegrableConnection [Module.Finite A M] [Module.Projective A M]
    extends Connection R A M where
  isIntegrable : toConnection.IsIntegrable

namespace LambdaConnection

variable {t : R} (c : LambdaConnection R A M t)

noncomputable def covariantDerivative (ξ : Derivation R A A) : Module.End R M :=
  (ξ.contractKaehler M).restrictScalars R ∘ₗ c.toLinearMap

noncomputable def curvature (ξ η : Derivation R A A) : Module.End R M :=
  ⁅c.covariantDerivative ξ, c.covariantDerivative η⁆ -
    t • c.covariantDerivative ⁅ξ, η⁆

def IsIntegrable : Prop :=
  ∀ ξ η : Derivation R A A, c.curvature ξ η = 0

end LambdaConnection

variable (R A M) in
structure IntegrableLambdaConnection (t : R) extends LambdaConnection R A M t where
  isIntegrable : toLambdaConnection.IsIntegrable

structure AtiyahSplitting {L : Type*} [AddCommGroup L] [Module A L]
    (σ : L →ₗ[A] Derivation R A A) (z : R) where
  toLinearMap : Derivation R A A →ₗ[A] L
  anchor_apply : ∀ ξ : Derivation R A A, σ (toLinearMap ξ) = z • ξ
