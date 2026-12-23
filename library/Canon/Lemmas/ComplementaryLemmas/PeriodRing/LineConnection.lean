import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Derivation.Basic

/-!
# Connections on the trivial line bundle

For a derivation `d : A → Ω` and a differential form `ω` there is the connection `f ↦ d f + f ω` on the
free module of rank one. For `ω = 0` it is the trivial connection.
-/

open TensorProduct

namespace ComplementaryLemmas

variable {W A Ω : Type*} [CommRing W] [CommRing A] [Algebra W A] [AddCommGroup Ω] [Module A Ω]
  [Module W Ω]

/-- The connection `f ↦ d f + f ω` on the free module of rank one, for a differential form `ω`. -/
def lineConnection (d : Derivation W A Ω) (ω : Ω) : A →+ Ω ⊗[A] A :=
  AddMonoidHom.mk' (fun f => (d f + f • ω) ⊗ₜ (1 : A)) fun f g => by
    rw [map_add, add_smul, add_add_add_comm, add_tmul]

theorem lineConnection_leibniz (d : Derivation W A Ω) (ω : Ω) (a f : A) :
    lineConnection d ω (a • f) = a • lineConnection d ω f + d a ⊗ₜ f := by
  have h : d a ⊗ₜ[A] f = (f • d a) ⊗ₜ[A] (1 : A) := by rw [smul_tmul, smul_eq_mul, mul_one]
  simp only [lineConnection, AddMonoidHom.mk'_apply, smul_eq_mul, Derivation.leibniz]
  rw [h, smul_tmul', ← add_tmul, smul_add, mul_smul]
  congr 1
  abel

end ComplementaryLemmas
