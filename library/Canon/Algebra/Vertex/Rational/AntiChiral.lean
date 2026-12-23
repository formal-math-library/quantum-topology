import Canon.Algebra.Vertex.Rational


open VertexOperator

namespace ChiralAlgebra

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

structure Iso (A : ChiralAlgebra V) (B : ChiralAlgebra W) extends V ≃ₗ[ℂ] W where
  map_vacuum : toLinearEquiv A.vacuum = B.vacuum
  map_conformalVector : toLinearEquiv A.conformalVector = B.conformalVector
  map_ncoeff : ∀ (a b : V) (n : ℤ),
    toLinearEquiv (ncoeff (A.field a) n b) =
      ncoeff (B.field (toLinearEquiv a)) n (toLinearEquiv b)

namespace Iso

variable {A : ChiralAlgebra V} {B : ChiralAlgebra W}

theorem centralCharge_eq (e : Iso A B) : A.centralCharge = B.centralCharge := by
  have h := e.map_ncoeff A.conformalVector A.conformalVector 3
  rw [A.ncoeff_three_conformalVector, map_smul, e.map_vacuum, e.map_conformalVector,
    B.ncoeff_three_conformalVector] at h
  have h2 : A.centralCharge / 2 = B.centralCharge / 2 :=
    smul_left_injective ℂ B.vacuum_ne_zero h
  linear_combination 2 * h2

theorem map_ncoeff_conformalVector_one (e : Iso A B) (a : V) :
    e.toLinearEquiv (ncoeff (A.field A.conformalVector) 1 a) =
      ncoeff (B.field B.conformalVector) 1 (e.toLinearEquiv a) := by
  rw [e.map_ncoeff, e.map_conformalVector]

theorem apply_mem_eigenspace_iff (e : Iso A B) (a : V) (μ : ℂ) :
    e.toLinearEquiv a ∈ Module.End.eigenspace (ncoeff (B.field B.conformalVector) 1) μ ↔
      a ∈ Module.End.eigenspace (ncoeff (A.field A.conformalVector) 1) μ := by
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    ← e.map_ncoeff_conformalVector_one, ← map_smul]
  exact e.toLinearEquiv.injective.eq_iff

end Iso

end ChiralAlgebra

namespace CFT

structure ChiralSymmetry (V Vbar : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup Vbar]
    [Module ℂ Vbar] where
  chiral : ChiralAlgebra V
  antiChiral : ChiralAlgebra Vbar
  centralCharge_eq : chiral.centralCharge = antiChiral.centralCharge

namespace ChiralSymmetry

variable {V Vbar : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Vbar] [Module ℂ Vbar]

def IsLeftRightIsomorphic (S : ChiralSymmetry V Vbar) : Prop :=
  Nonempty (ChiralAlgebra.Iso S.chiral S.antiChiral)

end ChiralSymmetry

end CFT
