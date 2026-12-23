import Canon.GroupTheory.Coxeter.WeylElement
import Canon.Soergel.RootRealization

/-!
# The Cartan realization of a root datum that is free on its simple roots

For a Kac–Moody root datum on a lattice `X` the Cartan realization lives on `V = k ⊗ Hom(X, ℤ)`,
with the images of the simple roots and coroots.  When the simple roots are a basis of `X`, the
coordinates of `V` in the dual basis identify it with `QuantumGroup.CartanDatum.rootRealization`.
-/

namespace Checks.RootDatumRealization

open Module QuantumGroup
open scoped TensorProduct

variable (k : Type*) [CommRing k] {n : ℕ} (C : CartanDatum (Fin n))

/-- The Cartan realization of a root datum whose simple roots are a basis of its lattice is the
realization of the Cartan datum on `kⁿ`: coordinates carry the coroots to the coroots and the roots
to the roots. -/
theorem exists_equiv_cartanRealization {X : Type*} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (D : KacMoodyRootDatum (Fin n) X) (h : D.cartan = C.cartan)
    (b : Basis (Fin n) ℤ X) (hb : ∀ i, b i = D.root i) :
    ∃ e : (k ⊗[ℤ] Dual ℤ X) ≃ₗ[k] (Fin n → k),
      (∀ i, e ((D.cartanRealization k).coroot i) = (C.rootRealization k).coroot i) ∧
        ∀ j, (C.rootRealization k).root j ∘ₗ e.toLinearMap = (D.cartanRealization k).root j := by
  have he : ∀ (c : k) (f : Dual ℤ X) (j : Fin n),
      (b.dualBasis.baseChange k).equivFun (c ⊗ₜ[ℤ] f) j = (f (D.root j) : k) * c := fun c f j => by
    rw [Basis.equivFun_apply, Basis.baseChange_repr_tmul, Basis.dualBasis_repr, hb, zsmul_eq_mul]
  refine ⟨(b.dualBasis.baseChange k).equivFun, fun i => funext fun j => ?_, fun j => ?_⟩
  · change (b.dualBasis.baseChange k).equivFun ((1 : k) ⊗ₜ[ℤ] D.coroot i) j = (C.cartan i j : k)
    rw [he, D.coroot_root, h, mul_one]
  · refine TensorProduct.AlgebraTensorModule.ext fun c f => ?_
    change (b.dualBasis.baseChange k).equivFun (c ⊗ₜ[ℤ] f) j =
      Dual.baseChange k (Dual.eval ℤ X (D.root j)) (c ⊗ₜ[ℤ] f)
    rw [he, Dual.baseChange_apply_tmul, Dual.eval_apply, zsmul_eq_mul]

/-- Every Cartan datum has such a root datum: the lattice `ℤⁿ`, free on the simple roots. -/
theorem exists_rootDatum :
    ∃ D : KacMoodyRootDatum (Fin n) (Fin n → ℤ), D.cartan = C.cartan ∧
      ∀ i, Pi.basisFun ℤ (Fin n) i = D.root i :=
  have h : ∀ i j, C.cartan i j = 0 → C.cartan j i = 0 := fun i j h0 => by
    have h1 := C.symm i j
    rw [h0, mul_zero, eq_comm, mul_eq_zero] at h1
    exact h1.resolve_left (Int.natCast_ne_zero.2 (C.d_pos j).ne')
  ⟨{ cartan := C.cartan
     root := fun i => Pi.basisFun ℤ (Fin n) i
     coroot := fun i => (Pi.basisFun ℤ (Fin n)).constr ℤ fun j => C.cartan i j
     coroot_root := fun i j => (Pi.basisFun ℤ (Fin n)).constr_basis ℤ _ j
     cartan_isGeneralizedCartan :=
       ⟨C.cartan_diag, C.cartan_nonpos, fun i j => ⟨h i j, h j i⟩⟩ }, rfl, fun _ => rfl⟩

end Checks.RootDatumRealization
