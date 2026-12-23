/-
The ground space of the Levin–Wen Hamiltonian is not zero.
-/
import Canon.LatticeConjectures.LevinWen.Witnesses.GroundState

/-!
# The Levin–Wen Hamiltonian has a ground space

On a trivalent map the Hamiltonian of every fusion theory is self-adjoint, so its ground space is
the eigenspace of its least eigenvalue, and the projection onto it is the product of all terms,
which is not zero.

## Main results

* `FusionTheory.isSelfAdjoint_and_groundSpace_levinWenHamiltonian_ne_bot`: self-adjointness, and
  the ground space is not zero.
-/

namespace FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

open LatticeConjectures in
/-- On a trivalent map with a branching the Levin–Wen Hamiltonian of every fusion theory is
self-adjoint and its ground space is not zero. -/
theorem isSelfAdjoint_and_groundSpace_levinWenHamiltonian_ne_bot (T : FusionTheory M)
    {Γ : CombinatorialMapB D V E F} (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) :
    IsSelfAdjoint (T.levinWenHamiltonian Γ b) ∧
      Quantum.groundSpace (T.levinWenHamiltonian Γ b) ≠ ⊥ := by
  refine ⟨LevinWenNet.isSelfAdjoint_levinWenHamiltonian hΓ b, fun h => ?_⟩
  refine LevinWen.prod_vertexProj_mul_prod_plaquetteOp_ne_zero T hΓ b (Finset.univ : Finset V).toList
    (Finset.nodup_toList _)
    (fun q => Finset.mem_toList.2 (Finset.mem_univ q)) ?_
  rw [← LevinWen.termProduct, ← LevinWen.starProjection_groundSpace b hΓ, h,
    Submodule.starProjection_bot]

end FusionTheory
