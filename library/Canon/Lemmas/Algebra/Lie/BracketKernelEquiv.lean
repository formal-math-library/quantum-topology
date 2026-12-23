/-
The kernel of the bracket map as the kernel of a map between graded parts.
-/
import Canon.Lemmas.Algebra.Lie.BracketKernel
import Canon.Lemmas.Algebra.Lie.FreeGraded
import Mathlib.RingTheory.Flat.Basic

/-!
# `D_k(H)` is the kernel of `H ⊗ L_k(H) → L_{k+1}(H)`

The bracket `a ⊗ y ↦ ⁅a, y⁆` takes `H ⊗ L_k(H)` to `L_{k+1}(H)`.  Its kernel is `D_k(H)`: the
inclusion of `L_k(H)` in `L(H)` identifies the two.
-/

noncomputable section

open TensorProduct

namespace FreeLieAlgebra

variable (R : Type*) [CommRing R] (X : Type*)

/-- **`D_k(H)` is the kernel of the bracket map `H ⊗ L_k(H) → L_{k+1}(H)`**, `a ⊗ y ↦ ⁅a, y⁆`, by
the inclusion of `L_k(H)` in `L(H)`. -/
theorem exists_ker_equiv_bracketKernelB (k : ℕ) :
    ∃ β : (X →₀ R) ⊗[R] gradedPart R X k →ₗ[R] gradedPart R X (k + 1),
      (∀ a y, (β (a ⊗ₜ y) : FreeLieAlgebra R X) =
        ⁅Finsupp.linearCombination R (of R) a, (y : FreeLieAlgebra R X)⁆) ∧
      ∃ e : LinearMap.ker β ≃ₗ[R] bracketKernelB R X k,
        ∀ t, (e t : (X →₀ R) ⊗[R] FreeLieAlgebra R X) = (gradedPart R X k).subtype.lTensor _ t := by
  have hgen (a : X →₀ R) : generators R X a ∈ gradedPart R X 1 :=
    Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (of_mem_gradedPart_one x)
  let b := bracketMapB R X (gradedPart R X k)
  have hb (t) : b t ∈ gradedPart R X (k + 1) := by
    induction t with
    | zero => exact b.map_zero ▸ Submodule.zero_mem _
    | tmul a y =>
      rw [bracketMap_tmul, add_comm k]
      exact lie_mem_gradedPart (hgen a) y.2
    | add s t hs ht => exact b.map_add s t ▸ Submodule.add_mem _ hs ht
  have hi : Function.Injective ((gradedPart R X k).subtype.lTensor (X →₀ R)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  exact ⟨b.codRestrict _ hb, bracketMap_tmul _, (LinearEquiv.ofEq _ _ (b.ker_codRestrict ..)).trans
    (Submodule.equivMapOfInjective _ hi _), fun _ => rfl⟩

end FreeLieAlgebra

end
