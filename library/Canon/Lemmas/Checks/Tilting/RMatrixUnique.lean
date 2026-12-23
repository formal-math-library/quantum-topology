/-
The R-matrix of two modules of the restricted quantum group is the only triangular one.
-/
import Canon.Lemmas.Checks.Tilting.BraidingUnique
import Canon.Lemmas.GarsideBaxter.Loop.TensorDetect

/-!
# The R-matrix is characterised by its triangular form

The product formula of the R-matrix is written along a reduced word of the longest element of the
Weyl group.  For finite-dimensional modules of type 1 of the restricted quantum group its value is
the only element of `End U ⊗ End V` that intertwines the two coproducts and is triangular with
respect to the weights of `U`.
-/

namespace Checks.BraidingUnique

open QuantumGroup TensorProduct FurtherTheory.TiltingRibbon
open QuantumGroup.RestrictedUq hiding tensorRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {s : kˣ}
  {U V : Type*} [AddCommGroup U] [Module k U] [Module.Finite k U] [AddCommGroup V] [Module k V]
  [Module.Finite k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}

/-- **The R-matrix is characterised by its triangular form.**  Along every reduced word of the
longest element it is the only `R = ∑ α ⊗ β` in `End U ⊗ End V` for which `u ⊗ v ↦ ∑ β v ⊗ α u` is a
homomorphism of modules and which sends `u ⊗ v`, for `u` of weight `a` and `v` of weight `b`, to
`q ^ (a, b) u ⊗ v` up to tensors whose first factor has a weight above `a`. -/
theorem eq_rMatrix_iff (hC : C.IsFiniteType) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) {w : List I}
    (hw : C.IsLongestWord w) {R : Module.End k U ⊗[k] Module.End k V} :
    R = rMatrix C s ρ σ w ↔
      Hopf.IsRepHom (tensorRep hC ρ σ) (tensorRep hC σ ρ) ((TensorProduct.comm k U V).toLinearMap ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k) R) ∧
      ∀ a b, ∀ u ∈ weightSpace ρ a, ∀ v ∈ weightSpace σ b,
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k) R (u ⊗ₜ[k] v) -
          ((s ^ C.scaledWeightForm a b : kˣ) : k) • (u ⊗ₜ[k] v) ∈ higherPart ρ V a := by
  constructor
  · rintro rfl
    refine ⟨isRepHom_braiding C hC s hρ hσ hw, fun a b u hu v hv => ?_⟩
    rw [rMatrix_eq_rMatrixAlong s ρ σ hw]
    exact BraidElements.rMatrixAlong_apply_sub_mem hC hρ hσ hw.1 hu hv
  · rintro ⟨h1, h2⟩
    have h := eq_braiding hC hρ hσ hw h1 fun a b u hu v hv =>
      ⟨_, h2 a b u hu v hv, by simp⟩
    refine GarsideBaxter.endTensorEndAlgHom_injective (LinearMap.ext fun x => ?_)
    exact (TensorProduct.comm k U V).injective (LinearMap.congr_fun h x)

end Checks.BraidingUnique
