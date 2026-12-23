/-
The nonsymmetric module as a tensor product over the symmetric part.
-/
import Canon.DAHA.RankOne.InducedModule.Basic
import Canon.Lemmas.DAHA.RankOne.Retraction

/-!
# The nonsymmetric module as a tensor product

The nonsymmetric module is presented by the crossed product. Its elements are also the sums of
`a ⊗ m` with `a` in the quantum torus, and their relations are those of the tensor product of
`A_q` and `M` over the symmetric part `A_q^{ℤ/2}`, as the sum of the two coefficients of the
crossed product respects the relations.

## Main result

* `FurtherNotions.NonsymmetricModule.exists_tensorProduct`
-/

open Skein DAHA.RankOne
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.NonsymmetricModule

variable {R : Type*} [CommRing R] {q : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]
  (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M)

/-- The nonsymmetric module is the quotient of `A_q ⊗ M` by the relations `a w ⊗ m = a ⊗ w m` for
symmetric `w`, so it is the tensor product over the symmetric part. -/
theorem exists_tensorProduct :
    ∃ g : QuantumTorus R q detForm ⊗[R] M →ₗ[R] InducedModule ρ,
      (∀ a m, g (a ⊗ₜ m) = ofTorus q a • toInducedModule ρ m) ∧ Function.Surjective g ∧
        LinearMap.ker g = Submodule.span R
          {x | ∃ (a : QuantumTorus R q detForm) (w : QuantumTorus.symmetricSubalgebra q detForm)
            (m : M), x = (a * w) ⊗ₜ[R] m - a ⊗ₜ[R] ρ w m} := by
  set B := Submodule.span R
    {x | ∃ (a : QuantumTorus R q detForm) (w : QuantumTorus.symmetricSubalgebra q detForm)
      (m : M), x = (a * w) ⊗ₜ[R] m - a ⊗ₜ[R] ρ w m}
  obtain ⟨cs, hcs, hcsw, hcss⟩ := exists_coefficientSum (R := R) (q := q)
  let i := (ofTorus q).toLinearMap.rTensor M
  let g : QuantumTorus R q detForm ⊗[R] M →ₗ[R] InducedModule ρ :=
    (inducedRelations ρ).mkQ.restrictScalars R ∘ₗ i
  have hg : ∀ a m, g (a ⊗ₜ m) = ofTorus q a • toInducedModule ρ m := fun a m =>
    (smul_toInducedModule ρ _ m).symm
  let p := B.mkQ ∘ₗ cs.rTensor M
  have hp : ∀ x ∈ inducedRelations ρ, ∀ c : CrossedProduct R q, p (c • x) = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro c
      rcases hx with ⟨b, w, m, rfl⟩ | ⟨b, m, rfl⟩ <;>
        rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
          smul_eq_mul, ← mul_assoc]
      · refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨cs (c * b), w, m, ?_⟩)
        rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hcsw]
      · rw [map_sub, sub_eq_zero]
        exact congrArg (fun u => B.mkQ (u ⊗ₜ m)) (hcss _)
    | zero => simp
    | add x y _ _ hx hy => intro c; rw [smul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx => intro c; rw [smul_smul, hx]
  refine ⟨g, hg, fun y => ?_, le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)⟩
  · obtain ⟨y, rfl⟩ := (inducedRelations ρ).mkQ_surjective y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      exact ⟨u + v, by rw [map_add, map_add, hu, hv]⟩
    | tmul b m =>
      rw [← smul_toInducedModule]
      induction b using SkewMonoidAlgebra.induction_on with
      | zero => exact ⟨0, by rw [map_zero, zero_smul]⟩
      | add a b ha hb =>
        obtain ⟨u, hu⟩ := ha
        obtain ⟨v, hv⟩ := hb
        exact ⟨u + v, by rw [map_add, add_smul, hu, hv]⟩
      | single x u =>
        refine ⟨u ⊗ₜ m, (hg u m).trans ?_⟩
        rcases ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x.toAdd) with h | h
        · obtain rfl : x = 1 := h
          rfl
        · obtain rfl : x = Multiplicative.ofAdd 1 := h
          conv_lhs => rw [← s_smul_toInducedModule ρ m, ← mul_smul]
          congr 1
          rw [ofTorus_apply, s, SkewMonoidAlgebra.single_mul_single, one_mul, one_smul, mul_one]
  · have h := hp (i x) ((Submodule.Quotient.mk_eq_zero _).1 hx) 1
    have hi : cs.rTensor M (i x) = x := by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        show cs ∘ₗ (ofTorus q).toLinearMap = LinearMap.id from LinearMap.ext hcs,
        LinearMap.rTensor_id, LinearMap.id_apply]
    rw [one_smul] at h
    exact (Submodule.Quotient.mk_eq_zero _).1 (hi ▸ h)
  · rintro _ ⟨a, w, m, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hg, hg, toInducedModule_action, map_mul,
      mul_smul, sub_self]

end FurtherNotions.NonsymmetricModule

end
