import Canon.CategoryTheory.Monoidal.Multifusion.Sanity

namespace Multifusion.Sanity
open Algebra TensorProduct Polynomial
variable (k : Type) [Field k]

section TrivialCenterEnd

attribute [local instance] TensorProduct.Algebra.module

variable (A : Type*) [Ring A] [Algebra k A]

/-- Scalars from `k` pass through the action `(a ⊗ b) • x = a x b` of `A ⊗ Aᵐᵒᵖ` on `A`.
With the next lemma it serves the `k`-algebra structure on `End_{A ⊗ Aᵐᵒᵖ}(A)`.

See more: Johnson-Freyd, On the classification of topological orders, Definition II.15, pdf p. 10.
Catalogue: qt-def-trivial-centre. -/
theorem isScalarTower_tensorProduct_op : IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) A := ⟨fun r x m => by
  induction x using TensorProduct.induction_on with
  | zero =>
    have h0 : ∀ y : A, (0 : A ⊗[k] Aᵐᵒᵖ) • y = 0 := fun y => zero_smul (A ⊗[k] Aᵐᵒᵖ) y
    rw [smul_zero]
    exact (h0 m).trans ((smul_zero r).symm.trans (congrArg (r • ·) (h0 m).symm))
  | tmul a b =>
    rw [TensorProduct.smul_tmul', TensorProduct.Algebra.smul_def,
      TensorProduct.Algebra.smul_def, smul_assoc]
  | add x y hx hy => rw [smul_add, add_smul, add_smul, hx, hy, smul_add]⟩

/-- The action `(a ⊗ b) • x = a x b` of `A ⊗ Aᵐᵒᵖ` on `A` commutes with scalars from `k`.

See more: Johnson-Freyd, On the classification of topological orders, Definition II.15, pdf p. 10.
Catalogue: qt-def-trivial-centre. -/
theorem smulCommClass_tensorProduct_op : SMulCommClass (A ⊗[k] Aᵐᵒᵖ) k A := ⟨fun x r m => by
  induction x using TensorProduct.induction_on with
  | zero =>
    have h0 : ∀ y : A, (0 : A ⊗[k] Aᵐᵒᵖ) • y = 0 := fun y => zero_smul (A ⊗[k] Aᵐᵒᵖ) y
    exact (h0 _).trans ((smul_zero r).symm.trans (congrArg (r • ·) (h0 m).symm))
  | tmul a b =>
    rw [TensorProduct.Algebra.smul_def, TensorProduct.Algebra.smul_def, smul_comm b r m,
      smul_comm a r]
  | add x y hx hy => rw [add_smul, add_smul, hx, hy, smul_add]⟩

attribute [local instance] isScalarTower_tensorProduct_op smulCommClass_tensorProduct_op

/-- The endomorphisms of `A` as an `A ⊗ Aᵐᵒᵖ`-module (`(a ⊗ b) • x = a x b`) are, as a
`k`-algebra, `Subalgebra.center k A`, by `f ↦ f 1`, with inverse `z ↦ (x ↦ x z)`. Over any
field `k`, `ℂ` among them, these are the endomorphisms of the identity 1-morphism of `A` in
`Mor₁(Vec_k)`, the source's centre.
See more: Johnson-Freyd, On the classification of topological orders, Definition II.15, pdf p. 10.
Catalogue: qt-def-trivial-centre. -/
noncomputable def endTensorProductOpAlgEquivCenter :
    Module.End (A ⊗[k] Aᵐᵒᵖ) A ≃ₐ[k] Subalgebra.center k A :=
  have hs : ∀ a b x : A, (a ⊗ₜ[k] MulOpposite.op b) • x = a * x * b := fun a b x => by
    rw [TensorProduct.Algebra.smul_def, op_smul_eq_mul, smul_eq_mul, mul_assoc]
  have hl : ∀ (f : Module.End (A ⊗[k] Aᵐᵒᵖ) A) (y : A), f y = y * f 1 := fun f y => by
    have := f.map_smul (y ⊗ₜ[k] MulOpposite.op 1) 1
    rwa [hs, hs, mul_one, mul_one, mul_one] at this
  have hr : ∀ (f : Module.End (A ⊗[k] Aᵐᵒᵖ) A) (y : A), f y = f 1 * y := fun f y => by
    have := f.map_smul (1 ⊗ₜ[k] MulOpposite.op y) 1
    rwa [hs, hs, one_mul, one_mul, one_mul] at this
  { toFun := fun f => ⟨f 1, Subalgebra.mem_center_iff.mpr fun b => by rw [← hl, ← hr]⟩
    invFun := fun z =>
      { toFun := fun x => x * z
        map_add' := fun x y => add_mul x y z
        map_smul' := fun t x => by
          induction t using TensorProduct.induction_on with
          | zero =>
            have h0 : ∀ y : A, (0 : A ⊗[k] Aᵐᵒᵖ) • y = 0 := fun y =>
              zero_smul (A ⊗[k] Aᵐᵒᵖ) y
            exact ((congrArg (· * (z : A)) (h0 x)).trans (zero_mul _)).trans (h0 _).symm
          | tmul a b =>
            obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
            have hz := Subalgebra.mem_center_iff.mp z.2 b
            simp only [RingHom.id_apply, hs, mul_assoc, hz]
          | add s t hs' ht' =>
            simp only [RingHom.id_apply, add_smul, add_mul] at hs' ht' ⊢
            rw [hs', ht'] }
    left_inv := fun f => LinearMap.ext fun x => by simp [← hl]
    right_inv := fun z => Subtype.ext (one_mul _)
    map_mul' := fun f g => Subtype.ext (hr f (g 1))
    map_add' := fun _ _ => rfl
    commutes' := fun r => Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one]) }

/-- Under the source's hypotheses at `n = 0` (a monoidal 0-category over the ground field:
a `k`-algebra `A`), `HasTrivialCenter` holds exactly when the map from `k = Σ⁰k`
to the centre `Z(A) = End_{A ⊗ Aᵐᵒᵖ}(A)`, picked out by the unit, is a bijection.
The statement uses a hypothesis that the source does not make; it holds over any field `k`,
`ℂ` among them.
See more: Johnson-Freyd, On the classification of topological orders, Definition II.15, pdf p. 10.
Catalogue: qt-def-trivial-centre. -/
theorem hasTrivialCenter_iff_bijective_algebraMap_end :
    HasTrivialCenter k A ↔ Function.Bijective (algebraMap k (Module.End (A ⊗[k] Aᵐᵒᵖ) A)) := by
  have h : (algebraMap k (Subalgebra.center k A) : k → Subalgebra.center k A) =
      endTensorProductOpAlgEquivCenter k A ∘ algebraMap k (Module.End (A ⊗[k] Aᵐᵒᵖ) A) :=
    funext fun r => ((endTensorProductOpAlgEquivCenter k A).commutes r).symm
  unfold HasTrivialCenter
  rw [h]
  exact (endTensorProductOpAlgEquivCenter k A).bijective.of_comp_iff' _

end TrivialCenterEnd

end Multifusion.Sanity
