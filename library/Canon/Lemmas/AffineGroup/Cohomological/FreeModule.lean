/-
Free equivariant modules, and split units.
-/
import Canon.Lemmas.AffineGroup.Cohomological.ModuleOperations
import Canon.Comodule.Category

/-!
# Free equivariant modules

A comodule algebra `A` and a comodule `V` give the free equivariant module `A ⊗ V`.  An
invariant functional on `A` with value one at one makes `V` a direct summand of it as a
comodule.

## Main results

* `RightComodule.EquivariantModule.exists_free_retract`: the summand.
-/

noncomputable section

open Coalgebra TensorProduct CategoryTheory

universe u

namespace RightComodule

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A}

/-- The counit law of a right comodule on a tensor. -/
theorem lTensor_counit_coact (P : RightComodule k H A) (a : A) :
    (counit (R := k) (A := H)).lTensor A (P.coact a) = a ⊗ₜ 1 :=
  (TensorProduct.rid k A).injective ((P.rid_lTensor_counit_coact a).trans (by simp))

namespace EquivariantModule

/-- The tensor product with a comodule algebra is an equivariant module, of which the comodule
is a direct summand if the algebra has a normalised invariant functional. -/
theorem exists_free_retract (hP : P.IsAlgebraCoaction) (φ : A →ₗ[k] k) (hφ1 : φ 1 = 1)
    (hφ : ∀ a, TensorProduct.lid k H (φ.rTensor H (P.coact a)) = φ a • (1 : H))
    (V : Comod.{u, u, u} k H) :
    ∃ M : EquivariantModule P, Nonempty (Retract V M.comod) := by
  let Pc : Comod.{u, u, u} k H :=
    { carrier := A, coact := P.coact, coassoc := P.coassoc,
      counit := LinearMap.ext fun a ↦ P.lTensor_counit_coact a }
  let δ : A ⊗[k] V.carrier →ₗ[k] (A ⊗[k] V.carrier) ⊗[k] H :=
    Comod.mulTensor k A V.carrier H ∘ₗ TensorProduct.map P.coact V.coact
  let W : Comod.{u, u, u} k H :=
    { carrier := A ⊗[k] V.carrier, coact := δ, coassoc := Comod.tensorCoact_coassoc Pc V,
      counit := Comod.tensorCoact_counit Pc V }
  have hW : ∀ (a : A) (v : V.carrier),
      δ (a ⊗ₜ[k] v) = Comod.mulTensor k A V.carrier H (P.coact a ⊗ₜ[k] V.coact v) :=
    fun a v ↦ rfl
  let _ : Module A W.carrier := inferInstanceAs (Module A (A ⊗[k] V.carrier))
  have _ : IsScalarTower k A W.carrier :=
    inferInstanceAs (IsScalarTower k A (A ⊗[k] V.carrier))
  have hsmul : ∀ (a : A) (x : A ⊗[k] V.carrier),
      δ (a • x) = tensorAct H (A ⊗[k] V.carrier) (P.coact a) (δ x) := by
    intro a x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, hW, hW, hP.coact_mul]
      induction P.coact a using TensorProduct.induction_on with
      | zero => simp
      | tmul r h =>
        induction P.coact b using TensorProduct.induction_on with
        | zero => simp
        | tmul s g =>
          induction V.coact v using TensorProduct.induction_on with
          | zero => simp
          | tmul w e => simp [mul_assoc, TensorProduct.smul_tmul']
          | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
        | add y z hy hz => simp only [mul_add, add_tmul, map_add, hy, hz]
      | add y z hy hz => simp only [add_mul, add_tmul, map_add, LinearMap.add_apply, hy, hz]
    | add y z hy hz => simp only [smul_add, map_add, hy, hz]
  let η : V.carrier →ₗ[k] A ⊗[k] V.carrier := TensorProduct.mk k A V.carrier 1
  let ψ : A ⊗[k] V.carrier →ₗ[k] V.carrier :=
    (TensorProduct.lid k V.carrier).toLinearMap ∘ₗ φ.rTensor V.carrier
  have hη : δ ∘ₗ η = η.rTensor H ∘ₗ V.coact := by
    refine LinearMap.ext fun v ↦ ?_
    change δ (1 ⊗ₜ[k] v) = η.rTensor H (V.coact v)
    rw [hW, hP.coact_one, Algebra.TensorProduct.one_def]
    induction V.coact v using TensorProduct.induction_on with
    | zero => simp
    | tmul w e => simp [η]
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
  have hψ : V.coact ∘ₗ ψ = ψ.rTensor H ∘ₗ δ := by
    refine TensorProduct.ext' fun a v ↦ ?_
    change V.coact (ψ (a ⊗ₜ[k] v)) = ψ.rTensor H (δ (a ⊗ₜ[k] v))
    rw [hW, show ψ (a ⊗ₜ[k] v) = φ a • v from TensorProduct.lid_tmul _ _, map_smul]
    have h1 : ∀ (z : A ⊗[k] H) (w : V.carrier ⊗[k] H),
        ψ.rTensor H (Comod.mulTensor k A V.carrier H (z ⊗ₜ[k] w)) =
          (LinearMap.mulLeft k (TensorProduct.lid k H (φ.rTensor H z))).lTensor V.carrier w := by
      intro z w
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b g =>
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul u e => simp [ψ, TensorProduct.smul_tmul]
        | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
      | add y z hy hz =>
        simp only [add_tmul, map_add, hy, hz,
          show ∀ p q : H, LinearMap.mulLeft k (p + q) = LinearMap.mulLeft k p +
            LinearMap.mulLeft k q from fun p q ↦ LinearMap.ext fun r ↦ add_mul p q r,
          LinearMap.lTensor_add, LinearMap.add_apply]
    rw [h1, hφ]
    induction V.coact v using TensorProduct.induction_on with
    | zero => simp
    | tmul w e => simp
    | add y z hy hz => simp only [smul_add, map_add, hy, hz]
  refine ⟨{ comod := W, coact_smul := hsmul },
    ⟨{ i := Comod.ofHom η hη, r := Comod.ofHom ψ hψ, retract := ?_ }⟩⟩
  refine Comod.hom_ext (LinearMap.ext fun v ↦ ?_)
  change ψ (1 ⊗ₜ[k] v) = v
  rw [show ψ (1 ⊗ₜ[k] v) = φ 1 • v from TensorProduct.lid_tmul _ _, hφ1, one_smul]

end EquivariantModule

end RightComodule
