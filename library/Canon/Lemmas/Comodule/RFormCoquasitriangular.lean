/-
An r-form on a Hopf algebra is a coquasitriangular form.
-/
import Canon.Lemmas.Comodule.RForm
import Canon.RingTheory.Bialgebra.Coquasitriangular

/-!
# r-forms are coquasitriangular

* `FDComod.RForm.isCoquasitriangular`: on a Hopf algebra an r-form, with its arguments exchanged, is
  a coquasitriangular form. Its inverse for the convolution product comes from the antipode.
-/

open scoped TensorProduct

universe u v

namespace FDComod.RForm

section Comm

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H] (r : H →ₗ[k] H →ₗ[k] k)
  (s t : H ⊗[k] H)

private theorem comm_left :
    TensorProduct.lid k H (TensorProduct.map (TensorProduct.lift r) (LinearMap.mul' k H)
      (TensorProduct.tensorTensorTensorComm k H H H H (s ⊗ₜ t))) =
    LinearMap.mul' k H (TensorProduct.map ((TensorProduct.lid k H).toLinearMap ∘ₗ
      (LinearMap.rTensorHom H).flip s ∘ₗ r.flip) LinearMap.id t) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' =>
    rw [TensorProduct.add_tmul, map_add, map_add, map_add, hs, hs', map_add, LinearMap.add_comp,
      LinearMap.comp_add, TensorProduct.map_add_left, LinearMap.add_apply, map_add]
  | tmul a a' =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht']
    | tmul b b' => simp

private theorem comm_right :
    TensorProduct.rid k H (TensorProduct.map
      (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap) (TensorProduct.lift r)
        (TensorProduct.tensorTensorTensorComm k H H H H (s ⊗ₜ t))) =
    LinearMap.mul' k H (TensorProduct.map LinearMap.id ((TensorProduct.rid k H).toLinearMap ∘ₗ
      (LinearMap.lTensorHom H).flip s ∘ₗ r.flip) t) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' =>
    rw [TensorProduct.add_tmul, map_add, map_add, map_add, hs, hs', map_add, LinearMap.add_comp,
      LinearMap.comp_add, TensorProduct.map_add_right, LinearMap.add_apply, map_add]
  | tmul a a' =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht']
    | tmul b b' => simp

end Comm

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] (r : RForm k A)

private theorem convMul_left (f f' : A →ₗ[k] A) (s : A ⊗[k] A) (g : A) :
    LinearMap.mul' k k (TensorProduct.map (TensorProduct.lift (r.form.flip ∘ₗ f))
      (TensorProduct.lift (r.form.flip ∘ₗ f')) (TensorProduct.tensorTensorTensorComm k _ _ _ _
        (s ⊗ₜ Coalgebra.comul g))) =
          r.form.flip (LinearMap.mul' k _ (TensorProduct.map f f' s)) g := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs', LinearMap.add_apply]
  | tmul a a' =>
    have h : r.form.flip (f a * f' a') g = LinearMap.mul' k k
        (TensorProduct.map (r.form.flip (f a)) (r.form.flip (f' a')) (Coalgebra.comul g)) :=
      r.apply_mul _ _ g
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, h]
    generalize (Coalgebra.comul g : A ⊗[k] A) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht']
    | tmul b b' => simp

/-- An r-form on a Hopf algebra, with its arguments exchanged, is coquasitriangular. -/
theorem isCoquasitriangular : HopfAlgebra.IsCoquasitriangular r.form.flip where
  isUnit := by
    have h (f f' : A →ₗ[k] A)
        (hf : ∀ a, LinearMap.mul' k _ (TensorProduct.map f f' (Coalgebra.comul a)) =
          algebraMap k _ (Coalgebra.counit a)) :
        WithConv.toConv (TensorProduct.lift (r.form.flip ∘ₗ f)) *
          WithConv.toConv (TensorProduct.lift (r.form.flip ∘ₗ f')) = 1 := by
      refine WithConv.ofConv_injective (TensorProduct.ext' fun a b => ?_)
      refine (LinearMap.convMul_apply _ _ _).trans ?_
      rw [TensorProduct.comul_tmul]
      refine (convMul_left r f f' _ b).trans ?_
      have h1 : r.form.flip 1 b = Coalgebra.counit b := r.form_apply_one b
      rw [hf, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, h1]
      exact mul_comm _ _
    exact ⟨⟨_, WithConv.toConv (TensorProduct.lift (r.form.flip ∘ₗ HopfAlgebra.antipode k)),
      h LinearMap.id _ HopfAlgebra.mul_antipode_lTensor_comul_apply,
      h _ LinearMap.id HopfAlgebra.mul_antipode_rTensor_comul_apply⟩, rfl⟩
  apply_mul_right h g l := by
    show r.form (l * g) h = _
    rw [form_eq, map_mul, MulOpposite.unop_mul]
    exact LinearMap.convMul_apply ..
  apply_mul_left g h l := r.apply_mul g h l
  comm h g := by
    have eL : (TensorProduct.lid k _).toLinearMap ∘ₗ (LinearMap.rTensorHom _).flip
        (Coalgebra.comul h) ∘ₗ r.form.flip.flip = hitR h ∘ₗ r.form := LinearMap.ext fun b => rfl
    have eR : (TensorProduct.rid k _).toLinearMap ∘ₗ (LinearMap.lTensorHom _).flip
        (Coalgebra.comul h) ∘ₗ r.form.flip.flip = hitL h ∘ₗ r.form := LinearMap.ext fun b => rfl
    rw [comm_left, comm_right, eL, eR]
    exact (r.exchange h g).symm

end FDComod.RForm
