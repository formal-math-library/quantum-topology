import Canon.Morita.RelativeTensor

/-!
# The relative tensor product over a commutative algebra

For modules `X` and `Y` over a commutative algebra `B` the relative tensor product of bimodules is
the tensor product `X ⊗[B] Y` of modules.

## Main results

* `ComplementaryLemmas.RelativeTensor.exists_equiv_moduleTensor`
-/

universe u

open Morita.Bimodule MulOpposite
open scoped TensorProduct

namespace ComplementaryLemmas.RelativeTensor

variable {k : Type u} [CommRing k] {A B C X Y : Type*} [Ring A] [Algebra k A] [CommRing B]
  [Algebra k B] [Ring C] [Algebra k C] [AddCommGroup X] [Module k X] [Module B X]
  [IsScalarTower k B X] [AddCommGroup Y] [Module k Y] [Module B Y] [IsScalarTower k B Y]
  (s : Morita.Bimodule k A B X) (t : Morita.Bimodule k B C Y)

/-- If the middle algebra `B` is commutative, then `X ⊗_B Y` is the tensor product of the
`B`-modules `X` and `Y`. -/
theorem exists_equiv_moduleTensor (hs : ∀ b x, s.rsmul (op b) x = b • x)
    (ht : ∀ b y, t.lsmul b y = b • y) :
    ∃ e : Tensor s t ≃ₗ[k] X ⊗[B] Y, ∀ x y, e (tmul s t x y) = x ⊗ₜ[B] y := by
  let f : Tensor s t →ₗ[k] X ⊗[B] Y := Tensor.lift
    (LinearMap.mk₂ k (fun x y => x ⊗ₜ[B] y) (fun x x' y => TensorProduct.add_tmul x x' y)
      (fun c x y => (TensorProduct.smul_tmul' c x y).symm)
      (fun x y y' => TensorProduct.tmul_add x y y') fun c x y => TensorProduct.tmul_smul c x y)
    fun b x y => by
      simp only [LinearMap.mk₂_apply, hs, ht, TensorProduct.smul_tmul]
  let g : X ⊗[B] Y →+ Tensor s t := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun x => (tmul s t x).toAddMonoidHom) fun x x' => by
      ext y
      simp) fun b x y => by
        have h := tmul_rsmul (s := s) (t := t) b x y
        rw [hs, ht] at h
        exact h
  have hgf (z : Tensor s t) : g (f z) = z := by
    induction z using Tensor.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul x y => rfl
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  have hfg (z : X ⊗[B] Y) : f (g z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul x y => rfl
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  exact ⟨{ f with invFun := g, left_inv := hgf, right_inv := hfg }, fun x y => rfl⟩

end ComplementaryLemmas.RelativeTensor
