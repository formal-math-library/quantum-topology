/-
The product of two modules over a commutative algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.TwoAlgebra.Central
import Canon.Morita.OfBimodule

/-!
# The product of two modules over a commutative algebra

The multiplication of a commutative algebra `A` is a bimodule that multiplies left `A`-modules. The
product of `V` and `W` is their tensor product over `A`.

## Main definitions

* `ComplementaryLemmas.TwoAlgebraCells.moduleProductIso k A V W`: the isomorphism with `V ⊗[A] W`.
-/

universe u

open CategoryTheory Bicategory Morita Morita.Alg2 Morita.Bimodule
open scoped TensorProduct

namespace ComplementaryLemmas.TwoAlgebraCells

variable (k : Type u) [CommRing k] (A V W : Type u) [CommRing A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]

/-- The action of `b ⊗ b'` on `V ⊗ W` becomes the action of `b * b'` on `V ⊗[A] W`. -/
theorem smul_mapOfCompatibleSMul (s : Bimodule k A k V) (hs : ∀ a v, s.lsmul a v = a • v)
    (t : Bimodule k A k W) (ht : ∀ a w, t.lsmul a w = a • w) (b : A ⊗[k] A) (z : V ⊗[k] W) :
    Algebra.TensorProduct.lmul' k b • TensorProduct.mapOfCompatibleSMul A k k V W z =
      TensorProduct.mapOfCompatibleSMul A k k V W ((s.extTensor t).lsmul b z) := by
  induction b using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, zero_smul, LinearMap.zero_apply, map_zero]
  | add b b' h h' => rw [map_add, map_add, add_smul, h, h', LinearMap.add_apply, map_add]
  | tmul b b' =>
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add z z' h h' => simp only [map_add, smul_add, h, h']
    | tmul v w =>
      show (b * b') • (v ⊗ₜ[A] w) = s.lsmul b v ⊗ₜ[A] t.lsmul b' w
      rw [hs, ht, TensorProduct.smul_tmul_smul]

variable [Module kᵐᵒᵖ V] [IsScalarTower k kᵐᵒᵖ V] [SMulCommClass A kᵐᵒᵖ V] [Module kᵐᵒᵖ W]
  [IsScalarTower k kᵐᵒᵖ W] [SMulCommClass A kᵐᵒᵖ W]

/-- The product of two modules over a commutative algebra. -/
abbrev moduleProduct : of k A ⟶ (tensorAssociator k).tensorObj (of k k) (of k k) :=
  mulCell k A ≫ (tensorAssociator k).tensorHom (ofBimodule k A k V) (ofBimodule k A k W)

/-- The map `z ↦ a ⊗ z` to the product of two modules. -/
def productMk (a : A) : V ⊗[k] W →ₗ[k] (moduleProduct k A V W).carrier :=
  tmul (mulCell k A).str
    ((tensorAssociator k).tensorHom (ofBimodule k A k V) (ofBimodule k A k W)).str a

theorem productMk_smul (a b b' : A) (v : V) (w : W) :
    productMk k A V W a ((b • v) ⊗ₜ[k] (b' • w)) = productMk k A V W (a * (b * b')) (v ⊗ₜ[k] w) :=
  (tmul_rsmul (s := (mulCell k A).str)
    (t := ((tensorAssociator k).tensorHom (ofBimodule k A k V) (ofBimodule k A k W)).str)
    (b ⊗ₜ[k] b') a (v ⊗ₜ[k] w)).symm

/-- The map `a ⊗ (v ⊗ w) ↦ a • (v ⊗ w)` to the tensor product over the algebra. -/
def toTensor : (moduleProduct k A V W).carrier →ₗ[k] V ⊗[A] W :=
  Tensor.lift (s := (mulCell k A).str)
    (t := ((tensorAssociator k).tensorHom (ofBimodule k A k V) (ofBimodule k A k W)).str)
    (show A →ₗ[k] (V ⊗[k] W) →ₗ[k] V ⊗[A] W from
      LinearMap.lcomp k (V ⊗[A] W) (TensorProduct.mapOfCompatibleSMul A k k V W) ∘ₗ
        (Algebra.lsmul k k (V ⊗[A] W)).toLinearMap)
    fun b (a : A) (z : V ⊗[k] W) =>
      (mul_smul a (Algebra.TensorProduct.lmul' k b) _).trans
        (congrArg (a • ·) (smul_mapOfCompatibleSMul k A V W _ (fun _ _ => rfl) _ (fun _ _ => rfl)
          b z))

/-- The map `v ⊗ w ↦ 1 ⊗ (v ⊗ w)` from the tensor product over the algebra. -/
def ofTensor : V ⊗[A] W →+ (moduleProduct k A V W).carrier :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun w => productMk k A V W 1 (v ⊗ₜ[k] w))
      fun w w' => by rw [TensorProduct.tmul_add, map_add]) fun v v' => AddMonoidHom.ext fun w => by
        show productMk k A V W 1 ((v + v') ⊗ₜ[k] w) =
          productMk k A V W 1 (v ⊗ₜ[k] w) + productMk k A V W 1 (v' ⊗ₜ[k] w)
        rw [TensorProduct.add_tmul, map_add])
    fun a v w => by
      have h := productMk_smul k A V W 1 a 1 v w
      have h' := productMk_smul k A V W 1 1 a v w
      rw [one_smul, mul_one] at h
      rw [one_smul, one_mul] at h'
      exact h.trans h'.symm

theorem ofTensor_smul (a : A) (z : V ⊗[k] W) :
    ofTensor k A V W (a • TensorProduct.mapOfCompatibleSMul A k k V W z) =
      productMk k A V W a z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero, map_zero, map_zero]
  | add z z' h h' => rw [map_add, smul_add, map_add, h, h', map_add]
  | tmul v w =>
    have h := productMk_smul k A V W 1 a 1 v w
    rw [one_smul, mul_one, one_mul] at h
    exact h

theorem ofTensor_toTensor (z : (moduleProduct k A V W).carrier) :
    ofTensor k A V W (toTensor k A V W z) = z := by
  induction z using Tensor.induction_on with
  | zero => exact (congrArg (ofTensor k A V W) (map_zero (toTensor k A V W))).trans (map_zero _)
  | add z z' h h' =>
    exact (congrArg (ofTensor k A V W) (map_add (toTensor k A V W) z z')).trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·) h h'))
  | tmul a z =>
    have h := ofTensor_smul k A V W a
    exact h z

theorem toTensor_ofTensor (z : V ⊗[A] W) : toTensor k A V W (ofTensor k A V W z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add z z' h h' => rw [map_add, map_add, h, h']
  | tmul v w => exact one_smul A (v ⊗ₜ[A] w)

/-- The product of two modules over a commutative algebra is their tensor product. -/
def moduleProductEquiv : (moduleProduct k A V W).carrier ≃ₗ[k] V ⊗[A] W where
  __ := toTensor k A V W
  invFun := ofTensor k A V W
  left_inv := ofTensor_toTensor k A V W
  right_inv := toTensor_ofTensor k A V W

/-- The isomorphism is one of `A`-modules. -/
theorem moduleProductEquiv_lsmul (a : A) (z : (moduleProduct k A V W).carrier) :
    moduleProductEquiv k A V W ((moduleProduct k A V W).str.lsmul a z) =
      a • moduleProductEquiv k A V W z := by
  induction z using Tensor.induction_on with
  | zero =>
    refine (congrArg (moduleProductEquiv k A V W) (map_zero ((moduleProduct k A V W).str.lsmul a)
      )).trans ?_
    exact (map_zero (moduleProductEquiv k A V W)).trans
      ((congrArg (a • ·) (map_zero (moduleProductEquiv k A V W))).trans (smul_zero a)).symm
  | add z z' h h' =>
    refine (congrArg (moduleProductEquiv k A V W) (map_add ((moduleProduct k A V W).str.lsmul a)
      z z')).trans ((map_add (moduleProductEquiv k A V W) _ _).trans ?_)
    refine (congrArg₂ (· + ·) h h').trans ?_
    exact ((congrArg (a • ·) (map_add (moduleProductEquiv k A V W) z z')).trans
      (smul_add a _ _)).symm
  | tmul b z => exact mul_smul a b _

/-- A linear map of left modules is a map of bimodules on which the ground ring acts from the
right. -/
theorem isHom_ground {R X Y : Type u} [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (s : Bimodule k R k X) (t : Bimodule k R k Y) (f : X →ₗ[k] Y)
    (h : ∀ a x, f (s.lsmul a x) = t.lsmul a (f x)) : IsHom s t f :=
  ⟨h, fun r x => by
    have hs := LinearMap.congr_fun (s.rsmul.commutes r.unop) x
    have ht := LinearMap.congr_fun (t.rsmul.commutes r.unop) (f x)
    exact (congrArg f hs).trans ((map_smul f r.unop x).trans ht.symm)⟩

/-- The product of two modules over a commutative algebra is isomorphic to their tensor product over
it, as a left module. -/
def moduleProductIso : mulCell k A ≫ (tensorAssociator k).tensorHom (ofBimodule k A k V)
    (ofBimodule k A k W) ≫ (tensorUnit k).lApp (of k k) ≅ ofBimodule k A k (V ⊗[A] W) :=
  (α_ _ _ _).symm ≪≫ BimoduleCat.isoMk
    (Tensor.rid (moduleProduct k A V W).str ≪≫ₗ moduleProductEquiv k A V W)
    (isHom_ground k _ _ _ fun a z =>
      (congrArg (moduleProductEquiv k A V W)
        ((Tensor.rid_isHom (moduleProduct k A V W).str).1 a z)).trans
          (moduleProductEquiv_lsmul k A V W a _))

end ComplementaryLemmas.TwoAlgebraCells
