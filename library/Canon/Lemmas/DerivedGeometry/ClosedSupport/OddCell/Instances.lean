import Canon.DerivedGeometry.DG.TensorMaps
import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Split
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Odd cells of commutative dg algebras

For commutative dg algebras an odd cell only needs the degree and differential of `e`, its square
and the bijection with pairs; odd cells are stable under tensor products.

* `DerivedGeometry.IsOddCell.of_comm`: the criterion.
* `DerivedGeometry.IsOddCell.tensor`: stability under tensor products.
-/

universe u v

open CategoryTheory DirectSum CommDGAlgCat
open scoped TensorProduct

namespace DerivedGeometry.IsOddCell

open Twist

variable {k : Type v} [CommRing k]

section

variable {R A : CommDGAlgCat.{u} k} {φ : R ⟶ A} {f : R.obj.carrier} {e : A.obj.carrier}

/-- An odd cell of commutative dg algebras. -/
theorem of_comm (hf : f ∈ R.obj.deg 0) (he : e ∈ A.obj.deg 1)
    (hd : A.obj.d e = φ.hom.toAlgHom f) (hsq : e * e = 0)
    (hbij : Function.Bijective
      fun p : R.obj.carrier × R.obj.carrier => φ.hom.toAlgHom p.1 + e * φ.hom.toAlgHom p.2) :
    IsOddCell φ.hom f e where
  base_mem := hf
  base_comm a := by
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | @homogeneous m x => rw [R.property hf x.2]; simp
  gen_mem := he
  d_gen := hd
  gen_mul_gen := hsq
  map_mul_gen a := by
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
    | @homogeneous m x =>
      rw [twist_apply x.2, map_zsmul, mul_smul_comm, A.property (φ.hom.map_mem x.2) he, mul_one]
  bijective := hbij

end

variable {P C : CommDGAlgCat.{v} k} {φ : P ⟶ C} {f : P.obj.carrier} {e : C.obj.carrier}

include f e in
/-- An odd cell stays one after tensoring. -/
theorem tensor (h : IsOddCell φ.hom f e) (T : CommDGAlgCat.{v} k) :
    IsOddCell (tensorMap φ (𝟙 T)).hom (tm f (1 : T.obj.carrier)) (tm e (1 : T.obj.carrier)) := by
  have hmul : ∀ (c : C.obj.carrier) (t : T.obj.carrier),
      (tm e 1 : TensorCarrier C T) * tm c t = tm (e * c) t := fun c t => by
    induction c using DirectSum.Decomposition.inductionOn C.obj.deg with
    | zero => rw [zero_tm, mul_zero, mul_zero, zero_tm]
    | add x y hx hy => rw [add_tm, mul_add, hx, hy, mul_add, add_tm]
    | @homogeneous m x =>
      rw [tm_mul e t (SetLike.one_mem_graded T.obj.deg) x.2]
      simp
  refine of_comm (R := CommDGAlgCat.tensor P T) (A := CommDGAlgCat.tensor C T) ?_ ?_ ?_ ?_ ?_
  · have := tm_mem h.base_mem (SetLike.one_mem_graded T.obj.deg)
    rw [add_zero] at this
    exact this
  · have := tm_mem h.gen_mem (SetLike.one_mem_graded T.obj.deg)
    rw [add_zero] at this
    exact this
  · show tensorD C T (tm e 1) = tensorMapLinear φ (𝟙 T) (tm f 1)
    rw [tensorD_tm 1 h.gen_mem, DGAlgCat.d_unit, tm_zero, smul_zero, add_zero, tensorMapLinear_tm,
      h.d_gen]
    rfl
  · exact (hmul e 1).trans (by rw [h.gen_mul_gen, zero_tm]; rfl)
  · let p : P.obj.carrier × P.obj.carrier →ₗ[k] C.obj.carrier :=
      φ.hom.toAlgHom.toLinearMap.coprod (LinearMap.mulLeft k e ∘ₗ φ.hom.toAlgHom.toLinearMap)
    let q : (TensorCarrier P T × TensorCarrier P T) ≃ₗ[k] TensorCarrier C T :=
      ((GradedTensorProduct.of k P.obj.deg T.obj.deg).symm.prodCongr
        (GradedTensorProduct.of k P.obj.deg T.obj.deg).symm).trans
        ((TensorProduct.prodLeft k k P.obj.carrier P.obj.carrier T.obj.carrier).symm.trans
          ((TensorProduct.congr (LinearEquiv.ofBijective p h.bijective) (LinearEquiv.refl k _)).trans
            (GradedTensorProduct.of k C.obj.deg T.obj.deg)))
    have key : ∀ (a₁ a₂ : P.obj.carrier) (t : T.obj.carrier),
        q (tm a₁ t, tm a₂ t) = tm (φ.hom.toAlgHom a₁ + e * φ.hom.toAlgHom a₂) t := fun a₁ a₂ t => by
      simp [q, p, tm, GradedTensorProduct.tmul, TensorProduct.prodLeft_symm_tmul]
      rfl
    have hq₁ : ∀ x : TensorCarrier P T, q (x, 0) = tensorMapLinear φ (𝟙 T) x := fun x => by
      induction x using tensor_induction with
      | h0 => rw [map_zero]; exact map_zero q
      | hadd x y hx hy => rw [map_add, ← hx, ← hy, ← map_add q, Prod.mk_add_mk, add_zero]
      | h i j a b ha hb =>
        rw [← zero_tm (A := P) b, key, map_zero, mul_zero, add_zero, tensorMapLinear_tm]
        rfl
    have hq₂ : ∀ x : TensorCarrier P T,
        q (0, x) = tm e 1 * tensorMapLinear φ (𝟙 T) x := fun x => by
      induction x using tensor_induction with
      | h0 => rw [map_zero, mul_zero]; exact map_zero q
      | hadd x y hx hy =>
        rw [map_add, mul_add, ← hx, ← hy, ← map_add q, Prod.mk_add_mk, add_zero]
      | h i j a b ha hb =>
        rw [← zero_tm (A := P) b, key, map_zero, zero_add, tensorMapLinear_tm, hmul]
        rfl
    have e₁ : ∀ x : TensorCarrier P T × TensorCarrier P T,
        tensorMapLinear φ (𝟙 T) x.1 + tm e 1 * tensorMapLinear φ (𝟙 T) x.2 = q x := fun x => by
      rw [← hq₁, ← hq₂, ← map_add q, Prod.mk_add_mk, add_zero, zero_add]
    exact (congrArg Function.Bijective (funext e₁)).mpr q.bijective

end DerivedGeometry.IsOddCell
