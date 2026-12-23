/-
The Drinfeld double of a finite-dimensional Hopf algebra as an algebra: the instances.
-/
import Canon.Hopf.DrinfeldDouble
import Canon.Lemmas.Hopf.DoubleProduct

/-!
# The Drinfeld double as an algebra

Let `H` be a finite-dimensional Hopf algebra over a field `k`. The product
`Hopf.DrinfeldDouble.mul` makes `Hopf.DrinfeldDouble k H` a `k`-algebra with unit `1 ⊗ 1`.
Associativity and the unit laws come from `Canon.Lemmas.Hopf.DoubleProduct`, where the same
product is built from an action of the algebra `H` on `H* ⊗ H`.

## Main results

* `Hopf.DrinfeldDouble.mul_eq_doubleMul`: the product is the one of
  `Canon.Lemmas.Hopf.DoubleProduct`, for the inverse of the antipode.
* `Hopf.DrinfeldDouble.instRing`, `Hopf.DrinfeldDouble.instAlgebra`: the ring and algebra
  structures.
-/

open TensorProduct

namespace Hopf

namespace DrinfeldDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

theorem antipodeInv_antipode (x : H) : antipodeInv k H (HopfAlgebra.antipode k x) = x :=
  (LinearEquiv.ofBijective (HopfAlgebra.antipode k) (antipode_bijective k H)).symm_apply_apply x

theorem antipode_antipodeInv (x : H) : HopfAlgebra.antipode k (antipodeInv k H x) = x :=
  (LinearEquiv.ofBijective (HopfAlgebra.antipode k) (antipode_bijective k H)).apply_symm_apply x

/-- The two-sided translation of the double is the two-sided translate of linear forms. -/
theorem translate_eq (a c : H) (f : Dual k H) :
    translate k H a c f = Hopf.translate k (antipodeInv k H c) a f :=
  rfl

theorem homTensorHomMap_translate_eq_tripleAct (m : (H ⊗[k] H) ⊗[k] H) :
    (TensorProduct.homTensorHomMap (RingHom.id k) (Dual k H) H (Dual k H) H)
        (TensorProduct.map (TensorProduct.lift (translate k H)) (LinearMap.mul k H) m) =
      tripleAct k (antipodeInv_antipode k H) (antipode_antipodeInv k H) m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m n hm hn => simp only [map_add, hm, hn]
  | tmul p b =>
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
    | tmul a c =>
      refine TensorProduct.ext' fun g x => ?_
      rw [tripleAct_tmul_apply, biTranslate_tmul]
      rfl

/-- The action `Hopf.DrinfeldDouble.act` is the action `Hopf.doubleRight` of the algebra `H`. -/
theorem act_apply (h : H) (z : Dual k H ⊗[k] H) :
    act k H h z =
      doubleRight k (antipodeInv_antipode k H) (antipode_antipodeInv k H) h z := by
  rw [doubleRight_apply, ← homTensorHomMap_translate_eq_tripleAct]
  rfl

/-- The product of the Drinfeld double is the product `Hopf.doubleMul` attached to the inverse
of the antipode. -/
theorem mul_eq_doubleMul :
    mul k H = doubleMul k (antipodeInv_antipode k H) (antipode_antipodeInv k H) := by
  refine TensorProduct.ext' fun f h => LinearMap.ext fun t => ?_
  refine Eq.trans ?_ (congrArg (fun e : Module.End k (Dual k H ⊗[k] H) => e t)
    (doubleMul_tmul (antipodeInv_antipode k H) (antipode_antipodeInv k H) f h)).symm
  exact congrArg (doubleLeft k H f) (act_apply k H h t)

/-- The product of the Drinfeld double is associative. -/
theorem mul_mul (s t u : Carrier k H) :
    mul k H (mul k H s t) u = mul k H s (mul k H t u) :=
  mul_eq_doubleMul k H ▸
    doubleMul_assoc (antipodeInv_antipode k H) (antipode_antipodeInv k H) s t u

/-- `1 ⊗ 1` is a left unit of the Drinfeld double. -/
theorem mul_inl_one_left (s : Carrier k H) : mul k H (inl k H 1) s = s :=
  mul_eq_doubleMul k H ▸
    congr($(doubleMul_one_tmul_one (antipodeInv_antipode k H) (antipode_antipodeInv k H)) s)

/-- `1 ⊗ 1` is a right unit of the Drinfeld double. -/
theorem mul_inl_one_right (s : Carrier k H) : mul k H s (inl k H 1) = s :=
  mul_eq_doubleMul k H ▸
    doubleMul_apply_one_tmul_one (antipodeInv_antipode k H) (antipode_antipodeInv k H) s

noncomputable instance instRing : Ring (Carrier k H) :=
  { (inferInstance : AddCommGroup (Carrier k H)) with
    mul := fun s t => mul k H s t
    one := inl k H 1
    left_distrib := fun s => map_add (mul k H s)
    right_distrib := (mul k H).map_add₂
    zero_mul := (mul k H).map_zero₂
    mul_zero := fun s => map_zero (mul k H s)
    mul_assoc := mul_mul k H
    one_mul := mul_inl_one_left k H
    mul_one := mul_inl_one_right k H }

noncomputable instance instAlgebra : Algebra k (Carrier k H) :=
  Algebra.ofModule (fun c s t => LinearMap.map_smul₂ (mul k H) c s t)
    fun c s t => map_smul (mul k H s) c t

theorem mul_def (s t : Carrier k H) : s * t = mul k H s t :=
  rfl

theorem one_def : (1 : Carrier k H) = inl k H 1 :=
  rfl

end DrinfeldDouble

end Hopf
