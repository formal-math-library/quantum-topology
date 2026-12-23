import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The universal enveloping Hopf algebra

For a Lie algebra `L` over a commutative ring `R` the enveloping algebra `U(L)` is a Hopf
algebra: the comultiplication is the algebra map extending `x ↦ x ⊗ 1 + 1 ⊗ x`, the counit is
the algebra map that vanishes on `L`, and the antipode is the anti-automorphism extending
`x ↦ -x`.

The maps are built first (`hopfAlgebra.comul`, `hopfAlgebra.counit`, `hopfAlgebra.antipode`),
their laws are proved as theorems, and `UniversalEnvelopingAlgebra.hopfAlgebra` puts them
together.
-/

noncomputable section

open TensorProduct

namespace UniversalEnvelopingAlgebra

variable (R : Type*) [CommRing R] (L : Type*) [LieRing L] [LieAlgebra R L]

namespace hopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Algebra maps out of `U(L)` are equal as soon as they agree on the generators `ι x`. -/
theorem algHom_ext {A : Type*} [Ring A] [Algebra R A]
    {f g : UniversalEnvelopingAlgebra R L →ₐ[R] A} (h : ∀ x : L, f (ι R x) = g (ι R x)) :
    f = g :=
  hom_ext R (LieHom.ext h)

/-- Induction on `U(L)`: a property of the scalars and of the generators `ι x` that is kept by
products and sums holds everywhere. -/
theorem induction {C : UniversalEnvelopingAlgebra R L → Prop}
    (hr : ∀ r : R, C (algebraMap R (UniversalEnvelopingAlgebra R L) r))
    (hι : ∀ x : L, C (ι R x)) (hmul : ∀ a b, C a → C b → C (a * b))
    (hadd : ∀ a b, C a → C b → C (a + b)) (a : UniversalEnvelopingAlgebra R L) : C a := by
  let S : Subalgebra R (UniversalEnvelopingAlgebra R L) :=
    { carrier := {a | C a}
      mul_mem' := fun ha hb => hmul _ _ ha hb
      add_mem' := fun ha hb => hadd _ _ ha hb
      algebraMap_mem' := hr }
  let f : L →ₗ⁅R⁆ S :=
    { toFun := fun x => ⟨ι R x, hι x⟩
      map_add' := fun x y => Subtype.ext (map_add (ι R) x y)
      map_smul' := fun r x => Subtype.ext (map_smul (ι R) r x)
      map_lie' := fun {x y} => Subtype.ext (by
        simp only [LieHom.map_lie, Ring.lie_def, Subalgebra.coe_sub, Subalgebra.coe_mul]) }
  have h : S.val.comp (lift R f) = AlgHom.id R _ :=
    algHom_ext R L fun x => by
      rw [AlgHom.comp_apply, lift_ι_apply]
      rfl
  have ha : S.val (lift R f a) = a := congrArg (fun g => g a) h
  exact ha ▸ (lift R f a).2

/-- The diagonal `x ↦ x ⊗ 1 + 1 ⊗ x`, a map of Lie algebras from `L` to `U(L) ⊗ U(L)`. -/
def diagonal :
    L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L where
  toFun x := ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R x
  map_add' x y := by
    rw [map_add, add_tmul, tmul_add]
    abel
  map_smul' r x := by
    simp only [map_smul, smul_tmul', tmul_smul, RingHom.id_apply, smul_add]
  map_lie' {x y} := by
    simp only [LieHom.map_lie, Ring.lie_def, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, sub_tmul, tmul_sub]
    abel

/-- The comultiplication `Δ : U(L) → U(L) ⊗ U(L)`: the algebra map that extends the diagonal. -/
def comul :
    UniversalEnvelopingAlgebra R L →ₐ[R]
      UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L :=
  lift R (diagonal R L)

/-- The counit `ε : U(L) → R`: the algebra map that vanishes on `L`. -/
def counit : UniversalEnvelopingAlgebra R L →ₐ[R] R :=
  lift R 0

/-- `x ↦ -x`, as a map of Lie algebras from `L` to the opposite algebra of `U(L)`. -/
def antipodeLieHom : L →ₗ⁅R⁆ (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ where
  toFun x := MulOpposite.op (-ι R x)
  map_add' x y := by
    rw [map_add, neg_add, MulOpposite.op_add]
  map_smul' r x := by
    rw [map_smul, ← smul_neg, MulOpposite.op_smul, RingHom.id_apply]
  map_lie' {x y} := by
    rw [LieHom.map_lie, Ring.lie_def, Ring.lie_def, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      ← MulOpposite.op_sub]
    rw [neg_mul_neg, neg_mul_neg, neg_sub]

/-- The antipode `S : U(L) → U(L)`: the algebra map into the opposite algebra that extends
`x ↦ -x`, read as a linear map of `U(L)`. -/
def antipode : UniversalEnvelopingAlgebra R L →ₗ[R] UniversalEnvelopingAlgebra R L :=
  (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ (lift R (antipodeLieHom R L)).toLinearMap

theorem comul_ι (x : L) : comul R L (ι R x) = ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R x :=
  lift_ι_apply R (diagonal R L) x

theorem counit_ι (x : L) : counit R L (ι R x) = 0 :=
  lift_ι_apply R (0 : L →ₗ⁅R⁆ R) x

theorem antipode_ι (x : L) : antipode R L (ι R x) = -ι R x :=
  congrArg MulOpposite.unop (lift_ι_apply R (antipodeLieHom R L) x)

theorem antipode_one : antipode R L 1 = 1 :=
  congrArg MulOpposite.unop (map_one (lift R (antipodeLieHom R L)))

theorem antipode_mul (a b : UniversalEnvelopingAlgebra R L) :
    antipode R L (a * b) = antipode R L b * antipode R L a :=
  congrArg MulOpposite.unop (map_mul (lift R (antipodeLieHom R L)) a b)

theorem coassoc :
    (Algebra.TensorProduct.assoc R R R (UniversalEnvelopingAlgebra R L)
        (UniversalEnvelopingAlgebra R L) (UniversalEnvelopingAlgebra R L)).toAlgHom.comp
        ((Algebra.TensorProduct.map (comul R L) (AlgHom.id R _)).comp (comul R L)) =
      (Algebra.TensorProduct.map (AlgHom.id R _) (comul R L)).comp (comul R L) :=
  algHom_ext R L fun x => by
    simp only [AlgHom.comp_apply, comul_ι, map_add, Algebra.TensorProduct.map_tmul,
      AlgHom.coe_id, id_eq, map_one, Algebra.TensorProduct.one_def, add_tmul, tmul_add]
    abel

theorem rTensor_counit_comul :
    (Algebra.TensorProduct.map (counit R L) (AlgHom.id R _)).comp (comul R L) =
      (Algebra.TensorProduct.lid R (UniversalEnvelopingAlgebra R L)).symm :=
  algHom_ext R L fun x => by
    simp only [AlgHom.comp_apply, comul_ι, map_add, Algebra.TensorProduct.map_tmul, counit_ι,
      AlgHom.coe_id, id_eq, map_one, zero_tmul, zero_add]
    rfl

theorem lTensor_counit_comul :
    (Algebra.TensorProduct.map (AlgHom.id R _) (counit R L)).comp (comul R L) =
      (Algebra.TensorProduct.rid R R (UniversalEnvelopingAlgebra R L)).symm :=
  algHom_ext R L fun x => by
    simp only [AlgHom.comp_apply, comul_ι, map_add, Algebra.TensorProduct.map_tmul, counit_ι,
      AlgHom.coe_id, id_eq, map_one, tmul_zero, add_zero]
    rfl

/-- Multiplying by `Δ a` on the left only rescales `m ∘ (S ⊗ id)` by `ε a`. -/
theorem mul_antipode_rTensor_comul_mul (a : UniversalEnvelopingAlgebra R L)
    (t : UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :
    LinearMap.mul' R _ ((antipode R L).rTensor _ (comul R L a * t)) =
      counit R L a • LinearMap.mul' R _ ((antipode R L).rTensor _ t) := by
  induction a using induction R L generalizing t with
  | hr r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, map_smul, map_smul, Algebra.algebraMap_self, RingHom.id_apply]
  | hι x =>
    rw [comul_ι, counit_ι, zero_smul]
    induction t using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, map_zero]
    | tmul u v =>
      rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, one_mul, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, LinearMap.mul'_apply, antipode_mul, antipode_ι, mul_neg, neg_mul,
        mul_assoc, neg_add_cancel]
    | add s t hs ht => rw [mul_add, map_add, map_add, hs, ht, add_zero]
  | hmul a b ha hb =>
    rw [map_mul (comul R L), mul_assoc, ha, hb, map_mul (counit R L), smul_smul]
  | hadd a b ha hb =>
    rw [map_add (comul R L), add_mul, map_add, map_add, ha, hb, map_add (counit R L), add_smul]

/-- Multiplying by `Δ a` on the right only rescales `m ∘ (id ⊗ S)` by `ε a`. -/
theorem mul_antipode_lTensor_mul_comul (a : UniversalEnvelopingAlgebra R L)
    (t : UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :
    LinearMap.mul' R _ ((antipode R L).lTensor _ (t * comul R L a)) =
      counit R L a • LinearMap.mul' R _ ((antipode R L).lTensor _ t) := by
  induction a using induction R L generalizing t with
  | hr r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      mul_one, map_smul, map_smul, Algebra.algebraMap_self, RingHom.id_apply]
  | hι x =>
    rw [comul_ι, counit_ι, zero_smul]
    induction t using TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero, map_zero]
    | tmul u v =>
      rw [mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, mul_one, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, LinearMap.mul'_apply, antipode_mul, antipode_ι, neg_mul, mul_neg,
        mul_assoc, add_neg_cancel]
    | add s t hs ht => rw [add_mul, map_add, map_add, hs, ht, add_zero]
  | hmul a b ha hb =>
    rw [map_mul (comul R L), ← mul_assoc, hb, ha, map_mul (counit R L), smul_smul, mul_comm]
  | hadd a b ha hb =>
    rw [map_add (comul R L), mul_add, map_add, map_add, ha, hb, map_add (counit R L), add_smul]

theorem mul_antipode_rTensor_comul :
    LinearMap.mul' R (UniversalEnvelopingAlgebra R L) ∘ₗ (antipode R L).rTensor _ ∘ₗ
        (comul R L).toLinearMap =
      Algebra.linearMap R (UniversalEnvelopingAlgebra R L) ∘ₗ (counit R L).toLinearMap :=
  LinearMap.ext fun a => by
    have h := mul_antipode_rTensor_comul_mul R L a 1
    rw [mul_one, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      antipode_one, mul_one] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, h, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]

theorem mul_antipode_lTensor_comul :
    LinearMap.mul' R (UniversalEnvelopingAlgebra R L) ∘ₗ (antipode R L).lTensor _ ∘ₗ
        (comul R L).toLinearMap =
      Algebra.linearMap R (UniversalEnvelopingAlgebra R L) ∘ₗ (counit R L).toLinearMap :=
  LinearMap.ext fun a => by
    have h := mul_antipode_lTensor_mul_comul R L a 1
    rw [one_mul, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      antipode_one, mul_one] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, h, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]

end hopfAlgebra

/-- The universal enveloping Hopf algebra of a Lie algebra `L` over `R`: the enveloping algebra
`U(L)` as a Hopf algebra. Its comultiplication is the algebra map `Δ : U(L) → U(L) ⊗ U(L)`
determined by `Δ x = x ⊗ 1 + 1 ⊗ x` for `x` in `L`; the counit is the algebra map with
`ε x = 0`, and the antipode is the map with `S x = -x` that reverses products. The source
takes a ground field; here `R` is any commutative ring.

See more: egno-tensor-categories p.116 -/
@[instance_reducible]
def hopfAlgebra : HopfAlgebra R (UniversalEnvelopingAlgebra R L) :=
  { Bialgebra.ofAlgHom (hopfAlgebra.comul R L) (hopfAlgebra.counit R L) (hopfAlgebra.coassoc R L)
      (hopfAlgebra.rTensor_counit_comul R L) (hopfAlgebra.lTensor_counit_comul R L) with
    antipode := hopfAlgebra.antipode R L
    mul_antipode_rTensor_comul := hopfAlgebra.mul_antipode_rTensor_comul R L
    mul_antipode_lTensor_comul := hopfAlgebra.mul_antipode_lTensor_comul R L }

end UniversalEnvelopingAlgebra
