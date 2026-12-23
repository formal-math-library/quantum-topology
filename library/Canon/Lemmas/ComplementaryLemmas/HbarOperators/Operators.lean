/-
Vector fields on an affine group as operators on functions times the enveloping algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.HbarOperators.InvariantFrame
import Canon.Lemmas.ComplementaryLemmas.HbarOperators.RightInvariant
import Canon.Lemmas.Lie.EnvelopingCyclic

/-!
# Vector fields on an affine group as operators

Let `H` be the functions on an affine group over a field `k` with finite-dimensional Lie algebra
`L`, and `U` the enveloping algebra of `L`.  On `H ⊗ U` a function acts by multiplication, and
`x ∈ L` by `f ⊗ u ↦ x_L f ⊗ u + f ⊗ x u`, where `x_L` is the left-invariant derivation of `x`.
This extends to a homomorphism of Lie algebras `fieldOp` from all derivations of `H`.  The
right-invariant derivations give a second copy of `L` that commutes with `U`.

## Main results

All names are in `ComplementaryLemmas.HbarOperators`.

* `funOp`, `leftOp`: the actions of functions and of `L`.
* `fieldOp`: the action of derivations.
* `rightOp`, `rightOp_comm`: the second copy of `L`.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct UniversalEnvelopingAlgebra

namespace ComplementaryLemmas.HbarOperators

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H L : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [LieRing L] [LieAlgebra k L]

variable (k H L) in
/-- The multiplication by functions on `H ⊗ U`. -/
def funOp : H →ₐ[k] Module.End k (H ⊗[k] UniversalEnvelopingAlgebra k L) :=
  (Algebra.lmul k (H ⊗[k] UniversalEnvelopingAlgebra k L)).comp Algebra.TensorProduct.includeLeft

/-- A function multiplies the first factor. -/
theorem funOp_tmul (f a : H) (u : UniversalEnvelopingAlgebra k L) :
    funOp k H L f (a ⊗ₜ u) = (f * a) ⊗ₜ u := by
  simp [funOp]

/-- The action of the Lie algebra on `H ⊗ U`, by left-invariant derivations on `H` and by
multiplication on `U`. -/
def leftOp (e : L →ₗ⁅k⁆ PointDerivation k H) :
    L →ₗ⁅k⁆ Module.End k (H ⊗[k] UniversalEnvelopingAlgebra k L) where
  toFun x := (Published3.invariantDerivation k H (e x) : H →ₗ[k] H).rTensor _ +
    (LinearMap.mulLeft k (ι k x)).lTensor H
  map_add' x y := TensorProduct.ext' fun a u => by
    simp [tmul_add, add_mul]
    abel
  map_smul' c x := TensorProduct.ext' fun a u => by
    simp [smul_tmul']
  map_lie' {x y} := TensorProduct.ext' fun a u => by
    simp [Ring.lie_def, tmul_sub, sub_mul, mul_assoc]
    abel

section Hom

variable (e : L →ₗ⁅k⁆ PointDerivation k H)

/-- The action of an element of the Lie algebra on a pure tensor. -/
theorem leftOp_tmul (x : L) (a : H) (u : UniversalEnvelopingAlgebra k L) :
    leftOp e x (a ⊗ₜ u) =
      Published3.invariantDerivation k H (e x) a ⊗ₜ u + a ⊗ₜ (ι k x * u) :=
  rfl

/-- The commutator of an element of the Lie algebra and a function is the derivative of the
function. -/
theorem leftOp_mul_funOp (x : L) (f : H) :
    leftOp e x * funOp k H L f =
      funOp k H L f * leftOp e x + funOp k H L (Published3.invariantDerivation k H (e x) f) := by
  refine TensorProduct.ext' fun a u => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, funOp_tmul, leftOp_tmul, map_add,
    Derivation.leibniz, smul_eq_mul, add_tmul]
  rw [mul_comm a]
  abel

/-- The enveloping algebra acts on its own factor by multiplication. -/
theorem lift_leftOp_one_tmul (u v : UniversalEnvelopingAlgebra k L) :
    lift k (leftOp e) u ((1 : H) ⊗ₜ v) = 1 ⊗ₜ (u * v) := by
  induction u using induction_left with
  | one => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_mul, tmul_add]
  | smul c a ha => rw [map_smul, LinearMap.smul_apply, ha, smul_mul_assoc, tmul_smul]
  | ι_mul x a ha =>
    rw [map_mul, lift_ι_apply, Module.End.mul_apply, ha, leftOp_tmul, Derivation.map_one_eq_zero,
      zero_tmul, zero_add, mul_assoc]

/-- The action of `H ⊗ L` on `H ⊗ U`. -/
def tensorOp : H ⊗[k] L →ₗ[k] Module.End k (H ⊗[k] UniversalEnvelopingAlgebra k L) :=
  TensorProduct.lift
    ((LinearMap.mul k (Module.End k (H ⊗[k] UniversalEnvelopingAlgebra k L))).compl₁₂
      (funOp k H L).toLinearMap (leftOp e).toLinearMap)

/-- The action of a pure tensor. -/
theorem tensorOp_tmul (a : H) (x : L) : tensorOp e (a ⊗ₜ x) = funOp k H L a * leftOp e x :=
  rfl

/-- The commutator of the actions of two pure tensors. -/
theorem lie_tensorOp_tmul (a b : H) (x y : L) :
    ⁅tensorOp e (a ⊗ₜ x), tensorOp e (b ⊗ₜ y)⁆ =
      tensorOp e ((a * Published3.invariantDerivation k H (e x) b) ⊗ₜ y -
        (b * Published3.invariantDerivation k H (e y) a) ⊗ₜ x + (a * b) ⊗ₜ ⁅x, y⁆) := by
  have hx := leftOp_mul_funOp e x b
  have hy := leftOp_mul_funOp e y a
  have h : ∀ p q r s : Module.End k (H ⊗[k] UniversalEnvelopingAlgebra k L),
      p * q * (r * s) = p * (q * r) * s := fun p q r s => by simp only [mul_assoc]
  rw [Ring.lie_def, map_add, map_sub]
  simp only [tensorOp_tmul, h, hx, hy, LieHom.map_lie, Ring.lie_def, map_mul, mul_add, add_mul,
    mul_sub]
  have hab : funOp k H L b * funOp k H L a = funOp k H L a * funOp k H L b := by
    rw [← map_mul, mul_comm, map_mul]
  simp only [← mul_assoc, hab]
  abel

end Hom

section Equiv

variable [Module.Finite k (PointDerivation k H)] (e : L ≃ₗ⁅k⁆ PointDerivation k H)

/-- The left-invariant frame, with the Lie algebra `L` in place of the tangent vectors. -/
def fieldEquiv : H ⊗[k] L ≃ₗ[k] Derivation k H H :=
  (TensorProduct.congr (LinearEquiv.refl k H) e.toLinearEquiv).trans
    ((frameEquiv k H).restrictScalars k)

/-- The frame on a pure tensor. -/
theorem fieldEquiv_tmul (a : H) (x : L) :
    fieldEquiv e (a ⊗ₜ x) = a • Published3.invariantDerivation k H (e x) :=
  frameEquiv_tmul a (e x)

/-- The commutator of two derivations in the frame. -/
theorem lie_fieldEquiv_tmul (a b : H) (x y : L) :
    ⁅fieldEquiv e (a ⊗ₜ x), fieldEquiv e (b ⊗ₜ y)⁆ =
      fieldEquiv e ((a * Published3.invariantDerivation k H (e x) b) ⊗ₜ y -
        (b * Published3.invariantDerivation k H (e y) a) ⊗ₜ x + (a * b) ⊗ₜ ⁅x, y⁆) := by
  rw [map_add, map_sub]
  simp only [fieldEquiv_tmul]
  refine Derivation.ext fun f => ?_
  have h : Published3.invariantDerivation k H (e ⁅x, y⁆) =
      ⁅Published3.invariantDerivation k H (e x), Published3.invariantDerivation k H (e y)⁆ := by
    rw [LieEquiv.map_lie, LieHom.map_lie]
  rw [h, Derivation.commutator_apply]
  simp only [Derivation.smul_apply, Derivation.add_apply, Derivation.sub_apply, smul_eq_mul,
    Derivation.leibniz, Derivation.commutator_apply]
  ring

/-- The action of the derivations of `H` on `H ⊗ U`. -/
def fieldOp : Derivation k H H →ₗ⁅k⁆ Module.End k (H ⊗[k] UniversalEnvelopingAlgebra k L) where
  toFun E := tensorOp (e : L →ₗ⁅k⁆ PointDerivation k H) ((fieldEquiv e).symm E)
  map_add' E F := by rw [map_add, map_add]
  map_smul' c E := by rw [map_smul, map_smul, RingHom.id_apply]
  map_lie' {E F} := by
    obtain ⟨s, rfl⟩ := (fieldEquiv e).surjective E
    obtain ⟨t, rfl⟩ := (fieldEquiv e).surjective F
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => rw [map_add, add_lie, map_add, map_add, hs, hs', map_add, add_lie]
    | tmul a x =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => rw [map_add, lie_add, map_add, map_add, ht, ht', map_add, lie_add]
      | tmul b y =>
        rw [lie_fieldEquiv_tmul, LinearEquiv.symm_apply_apply, lie_tensorOp_tmul]
        rfl

/-- The action of a combination of left-invariant derivations. -/
theorem fieldOp_fieldEquiv (s : H ⊗[k] L) :
    fieldOp e (fieldEquiv e s) = tensorOp (e : L →ₗ⁅k⁆ PointDerivation k H) s :=
  congrArg _ ((fieldEquiv e).symm_apply_apply s)

/-- The left-invariant derivations act by the Lie algebra. -/
theorem fieldOp_invariantDerivation (x : L) :
    fieldOp e (Published3.invariantDerivation k H (e x)) =
      leftOp (e : L →ₗ⁅k⁆ PointDerivation k H) x := by
  have h := fieldOp_fieldEquiv e (1 ⊗ₜ x)
  rwa [fieldEquiv_tmul, one_smul, tensorOp_tmul, map_one, one_mul] at h

/-- The commutator of a derivation and a function is the derivative of the function. -/
theorem fieldOp_mul_funOp (E : Derivation k H H) (f : H) :
    fieldOp e E * funOp k H L f = funOp k H L f * fieldOp e E + funOp k H L (E f) := by
  obtain ⟨s, rfl⟩ := (fieldEquiv e).surjective E
  rw [fieldOp_fieldEquiv]
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' =>
    rw [map_add, map_add, add_mul, hs, hs', mul_add, Derivation.add_apply, map_add]
    abel
  | tmul a x =>
    have h : funOp k H L a * funOp k H L f = funOp k H L f * funOp k H L a := by
      rw [← map_mul, mul_comm, map_mul]
    rw [tensorOp_tmul, fieldEquiv_tmul, mul_assoc, leftOp_mul_funOp, mul_add, ← mul_assoc, h,
      mul_assoc, ← map_mul]
    rfl

/-- The second copy of the Lie algebra, which acts by right-invariant derivations. -/
def rightOp : L →ₗ⁅k⁆ Module.End k (H ⊗[k] UniversalEnvelopingAlgebra k L) :=
  (fieldOp e).comp ((antipodeConj k H).comp
    ((Published3.invariantDerivation k H).comp (e : L →ₗ⁅k⁆ PointDerivation k H)))

/-- The second copy of the Lie algebra differentiates functions along right-invariant
derivations. -/
theorem rightOp_mul_funOp (x : L) (f : H) :
    rightOp e x * funOp k H L f = funOp k H L f * rightOp e x +
      funOp k H L (antipodeConj k H (Published3.invariantDerivation k H (e x)) f) :=
  fieldOp_mul_funOp e _ f

/-- **The two copies of the Lie algebra commute.** -/
theorem rightOp_comm (x y : L) : Commute (rightOp e x)
    (leftOp (e : L →ₗ⁅k⁆ PointDerivation k H) y) := by
  rw [commute_iff_lie_eq, ← fieldOp_invariantDerivation]
  change ⁅fieldOp e _, fieldOp e _⁆ = 0
  rw [← LieHom.map_lie]
  exact (congrArg _ (antipodeConj_invariantDerivation_comm (e x) (e y))).trans (map_zero _)

/-- The second copy of the Lie algebra consists of combinations of the first one with functions as
coefficients. -/
theorem exists_rightOp_eq (x : L) :
    ∃ s : H ⊗[k] L, rightOp e x = tensorOp (e : L →ₗ⁅k⁆ PointDerivation k H) s :=
  ⟨_, rfl⟩

end Equiv

end ComplementaryLemmas.HbarOperators
