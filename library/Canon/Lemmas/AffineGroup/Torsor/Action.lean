/-
The action of the points of a group on the points of a comodule algebra.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Points acting on points

For a comodule algebra `A` over a commutative bialgebra `H` and a commutative algebra `T` the
monoid `Hom(H, T)` acts on the set `Hom(A, T)` from the right, naturally in `T`.  This is the
functor of points of an action of `G = Spec H` on `Spec A`, and it turns identities between
algebra maps built from coactions into identities in a group.

* `RightComodule.IsAlgebraCoaction.act`: the action `x • g`.
* `RightComodule.IsAlgebraCoaction.act_act`, `RightComodule.IsAlgebraCoaction.act_one`: it is an
  action.
* `RightComodule.IsAlgebraCoaction.comp_act`: it is natural in `T`.
* `RightComodule.IsAlgebraCoaction.act_comp_of_isEquivariant`: equivariant maps commute with it.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace WithConv

variable {k H T : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing T] [Algebra k T]

/-- Composing a point of a Hopf algebra with the antipode gives a left inverse. -/
theorem comp_antipode_mul (f : WithConv (H →ₐ[k] T)) :
    toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom k H)) * f = 1 := by
  have h := congrArg (fun u : WithConv (H →ₐ[k] H) ↦ toConv (f.ofConv.comp u.ofConv))
    (AlgHom.antipode_id_cancel (R := k) (A := H))
  simp only [AlgHom.comp_convMul_distrib, toConv_ofConv, AlgHom.comp_id] at h
  rw [h]
  refine congrArg toConv (AlgHom.ext fun c ↦ ?_)
  simp

end WithConv

namespace RightComodule.IsAlgebraCoaction

variable {k H A B T T' : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
  {P : RightComodule k H A} {Q : RightComodule k H B}

/-- The action of a point of `Spec H` on a point of `Spec A`. -/
def act (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] T) (g : WithConv (H →ₐ[k] T)) : A →ₐ[k] T :=
  (Algebra.TensorProduct.lift x g.ofConv fun _ _ ↦ Commute.all _ _).comp hP.algHom

/-- The action of a point evaluates the coaction. -/
theorem act_apply (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] T) (g : WithConv (H →ₐ[k] T)) (a : A) :
    hP.act x g a =
      Algebra.TensorProduct.lift x g.ofConv (fun _ _ ↦ Commute.all _ _) (P.coact a) :=
  rfl

/-- The unit acts trivially. -/
@[simp]
theorem act_one (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] T) : hP.act x 1 = x := by
  refine AlgHom.ext fun a ↦ ?_
  conv_rhs => rw [← P.rid_lTensor_counit_coact a]
  rw [act_apply]
  induction P.coact a using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    simp [Algebra.smul_def, mul_comm]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- Acting twice is acting by the product. -/
theorem act_act (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] T) (g g' : WithConv (H →ₐ[k] T)) :
    hP.act (hP.act x g) g' = hP.act x (g * g') := by
  refine AlgHom.ext fun a ↦ ?_
  let Λ : A ⊗[k] (H ⊗[k] H) →ₐ[k] T := Algebra.TensorProduct.lift x
    (Algebra.TensorProduct.lift g.ofConv g'.ofConv fun _ _ ↦ Commute.all _ _)
    fun _ _ ↦ Commute.all _ _
  have h₁ : ∀ z : A ⊗[k] H,
      Algebra.TensorProduct.lift (hP.act x g) g'.ofConv (fun _ _ ↦ Commute.all _ _) z =
        Λ (TensorProduct.assoc k A H H (P.coact.rTensor H z)) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b c =>
      rw [Algebra.TensorProduct.lift_tmul, act_apply, LinearMap.rTensor_tmul]
      induction P.coact b using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, add_mul, add_tmul, hu, hv]
      | tmul d e => simp [Λ, mul_assoc]
  have h₂ : ∀ z : A ⊗[k] H, Λ ((comul (R := k) (A := H)).lTensor A z) =
      Algebra.TensorProduct.lift x (g * g').ofConv (fun _ _ ↦ Commute.all _ _) z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b c => simp [Λ, AlgHom.convMul_apply]
  rw [act_apply, h₁, P.assoc_rTensor_coact, h₂]
  rfl

/-- The action is natural in the algebra where the points take values. -/
theorem comp_act (hP : P.IsAlgebraCoaction) (φ : T →ₐ[k] T') (x : A →ₐ[k] T)
    (g : WithConv (H →ₐ[k] T)) :
    φ.comp (hP.act x g) = hP.act (φ.comp x) (toConv (φ.comp g.ofConv)) := by
  rw [act, act, ← AlgHom.comp_assoc]
  congr 1
  exact Algebra.TensorProduct.ext' fun a c ↦ by simp

/-- An equivariant algebra map commutes with the action of points. -/
theorem act_comp_of_isEquivariant (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction)
    {f : A →ₐ[k] B} (hf : P.IsEquivariant Q f.toLinearMap) (x : B →ₐ[k] T)
    (g : WithConv (H →ₐ[k] T)) : (hQ.act x g).comp f = hP.act (x.comp f) g := by
  refine AlgHom.ext fun a ↦ ?_
  rw [AlgHom.comp_apply, act_apply, act_apply, show Q.coact (f a) = _ from (hf.apply a).symm]
  induction P.coact a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul b c => simp

/-- The coaction is the action of the tautological point. -/
theorem algHom_eq_act (hP : P.IsAlgebraCoaction) :
    hP.algHom = hP.act (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H)
      (toConv Algebra.TensorProduct.includeRight) := by
  have h : Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H)
      Algebra.TensorProduct.includeRight (fun _ _ ↦ Commute.all _ _) = AlgHom.id k _ :=
    Algebra.TensorProduct.ext' fun a c ↦ by simp
  refine AlgHom.ext fun a ↦ ?_
  rw [act_apply]
  exact (DFunLike.congr_fun h (P.coact a)).symm

/-- Acting on an invariant does nothing. -/
theorem act_apply_of_mem_invariants (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] T)
    (g : WithConv (H →ₐ[k] T)) {a : A} (ha : a ∈ P.invariants) : hP.act x g a = x a := by
  rw [act_apply, mem_invariants.mp ha]
  simp

end RightComodule.IsAlgebraCoaction
