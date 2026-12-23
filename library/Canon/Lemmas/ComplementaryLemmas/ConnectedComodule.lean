import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Separation

/-!
# The Lie algebra of a connected group determines its representations

Let `K = Spec H` be an affine algebraic group in characteristic zero, over a field that need not be
algebraically closed, with `H` a domain. A linear map between representations of any dimension that
commutes with the Lie algebra of `K` commutes with `K`. So a map of Lie algebras `ι : Lie K → 𝔤`
commutes with `K` as soon as the derivative of the action of `K` on `𝔤` is the bracket.

## Main results

* `ComplementaryLemmas.coact_apply_of_lieAction`: maps of representations.
* `ComplementaryLemmas.coact_eq_rTensor_adjointCoact`: maps from the adjoint representation.
-/

noncomputable section

universe u

open TensorProduct WithConv HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

variable {k : Type*} [Field k] [CharZero k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsDomain H]

/-- On a connected group the distributions at the unit separate the functions. -/
theorem eq_zero_of_distribution_eq_zero {f : H} (hf : ∀ u, (distribution k H u).ofConv f = 0) :
    f = 0 := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have h : f ∈ ⨅ n, RingHom.ker (Bialgebra.counitAlgHom k H) ^ n :=
    Ideal.mem_iInf.2 fun n => mem_pow_ker_counit_of_distribution_eq_zero hf n
  rwa [Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top _), Ideal.mem_bot] at h

/-- A linear map that commutes with the Lie algebra of a connected group commutes with the group. -/
theorem coact_apply_of_lieAction {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] {P : RightComodule k H M} {Q : RightComodule k H N} {f : M →ₗ[k] N}
    (hf : ∀ ξ m, f (P.lieAction ξ m) = Q.lieAction ξ (f m)) (m : M) :
    Q.coact (f m) = f.rTensor H (P.coact m) := by
  have hu : ∀ u m, f (P.convAction (distribution k H u) m) =
      Q.convAction (distribution k H u) (f m) := fun u => by
    induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction k (PointDerivation k H) with
    | hr r => simp
    | hι ξ => simpa only [RightComodule.convAction_distribution_ι] using hf ξ
    | hmul a b ha hb => simp [ha, hb]
    | hadd a b ha hb => simp [ha, hb]
  classical
  let b := Module.Basis.ofVectorSpace k N
  refine sub_eq_zero.1 <| (TensorProduct.equivFinsuppOfBasisLeft b).injective <|
    Finsupp.ext fun i => ?_
  rw [map_zero, Finsupp.zero_apply]
  refine eq_zero_of_distribution_eq_zero (k := k) fun u => ?_
  have key : ∀ z : N ⊗[k] H, (distribution k H u).ofConv
      (TensorProduct.equivFinsuppOfBasisLeft b z i) =
        b.repr (TensorProduct.rid k _ ((distribution k H u).ofConv.lTensor _ z)) i := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul q a =>
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
      simp [Finsupp.mapRange_apply, mul_comm]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  rw [key, map_sub, map_sub, RightComodule.rid_lTensor_rTensor, ← RightComodule.convAction_apply,
    ← RightComodule.convAction_apply, hu, sub_self, map_zero, Finsupp.zero_apply]

/-- A map from the Lie algebra of a connected group is equivariant if the derivative of the action
on the target is the bracket. -/
theorem coact_eq_rTensor_adjointCoact {k H : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [IsDomain H] {L : Type*} [LieRing L]
    [LieAlgebra k L] {P : RightComodule k H L} {ι : PointDerivation k H →ₗ⁅k⁆ L}
    (h : ∀ ξ x, ⁅ι ξ, x⁆ = P.lieAction ξ x) (ξ : PointDerivation k H) :
    P.coact (ι ξ) = (ι : PointDerivation k H →ₗ[k] L).rTensor H (adjointCoact k H ξ) :=
  coact_apply_of_lieAction (P := (adjointComodule k H).toRightComodule)
    (fun η θ => (congrArg ι (lieAction_adjointComodule η θ)).trans ((ι.map_lie η θ).trans (h η _))) ξ

end ComplementaryLemmas

end
