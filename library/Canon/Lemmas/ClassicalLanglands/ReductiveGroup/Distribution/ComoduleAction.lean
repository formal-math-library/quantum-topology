/-
The action of distributions at the unit on comodules.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Separation
import Canon.Lemmas.Hopf.ComoduleRep
import Canon.Lemmas.InvariantTheory.Comodule.Basic

/-!
# Distributions acting on comodules

A linear form `φ` on the functions of `G = Spec H` acts on a comodule `M` as `(id ⊗ φ) ∘ coact`.
This is a homomorphism of algebras, so the Lie algebra acts.  The coaction intertwines the action
on `M` with the translations of the second factor of `M ⊗ H`.  For a connected group in
characteristic zero the subspaces stable under the Lie algebra are the subcomodules.

## Main results

* `RightComodule.convAction`: the homomorphism `H^* → End M`.
* `RightComodule.lieAction`: the action of the Lie algebra.
* `RightComodule.coact_convAction`: the intertwining.
* `RightComodule.isStable_iff_forall_lieAction`: subcomodules and Lie submodules.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace RightComodule

open HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  (P : RightComodule k H M) (Q : RightComodule k H N)

/-- The action of the convolution algebra of linear forms on a comodule. -/
def convAction : WithConv (H →ₗ[k] k) →ₐ[k] Module.End k M :=
  Hopf.Dual.comoduleRep P.coact P.coassoc P.coact_counit

/-- A linear form acts as the Reynolds operator of the form. -/
theorem convAction_eq_reynolds (φ : WithConv (H →ₗ[k] k)) :
    P.convAction φ = P.reynolds φ.ofConv :=
  rfl

/-- The action of a linear form at an element. -/
theorem convAction_apply (φ : WithConv (H →ₗ[k] k)) (m : M) :
    P.convAction φ m = TensorProduct.rid k M (φ.ofConv.lTensor M (P.coact m)) :=
  rfl

/-- Equivariant maps commute with the action. -/
theorem IsEquivariant.convAction_apply {P : RightComodule k H M} {Q : RightComodule k H N}
    {f : M →ₗ[k] N} (hf : P.IsEquivariant Q f) (φ : WithConv (H →ₗ[k] k)) (m : M) :
    f (P.convAction φ m) = Q.convAction φ (f m) :=
  hf.reynolds_apply φ.ofConv m

/-- The action of the Lie algebra on a comodule. -/
def lieAction : PointDerivation k H →ₗ⁅k⁆ Module.End k M :=
  (P.convAction : WithConv (H →ₗ[k] k) →ₗ⁅k⁆ Module.End k M).comp
    (PointDerivation.toConvLieHom k H)

/-- The Lie algebra acts through its linear forms. -/
theorem lieAction_apply (ξ : PointDerivation k H) :
    P.lieAction ξ = P.convAction (toConv (PointDerivation.toForm k H ξ)) :=
  rfl

/-- The action of the enveloping algebra is through the distributions. -/
theorem convAction_distribution_ι (ξ : PointDerivation k H) :
    P.convAction (distribution k H (UniversalEnvelopingAlgebra.ι k ξ)) = P.lieAction ξ := by
  rw [distribution_ι, lieAction_apply]

/-- The coaction intertwines the action with the translation of the second factor. -/
theorem coact_convAction (φ : WithConv (H →ₗ[k] k)) (m : M) :
    P.coact (P.convAction φ m) = (formTranslate k H φ).lTensor M (P.coact m) := by
  rw [convAction_apply]
  have h₁ : P.coact (TensorProduct.rid k M (φ.ofConv.lTensor M (P.coact m))) =
      TensorProduct.rid k (M ⊗[k] H)
        (φ.ofConv.lTensor (M ⊗[k] H) (P.coact.rTensor H (P.coact m))) :=
    (rid_lTensor_rTensor P.coact φ.ofConv (P.coact m)).symm
  rw [h₁, rid_lTensor_tensor, assoc_rTensor_coact, ← LinearMap.lTensor_comp_apply]
  rfl

/-- The coaction of a comodule is injective. -/
theorem coact_injective : Function.Injective P.coact := fun a b h ↦ by
  rw [← P.rid_lTensor_counit_coact a, ← P.rid_lTensor_counit_coact b, h]

/-- The regular comodule is acted on by translations. -/
theorem convAction_self (φ : WithConv (H →ₗ[k] k)) :
    (RightComodule.self k H).convAction φ = formTranslate k H φ :=
  rfl

/-- A subcomodule is stable under the action. -/
theorem IsStable.convAction_mem {P : RightComodule k H M} {W : Submodule k M}
    (hW : P.IsStable W) (φ : WithConv (H →ₗ[k] k)) {m : M} (hm : m ∈ W) :
    P.convAction φ m ∈ W := by
  obtain ⟨y, hy⟩ := hW m hm
  rw [P.convAction_apply, ← hy, rid_lTensor_rTensor]
  exact Submodule.coe_mem _

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- On a connected group the subcomodules are the subspaces stable under the Lie algebra. -/
theorem isStable_iff_forall_lieAction (W : Submodule k M) :
    P.IsStable W ↔ ∀ ξ, ∀ m ∈ W, P.lieAction ξ m ∈ W := by
  refine ⟨fun h ξ m hm ↦ h.convAction_mem _ hm, fun h m hm ↦ ?_⟩
  have hu : ∀ u, ∀ x ∈ W, P.convAction (distribution k H u) x ∈ W := by
    intro u
    induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction k (PointDerivation k H) with
    | hr r =>
      intro x hx
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
      exact W.smul_mem r hx
    | hι ξ =>
      intro x hx
      rw [convAction_distribution_ι]
      exact h ξ x hx
    | hmul a b ha hb =>
      intro x hx
      rw [map_mul, map_mul]
      exact ha _ (hb x hx)
    | hadd a b ha hb =>
      intro x hx
      rw [map_add, map_add, LinearMap.add_apply]
      exact W.add_mem (ha x hx) (hb x hx)
  rw [← LinearMap.exact_iff.1 (rTensor_exact H (LinearMap.exact_subtype_mkQ W)
    W.mkQ_surjective), LinearMap.mem_ker]
  classical
  let b := Module.Basis.ofVectorSpace k (M ⧸ W)
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i ↦ ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine eq_zero_of_forall_distribution_eq_zero (k := k) fun u ↦ ?_
  have key : ∀ z : (M ⧸ W) ⊗[k] H, (distribution k H u).ofConv
      (TensorProduct.equivFinsuppOfBasisLeft b z i) =
        b.repr (TensorProduct.rid k _ ((distribution k H u).ofConv.lTensor _ z)) i := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul q a =>
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
      simp [Finsupp.mapRange_apply, mul_comm]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  rw [key, rid_lTensor_rTensor, ← convAction_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero W).2 (hu u m hm), map_zero, Finsupp.zero_apply]

end RightComodule
