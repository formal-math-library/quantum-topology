/-
The Lie algebra acting on finite-dimensional representations of a connected group.
-/
import Canon.ClassicalLanglands.Representation.Weight
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction
import Canon.Lemmas.Comodule.CoeffSpan

/-!
# The Lie algebra acting on representations

For a connected affine algebraic group `Spec H` in characteristic zero a finite-dimensional
representation is known through the action of the Lie algebra: a subspace stable under it is
stable under every linear form, and a linear map commuting with it is a map of comodules.

## Main results

* `FDComod.act_mem_of_forall_lieAction`: stable subspaces.
* `FDComod.mem_homSubmodule_of_forall_lieAction`: maps of representations.
-/

noncomputable section

open scoped TensorProduct

open HopfAlgebra WithConv

universe u v

namespace FDComod

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] (M N : FDComod k H)

/-- A finite-dimensional comodule as a comodule structure on its space. -/
def toRightComodule : RightComodule k H M where
  coact := M.coact
  coassoc := M.coassoc
  coact_counit := LinearMap.ext fun v => by simp [M.counit_apply]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The action of the point derivations at the unit on a representation. -/
def lieAction : PointDerivation k H →ₗ⁅k⁆ Module.End k M :=
  M.toRightComodule.lieAction

/-- The Lie algebra acts through the linear forms of its elements. -/
theorem lieAction_apply (ξ : PointDerivation k H) :
    M.lieAction ξ = act (PointDerivation.toForm k H ξ) M :=
  rfl

/-- Every linear form acts as the form does on the comodule structure. -/
theorem convAction_toRightComodule (φ : H →ₗ[k] k) :
    M.toRightComodule.convAction (toConv φ) = act φ M :=
  rfl

/-- The differential and the action of the point derivations agree. -/
theorem differential_eq_lieAction :
    PointDerivation.differential M = M.lieAction :=
  rfl

/-- A map of representations commutes with the Lie algebra. -/
theorem lieAction_comm_of_mem_homSubmodule {f : M →ₗ[k] N} (hf : f ∈ homSubmodule M N)
    (ξ : PointDerivation k H) (v : M) : f (M.lieAction ξ v) = N.lieAction ξ (f v) :=
  LinearMap.congr_fun (act_comm (PointDerivation.toForm k H ξ) (ofHom f hf)) v

variable {M N}

/-- The linear forms whose action keeps a subspace stable see only its coefficients. -/
theorem act_mem_iff_forall_apply {W : Submodule k M} {v : M} (φ : H →ₗ[k] k) :
    act φ M v ∈ W ↔ ∀ η : M →ₗ[k] k, (∀ w ∈ W, η w = 0) → φ (coeffMap M η v) = 0 := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  simp only [Submodule.mem_dualAnnihilator, ← apply_act]

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- A subspace stable under the Lie algebra of a connected group is a subrepresentation. -/
theorem act_mem_of_forall_lieAction {W : Submodule k M}
    (hW : ∀ ξ, ∀ v ∈ W, M.lieAction ξ v ∈ W) (φ : H →ₗ[k] k) {v : M} (hv : v ∈ W) :
    act φ M v ∈ W :=
  ((M.toRightComodule.isStable_iff_forall_lieAction W).2 hW).convAction_mem (toConv φ) hv

/-- A linear map that commutes with the Lie algebra of a connected group is a map of
representations. -/
theorem mem_homSubmodule_of_forall_lieAction {f : M →ₗ[k] N}
    (hf : ∀ ξ v, f (M.lieAction ξ v) = N.lieAction ξ (f v)) : f ∈ homSubmodule M N := by
  have hu : ∀ u v, f (M.toRightComodule.convAction (distribution k H u) v) =
      N.toRightComodule.convAction (distribution k H u) (f v) := by
    intro u
    induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction k (PointDerivation k H) with
    | hr r =>
      intro v
      simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
    | hι ξ =>
      intro v
      simp only [RightComodule.convAction_distribution_ι]
      exact hf ξ v
    | hmul a b ha hb =>
      intro v
      simp only [map_mul, Module.End.mul_apply]
      rw [ha, hb]
    | hadd a b ha hb =>
      intro v
      simp only [map_add, LinearMap.add_apply]
      rw [ha, hb]
  have hcoeff : ∀ (η : N →ₗ[k] k) (v : M), coeffMap N η (f v) = coeffMap M (η ∘ₗ f) v := by
    intro η v
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_distribution_eq_zero (k := k) fun u => ?_
    rw [map_sub, ← apply_act, ← apply_act, LinearMap.comp_apply, ← convAction_toRightComodule,
      ← convAction_toRightComodule, toConv_ofConv, hu, sub_self]
  rw [mem_homSubmodule]
  refine LinearMap.ext fun v => ?_
  let b := Module.Free.chooseBasis k N
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
  have key : ∀ t : N ⊗[k] H, TensorProduct.equivFinsuppOfBasisLeft b t i =
      TensorProduct.lid k H ((b.coord i).rTensor H t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m a => simp [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul, Finsupp.mapRange_apply]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  rw [key, key, LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply]
  exact hcoeff (b.coord i) v

end FDComod
