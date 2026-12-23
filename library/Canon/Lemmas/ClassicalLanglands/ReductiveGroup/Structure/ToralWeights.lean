/-
Weights of comodules for a toral subspace of the Lie algebra.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Jordan.LieAlgebra
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# Weights of a toral subspace

A subspace `t` of the Lie algebra of `G = Spec H` is toral when it is commutative and consists of
semisimple elements.  It acts diagonalisably on every comodule: the weight spaces indexed by the
linear forms on `t` are independent and span.

## Main results

* `HopfAlgebra.PointDerivation.IsToral`.
* `RightComodule.torusWeightSpace`, `RightComodule.iSup_torusWeightSpace`,
  `RightComodule.iSupIndep_torusWeightSpace`.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra.PointDerivation

variable {k : Type*} [Field k] [IsAlgClosed k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- A subspace of the Lie algebra is toral when it is commutative and consists of semisimple
elements. -/
structure IsToral (t : Submodule k (PointDerivation k H)) : Prop where
  /-- The bracket vanishes on the subspace. -/
  lie_eq_zero : ∀ ξ ∈ t, ∀ η ∈ t, ⁅ξ, η⁆ = 0
  /-- The elements are their own semisimple parts. -/
  semisimplePart_eq : ∀ ξ ∈ t, ξ.semisimplePart = ξ

end HopfAlgebra.PointDerivation

namespace RightComodule

open HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  (P : RightComodule k H M) (Q : RightComodule k H N)
  (t : Submodule k (PointDerivation k H))

/-- The weight space of a linear form `χ` on a subspace `t` of the Lie algebra: the vectors on
which every `ξ` in `t` acts as the scalar `χ ξ`. -/
def torusWeightSpace (χ : Module.Dual k t) : Submodule k M :=
  ⨅ ξ : t, (P.lieAction (ξ : PointDerivation k H)).eigenspace (χ ξ)

/-- Membership in a weight space. -/
theorem mem_torusWeightSpace {χ : Module.Dual k t} {m : M} :
    m ∈ P.torusWeightSpace t χ ↔
      ∀ ξ : t, P.lieAction (ξ : PointDerivation k H) m = χ ξ • m := by
  simp [torusWeightSpace]

/-- An equivariant map preserves weights. -/
theorem IsEquivariant.map_mem_torusWeightSpace {P : RightComodule k H M}
    {Q : RightComodule k H N} {f : M →ₗ[k] N} (hf : P.IsEquivariant Q f) {χ : Module.Dual k t}
    {m : M} (hm : m ∈ P.torusWeightSpace t χ) : f m ∈ Q.torusWeightSpace t χ := by
  rw [mem_torusWeightSpace] at hm ⊢
  intro ξ
  rw [lieAction_apply, ← hf.convAction_apply, ← lieAction_apply, hm, map_smul]

/-- The weight spaces are independent. -/
theorem iSupIndep_torusWeightSpace (ht : ∀ ξ ∈ t, ∀ η ∈ t, ⁅ξ, η⁆ = 0) :
    iSupIndep (P.torusWeightSpace t) := by
  let f : t → Module.End k M := fun ξ ↦ P.lieAction (ξ : PointDerivation k H)
  have hcomm : ∀ i j : t, Commute (f i) (f j) := fun i j ↦ by
    have h := congrArg P.lieAction (ht i i.2 j j.2)
    rw [LieHom.map_lie, map_zero, Ring.lie_def] at h
    exact sub_eq_zero.1 h
  have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    (fun i j φ ↦ Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
  refine (h.comp (f := fun χ : Module.Dual k t ↦ (χ : t → k)) DFunLike.coe_injective).mono
    fun χ ↦ ?_
  exact iInf_mono fun ξ ↦ Module.End.eigenspace_le_maxGenEigenspace

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]

/-- A semisimple element acts semisimply: generalised eigenvectors are eigenvectors. -/
theorem lieAction_apply_of_mem_maxGenEigenspace {ξ : PointDerivation k H}
    (hξ : ξ.semisimplePart = ξ) {μ : k} {m : M}
    (hm : m ∈ (P.lieAction ξ).maxGenEigenspace μ) : P.lieAction ξ m = μ • m := by
  have h := LinearMap.congr_fun (P.lieAction_semisimplePart ξ) m
  rwa [hξ, Module.End.semisimplePart_apply _ _ hm] at h

variable {t}

/-- A toral subspace acts diagonalisably on every comodule. -/
theorem iSup_torusWeightSpace (ht : PointDerivation.IsToral t) :
    ⨆ χ, P.torusWeightSpace t χ = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun m ↦ ?_
  obtain ⟨W, hmW, hWfin, hW⟩ := P.exists_finite_stable m
  let f : t → Module.End k W := fun ξ ↦
    (P.lieAction (ξ : PointDerivation k H)).restrict fun x hx ↦ hW.convAction_mem _ hx
  have hcomm : Pairwise fun i j ↦ Commute (f i) (f j) := fun i j _ ↦ by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have h := congrArg P.lieAction (ht.lie_eq_zero i i.2 j j.2)
    rw [LieHom.map_lie, map_zero, Ring.lie_def] at h
    exact LinearMap.congr_fun (sub_eq_zero.1 h) (x : M)
  have hm : (⟨m, hmW⟩ : W) ∈ ⨆ χ : t → k, ⨅ i, (f i).maxGenEigenspace (χ i) := by
    rw [Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
      hcomm fun i ↦ Module.End.iSup_maxGenEigenspace_eq_top _]
    trivial
  suffices h : ∀ x ∈ ⨆ χ : t → k, ⨅ i, (f i).maxGenEigenspace (χ i),
      (x : M) ∈ ⨆ χ, P.torusWeightSpace t χ from h _ hm
  intro x hx
  induction hx using Submodule.iSup_induction' with
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | mem χ y hy =>
    rw [Submodule.mem_iInf] at hy
    have heig : ∀ i : t, P.lieAction (i : PointDerivation k H) (y : M) = χ i • (y : M) := fun i ↦
      P.lieAction_apply_of_mem_maxGenEigenspace (ht.semisimplePart_eq i i.2)
        (Module.End.intertwine_mem_maxGenEigenspace (L := W.subtype) (fun v ↦ rfl) (hy i))
    rcases eq_or_ne (y : M) 0 with h0 | h0
    · rw [h0]
      exact Submodule.zero_mem _
    let χ' : Module.Dual k t :=
      { toFun := χ
        map_add' := fun a b ↦ smul_left_injective k h0 (by
          dsimp only
          rw [add_smul, ← heig, ← heig, ← heig, Submodule.coe_add, map_add, LinearMap.add_apply])
        map_smul' := fun c a ↦ smul_left_injective k h0 (by
          dsimp only
          rw [← heig, Submodule.coe_smul, map_smul, LinearMap.smul_apply, heig, smul_smul,
            RingHom.id_apply, smul_eq_mul]) }
    exact Submodule.mem_iSup_of_mem χ' ((P.mem_torusWeightSpace t).2 heig)

end RightComodule
