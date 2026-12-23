/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Reductive
import Canon.Lemmas.LanglandsTheory.LoopPosition.GroupExtension
import Canon.Lemmas.FurtherProofs.CurveTorsor.FixedSection
import Canon.Lemmas.SatakeTheory.Parabolic.Standard

/-!
# Reductive groups after an extension of the field

A root decomposition of the Lie algebra of a group over a field gives one over every larger field,
and a connected reductive group stays reductive over every larger algebraically closed field.

## Main definitions

* `HopfAlgebra.RootDecomposition.extension`: the root decomposition over the larger field.

## Main results

* `HopfAlgebra.IsReductive.extension`: the group over the larger field is reductive.
-/

noncomputable section

open CurveTorsor
open scoped TensorProduct

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] (K : Type u) [Field K] [Algebra k K] (φ : H →ₐc[k] AddMonoidAlgebra k X)

/-- The vectors of a torus after an extension of the field. -/
theorem torusLie_extensionTorus (l : X →+ k) :
    torusLie (extensionTorus K φ) ((algebraMap k K : k →+ K).comp l) = extend K (torusLie φ l) :=
  lie_ext fun a ↦ by
    rw [toForm_torusLie, toForm_extend, toForm_torusLie, extensionTorus_tmul, one_smul]
    induction φ a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
    | single x c =>
      rw [characterForm_single, coefficientsHom, AddMonoidAlgebra.lift_single,
        AddMonoidAlgebra.of_apply, AddMonoidAlgebra.smul_single, characterForm_single]
      simp [Algebra.smul_def]

variable {φ} in
/-- The torus after an extension of the field is closed. -/
theorem surjective_extensionTorus (hφ : Function.Surjective φ) :
    Function.Surjective (extensionTorus K φ) := by
  intro f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    exact ⟨a + b, map_add _ _ _⟩
  | single x c =>
    obtain ⟨a, ha⟩ := hφ (AddMonoidAlgebra.single x 1)
    exact ⟨c ⊗ₜ a, by rw [extensionTorus_tmul, ha, coefficientsHom_single]; simp⟩

/-- Additive maps to an extension of the field are combinations of additive maps to the field. -/
theorem mem_span_range_comp [Module.Free ℤ X] [Module.Finite ℤ X] (l : X →+ K) :
    l ∈ Submodule.span K (Set.range fun l : X →+ k ↦ (algebraMap k K : k →+ K).comp l) := by
  let b := Module.Free.chooseBasis ℤ X
  have h : l = ∑ j, l (b j) • (algebraMap k K : k →+ K).comp
      ((Int.castAddHom k).comp (b.coord j).toAddMonoidHom) := by
    refine AddMonoidHom.ext fun x ↦ ?_
    conv_lhs => rw [← b.sum_repr x, map_sum]
    rw [AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
    simp
  rw [h]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

variable {φ} {ι Y : Type*} [AddCommGroup Y] {R : RootDatum ι X Y}

/-- A root decomposition after an extension of the field. -/
def RootDecomposition.extension [Algebra.FiniteType k H] [Module.Free ℤ X] [Module.Finite ℤ X]
    (F : RootDecomposition φ R) : RootDecomposition (extensionTorus K φ) R where
  rootVec i := extend K (F.rootVec i)
  surjective := surjective_extensionTorus K F.surjective
  rootVec_ne_zero i := (linearIndependent_extend K (b := fun _ : Unit ↦ F.rootVec i)
    (.of_subsingleton () (F.rootVec_ne_zero i))).ne_zero ()
  lie_torus l i := by
    have hl := mem_span_range_comp (k := k) K l
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨l, rfl⟩ := hl
      rw [torusLie_extensionTorus, ← extend_lie, F.lie_torus, extend_smul]
      rfl
    | zero => rw [← torusLieHom_apply, map_zero, zero_lie, AddMonoidHom.zero_apply, zero_smul]
    | add l l' _ _ hl hl' =>
      rw [← torusLieHom_apply, map_add, torusLieHom_apply, torusLieHom_apply, add_lie, hl, hl',
        AddMonoidHom.add_apply, add_smul]
    | smul c l _ hl =>
      rw [← torusLieHom_apply, map_smul, torusLieHom_apply, smul_lie, hl, smul_smul]
      rfl
  lie_neg i := by
    rw [← extend_lie, F.lie_neg, ← torusLie_extensionTorus]
    congr 1
    ext x
    simp [corootMap_apply]
  span_eq_top := by
    rw [eq_top_iff, ← span_range_extend]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ξ, rfl⟩
    obtain ⟨_, ⟨l, rfl⟩, η, hη, rfl⟩ := Submodule.mem_sup.1
      (F.span_eq_top.ge (Submodule.mem_top (x := ξ)))
    rw [extend_add]
    refine add_mem (Submodule.mem_sup_left ⟨_, torusLie_extensionTorus K φ l⟩)
      (Submodule.mem_sup_right ?_)
    induction hη using Submodule.span_induction with
    | mem η hη =>
      obtain ⟨i, rfl⟩ := hη
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero =>
      rw [← zero_smul k (0 : PointDerivation k H), extend_smul, map_zero, zero_smul]
      exact zero_mem _
    | add η η' _ _ h h' => exact extend_add K η η' ▸ add_mem h h'
    | smul c η _ h => exact extend_smul K c η ▸ Submodule.smul_mem _ _ h

/-- **A connected reductive group stays reductive** after an extension of algebraically closed
fields. -/
theorem IsReductive.extension [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [IsAlgClosed K] (hH : IsReductive k H) :
    IsReductive K (K ⊗[k] H) := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := connectedSpace_tensorProduct k H K
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition hφ fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax hξ
  obtain ⟨b, -⟩ := SatakeTheory.Parabolic.exists_base_nonneg (R := R) 0
  exact (F.extension K).isReductive b

end HopfAlgebra
