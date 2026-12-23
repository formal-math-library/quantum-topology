/-
Extending the constants of a curve field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.ConstantExtension
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Specialisation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Constant extensions exist

Over an algebraically closed `k₀` the tensor product of a field `K₀` with an extension `k` has no
zero divisors: a product zero would specialise to one in `K₀`.  Its field of fractions is the
constant extension.

## Main results

* `CurveField.Descent.isDomain_tensorProduct`, `CurveField.Descent.exists_constantExtension`.
-/

open scoped TensorProduct

namespace CurveField.Descent

universe u v w

/-- **The tensor product with a field over an algebraically closed field is a domain.** -/
theorem isDomain_tensorProduct (k₀ : Type*) (K₀ : Type*) (k : Type*) [Field k₀] [IsAlgClosed k₀]
    [Field K₀] [Field k] [Algebra k₀ K₀] [Algebra k₀ k] : IsDomain (k ⊗[k₀] K₀) := by
  classical
  have : Nontrivial (k ⊗[k₀] K₀) := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have hinj := Module.Flat.tensorProduct_mk_injective (R := k₀) K₀ k
    exact one_ne_zero (hinj (h.trans (TensorProduct.tmul_zero K₀ (1 : k)).symm))
  have : NoZeroDivisors (k ⊗[k₀] K₀) := ⟨fun {a b} hab => by
    let e := Module.Free.chooseBasis k₀ K₀
    obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight e).symm.surjective a
    obtain ⟨d, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight e).symm.surjective b
    by_contra! h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 fun h0 : c = 0 => h.1 (by rw [h0, map_zero])
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 fun h0 : d = 0 => h.2 (by rw [h0, map_zero])
    obtain ⟨A, φ, hA, hφ⟩ := exists_algHom_ne_zero k₀
      (c.support.image c ∪ d.support.image d) {c i, d j} (by simpa using And.intro hi hj)
    have hmem : ∀ (f : Module.Free.ChooseBasisIndex k₀ K₀ →₀ k),
        f.support.image f ⊆ c.support.image c ∪ d.support.image d → ∀ l, f l ∈ A := fun f hf l => by
      by_cases hl : l ∈ f.support
      · exact hA _ (hf (Finset.mem_image_of_mem f hl))
      · rw [Finsupp.notMem_support_iff.1 hl]
        exact zero_mem A
    let ι : A ⊗[k₀] K₀ →ₐ[k₀] k ⊗[k₀] K₀ := Algebra.TensorProduct.map A.val (AlgHom.id k₀ K₀)
    have hι : Function.Injective ι :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := K₀) A.val.toLinearMap
        Subtype.val_injective
    let Φ : A ⊗[k₀] K₀ →ₐ[k₀] K₀ := Algebra.TensorProduct.lift
      ((Algebra.ofId k₀ K₀).comp φ) (AlgHom.id k₀ K₀) fun _ _ => Commute.all _ _
    have hlift : ∀ (f : Module.Free.ChooseBasisIndex k₀ K₀ →₀ k) (hf : ∀ l, f l ∈ A) (l₀),
        f l₀ ∈ ({c i, d j} : Finset k) → ∃ z : A ⊗[k₀] K₀,
          ι z = (TensorProduct.equivFinsuppOfBasisRight e).symm f ∧ Φ z ≠ 0 := fun f hf l₀ hl₀ => by
      refine ⟨∑ l ∈ f.support, (⟨f l, hf l⟩ : A) ⊗ₜ[k₀] e l, ?_, fun h0 => ?_⟩
      · simp [ι, TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum]
      · simp only [Φ, map_sum, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
          Algebra.ofId_apply, AlgHom.id_apply, ← Algebra.smul_def] at h0
        have hne : f l₀ ≠ 0 := by
          rcases Finset.mem_insert.1 hl₀ with h' | h'
          · rwa [h']
          · rwa [Finset.mem_singleton.1 h']
        exact hφ ⟨f l₀, hf l₀⟩ hl₀
          (linearIndependent_iff'.1 e.linearIndependent _ _ h0 l₀ (Finsupp.mem_support_iff.2 hne))
    obtain ⟨x, hx, hx0⟩ := hlift c (hmem c Finset.subset_union_left) i (by simp)
    obtain ⟨y, hy, hy0⟩ := hlift d (hmem d Finset.subset_union_right) j (by simp)
    rw [← hx, ← hy, ← map_mul, ← map_zero ι] at hab
    exact mul_ne_zero hx0 hy0 (by rw [← map_mul, hι hab, map_zero])⟩
  exact NoZeroDivisors.to_isDomain _

/-- Fractions of the tensor product form a constant extension. -/
theorem isConstantExtension_of_isFractionRing (k₀ : Type*) (K₀ : Type*) (k : Type*) (F : Type*)
    [Field k₀] [Field K₀] [Field k] [Field F] [Algebra k₀ K₀] [Algebra k₀ k] [Algebra k F]
    [Algebra K₀ F] [Algebra (k ⊗[k₀] K₀) F] [IsScalarTower k (k ⊗[k₀] K₀) F]
    [IsFractionRing (k ⊗[k₀] K₀) F]
    (hright : ∀ y : K₀, algebraMap K₀ F y = algebraMap (k ⊗[k₀] K₀) F (1 ⊗ₜ y)) :
    IsConstantExtension k₀ K₀ k F := by
  refine ⟨fun u hu => ?_, ?_⟩
  · have h := (Module.Flat.linearIndependent_one_tmul (S := k) hu).map'
      (IsScalarTower.toAlgHom k (k ⊗[k₀] K₀) F).toLinearMap
      (LinearMap.ker_eq_bot.2 (IsFractionRing.injective (k ⊗[k₀] K₀) F))
    simp only [hright]
    exact h
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := k ⊗[k₀] K₀) z
    have hmem : ∀ a : k ⊗[k₀] K₀, algebraMap (k ⊗[k₀] K₀) F a ∈
        IntermediateField.adjoin k (Set.range (algebraMap K₀ F)) := fun a => by
      induction a using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul c y =>
        rw [show c ⊗ₜ[k₀] y = algebraMap k (k ⊗[k₀] K₀) c * (1 ⊗ₜ[k₀] y) by simp, map_mul,
          ← IsScalarTower.algebraMap_apply k (k ⊗[k₀] K₀) F]
        exact mul_mem (IntermediateField.algebraMap_mem _ c)
          (IntermediateField.subset_adjoin k _ ⟨y, hright y⟩)
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    exact div_mem (hmem a) (hmem b)

/-- **A curve field has a constant extension to every extension of its constants.** -/
theorem exists_constantExtension (k₀ : Type u) (K₀ : Type v) (k : Type w) [Field k₀]
    [IsAlgClosed k₀] [Field K₀] [Field k] [Algebra k₀ K₀] [Algebra k₀ k] :
    ∃ (K : Type (max w v)) (_ : Field K) (_ : Algebra k K) (_ : Algebra K₀ K) (_ : Algebra k₀ K)
      (_ : IsScalarTower k₀ k K) (_ : IsScalarTower k₀ K₀ K), IsConstantExtension k₀ K₀ k K := by
  have := isDomain_tensorProduct k₀ K₀ k
  let right : K₀ →ₐ[k₀] FractionRing (k ⊗[k₀] K₀) :=
    (IsScalarTower.toAlgHom k₀ (k ⊗[k₀] K₀) (FractionRing (k ⊗[k₀] K₀))).comp
      Algebra.TensorProduct.includeRight
  let : Algebra K₀ (FractionRing (k ⊗[k₀] K₀)) := right.toRingHom.toAlgebra
  have hT : IsScalarTower k₀ K₀ (FractionRing (k ⊗[k₀] K₀)) :=
    IsScalarTower.of_algebraMap_eq fun c => (right.commutes c).symm
  exact ⟨FractionRing (k ⊗[k₀] K₀), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hT, isConstantExtension_of_isFractionRing k₀ K₀ k _ fun _ => rfl⟩

end CurveField.Descent
