/-
The trace form of a unitary ribbon category with positive dimensions.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.Other.Proofs.Lemmas.Category.Unitary.Decomposition
import Canon.Other.Proofs.Lemmas.Category.Unitary.Functor
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily

/-!
# The trace form of a unitary ribbon category

In a unitary fusion category with positive definite forms and a twist for which all simple
objects have positive dimensions the trace of `f ≫ f†` is a sum of squared norms with positive
weights.

## Main results

* `Canon.MonoidalUnitaryStructure.eq_zero_of_ribbonTrace_comp_dagger`: it vanishes only for
  `f = 0`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.MonoidalUnitaryStructure

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] {U : MonoidalUnitaryStructure C}

/-- The trace of `f ≫ f†` vanishes only for `f = 0`, when the forms are positive definite and the
dimensions positive. -/
theorem eq_zero_of_ribbonTrace_comp_dagger (hU : U.IsPositiveDefinite)
    (hp : HasPositiveDimensions C) {X Y : C} (f : X ⟶ Y)
    (h : TensorCat.ribbonTrace (TensorCat.otherTwist C) (f ≫ U.dagger f) = 0) : f = 0 := by
  classical
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (SimpleClass C)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
  have hrep := isSplittingFamily_simpleRep ℂ (C := C)
  have hs : IsSplittingFamily ℂ fun i => (e.symm i).rep :=
    { eq_zero := fun i j hij => hrep.eq_zero _ _ fun h => hij (e.symm.injective h)
      exists_smul := fun i => hrep.exists_smul _
      id_ne_zero := fun i => hrep.id_ne_zero _
      id_mem_span := fun Z => by
        refine Submodule.span_mono ?_ (hrep.id_mem_span Z)
        rintro g ⟨s, u, v, rfl⟩
        obtain ⟨i, rfl⟩ := e.symm.surjective s
        exact ⟨i, u, v, rfl⟩ }
  obtain ⟨ι, _, _, idx, u, htot, -⟩ := hU.exists_isometric_total hs X
  choose r hr hd using fun a => hp ((e.symm (idx a)).rep) inferInstance
  have hterm : ∀ a, TensorCat.ribbonTrace (TensorCat.otherTwist C)
      ((U.dagger (u a) ≫ u a) ≫ f ≫ U.dagger f) =
        (U.homInner (u a ≫ f) (u a ≫ f) * r a) • 𝟙 (𝟙_ C) := by
    intro a
    rw [Category.assoc, TensorCat.ribbonTrace_comm]
    have hua : (u a ≫ f ≫ U.dagger f) ≫ U.dagger (u a) =
        U.homInner (u a ≫ f) (u a ≫ f) • 𝟙 _ := by
      rw [← U.homInner_smul_id, U.dagger_comp]
      simp
    rw [hua, TensorCat.ribbonTrace_smul, mul_smul, ← hd a]
    refine congrArg _ ?_
    rw [← catTrace_id, RibbonCategory.catTrace_eq,
      TensorCat.ribbonTrace_eq_of_exactPairing _ _ ((e.symm (idx a)).repᘁ : C)]
    rfl
  have hsum : (∑ a, U.homInner (u a ≫ f) (u a ≫ f) * (r a : ℂ)) • 𝟙 (𝟙_ C) = 0 := by
    rw [Finset.sum_smul, ← h]
    conv_rhs => rw [← Category.id_comp (f ≫ U.dagger f), ← htot, Preadditive.sum_comp,
      TensorCat.ribbonTrace_sum]
    exact Finset.sum_congr rfl fun a _ => (hterm a).symm
  have hre := congrArg Complex.re
    ((HasScalarEnd_o.bijective_smul_id (k := ℂ) (X := 𝟙_ C)).1
      (hsum.trans (zero_smul ℂ _).symm))
  rw [Complex.re_sum, Complex.zero_re, Finset.sum_eq_zero_iff_of_nonneg] at hre
  · have hz : ∀ a, u a ≫ f = 0 := fun a => by
      by_contra hne
      have := hre a (Finset.mem_univ a)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        mul_eq_zero] at this
      exact this.elim (U.re_homInner_pos hU hne).ne' (hr a).ne'
    rw [← Category.id_comp f, ← htot, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun a _ => by rw [Category.assoc, hz a, Limits.comp_zero]
  · intro a _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    refine mul_nonneg ?_ (hr a).le
    by_cases hne : u a ≫ f = 0
    · rw [hne]
      exact (U.homCore hU _ Y).re_inner_nonneg _
    · exact (U.re_homInner_pos hU hne).le

end Canon.MonoidalUnitaryStructure
