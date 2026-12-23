import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartSection

/-!
# Injective maps to the structure bundle

An injective map from a bundle on two charts to the structure bundle, with values that generate the
functions at the boundary, is a divisor section of the dual bundle as soon as the functions modulo
its values are free on a family.  Products of such maps are maps out of the tensor product.

## Main definition

* `ClassicalLanglands.Picard.TwoChartCurve.Cosection.tensor`: products of maps.

## Main result

* `TwoChartCurve.Cosection.AvoidsBoundary.isDivisorSection`: the divisor section.
-/

noncomputable section

open scoped TensorProduct
open TensorProduct (dualDistrib)

universe u

namespace ClassicalLanglands.Picard

section Algebra

variable {B M N : Type*} [CommRing B] [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

/-- The values of a product of linear forms are the product of the ideals of their values. -/
theorem range_dualDistrib (f : Module.Dual B M) (g : Module.Dual B N) :
    LinearMap.range (dualDistrib B M N (f ⊗ₜ g)) =
      (LinearMap.range f : Ideal B) * LinearMap.range g := by
  refine le_antisymm ?_ (Ideal.mul_le.2 ?_)
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul m n => exact Ideal.mul_mem_mul ⟨m, rfl⟩ ⟨n, rfl⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨m ⊗ₜ n, rfl⟩

/-- The product of two injective linear forms is injective, if the second module is flat. -/
theorem injective_dualDistrib [Module.Flat B N] {f : Module.Dual B M} {g : Module.Dual B N}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (dualDistrib B M N (f ⊗ₜ g)) :=
  (TensorProduct.lid B B).injective.comp (TensorProduct.map_injective_of_flat_flat f g hf hg)

/-- The values at a linear form on a reflexive module of the forms on the dual module are the values
of the form. -/
theorem range_eval [Module.IsReflexive B M] (f : Module.Dual B M) :
    LinearMap.range (Module.Dual.eval B (Module.Dual B M) f) = LinearMap.range f := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨F, rfl⟩
    obtain ⟨m, rfl⟩ := (Module.evalEquiv B M).surjective F
    exact ⟨m, rfl⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨Module.evalEquiv B M m, rfl⟩

end Algebra

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

/-- If the functions modulo the values of an injective linear form are free on a family, then every
function is in exactly one way the sum of a combination of the family and a value. -/
theorem bijective_combinationEval {A M ι : Type u} [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module (R ⊗[k] A) M] [Module.IsReflexive (R ⊗[k] A) M] {f : Module.Dual (R ⊗[k] A) M}
    (hf : Function.Injective f) [Fintype ι] {b : ι → A}
    (hb : Function.Bijective (combination b (LinearMap.range f))) :
    Function.Bijective (combinationEval (k := k) (R := R) b f) := by
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun x ↦ ?_⟩
  · rintro ⟨a, F⟩ hz
    obtain ⟨m, rfl⟩ := (Module.evalEquiv (R ⊗[k] A) M).surjective F
    rw [combinationEval_apply] at hz
    obtain rfl : a = 0 := hb.1 (by
      rw [map_zero, combination_apply, Ideal.Quotient.eq_zero_iff_mem,
        eq_neg_of_add_eq_zero_left hz]
      exact neg_mem ⟨m, rfl⟩)
    have : m = 0 := hf (by simpa using hz)
    rw [this, map_zero]
    rfl
  · obtain ⟨a, ha⟩ := hb.2 (Ideal.Quotient.mk _ x)
    rw [combination_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at ha
    obtain ⟨m, hm⟩ := ha
    refine ⟨(a, -Module.evalEquiv (R ⊗[k] A) M m), ?_⟩
    rw [combinationEval_apply, LinearMap.neg_apply, show Module.evalEquiv _ M m f = _ from hm]
    abel

namespace TwoChartCurve.Cosection

variable {C : TwoChartCurve k} {N N' : C.Bundle R}

/-- The product of two maps to the structure bundle. -/
def tensor (ψ : Cosection N) (ψ' : Cosection N') : Cosection (N.tensor N') where
  map₀ := dualDistrib _ _ _ (ψ.map₀ ⊗ₜ ψ'.map₀)
  map₁ := dualDistrib _ _ _ (ψ.map₁ ⊗ₜ ψ'.map₁)
  map := dualDistrib _ _ _ (ψ.map ⊗ₜ ψ'.map)
  map_ι₀ (z : N.M₀ ⊗[R ⊗[k] C.A₀] N'.M₀) := by
    change dualDistrib _ _ _ (ψ.map ⊗ₜ ψ'.map)
      (N.isLocalChart₀.tensorMap N'.isLocalChart₀ z) =
        C.res₀ R (dualDistrib _ N.M₀ N'.M₀ (ψ.map₀ ⊗ₜ ψ'.map₀) z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul m x => simp [ψ.map_ι₀, ψ'.map_ι₀]
  map_ι₁ (z : N.M₁ ⊗[R ⊗[k] C.A₁] N'.M₁) := by
    change dualDistrib _ _ _ (ψ.map ⊗ₜ ψ'.map)
      (N.isLocalChart₁.tensorMap N'.isLocalChart₁ z) =
        C.res₁ R (dualDistrib _ N.M₁ N'.M₁ (ψ.map₁ ⊗ₜ ψ'.map₁) z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul m x => simp [ψ.map_ι₁, ψ'.map_ι₁]

theorem AvoidsBoundary.tensor {ψ : Cosection N} {ψ' : Cosection N'} (h : ψ.AvoidsBoundary)
    (h' : ψ'.AvoidsBoundary) : (ψ.tensor ψ').AvoidsBoundary where
  sup₀ := (congrArg (· ⊔ _) (range_dualDistrib ψ.map₀ ψ'.map₀)).trans
    (Ideal.isCoprime_iff_sup_eq.1 (.mul_left (Ideal.isCoprime_iff_sup_eq.2 h.sup₀)
      (Ideal.isCoprime_iff_sup_eq.2 h'.sup₀)))
  sup₁ := (congrArg (· ⊔ _) (range_dualDistrib ψ.map₁ ψ'.map₁)).trans
    (Ideal.isCoprime_iff_sup_eq.1 (.mul_left (Ideal.isCoprime_iff_sup_eq.2 h.sup₁)
      (Ideal.isCoprime_iff_sup_eq.2 h'.sup₁)))

theorem dual_ι₀ (ψ : Cosection N) : N.dual.ι₀ ψ.map₀ = ψ.map :=
  N.isLocalChart₀.hom_ext fun p ↦ (N.isLocalChart₀.dualMap_apply _ p).trans (ψ.map_ι₀ p).symm

theorem dual_ι₁ (ψ : Cosection N) : N.dual.ι₁ ψ.map₁ = ψ.map :=
  N.isLocalChart₁.hom_ext fun p ↦ (N.isLocalChart₁.dualMap_apply _ p).trans (ψ.map_ι₁ p).symm

/-- **An injective map to the structure bundle is a divisor section of the dual bundle.** -/
theorem AvoidsBoundary.isDivisorSection {ψ : Cosection N} (h : ψ.AvoidsBoundary)
    (hi : Function.Injective ψ.map) {ι : Type u} [Fintype ι] {b : ι → C.A}
    (hb : Function.Bijective (combination b (LinearMap.range ψ.map))) :
    N.dual.IsDivisorSection (ψ.map₀, -ψ.map₁) b where
  cech_eq_zero := (congrArg₂ (· + ·) ψ.dual_ι₀
    ((map_neg N.dual.ι₁ _).trans (congrArg _ ψ.dual_ι₁))).trans (add_neg_cancel _)
  sup₀ := (congrArg (· ⊔ _) (range_eval ψ.map₀)).trans h.sup₀
  sup₁ := (congrArg (· ⊔ _) ((range_eval (-ψ.map₁)).trans (LinearMap.range_neg _))).trans h.sup₁
  bijective := ψ.dual_ι₀ ▸ bijective_combinationEval hi hb

end TwoChartCurve.Cosection

end ClassicalLanglands.Picard
