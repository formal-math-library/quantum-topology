import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.EulerClass
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists

/-!
# The genus of a curve on two charts

The first cohomology of the structure sheaf of a smooth projective curve is the cokernel of the
Čech map of the structure bundle of a pair of charts.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.finrank_cohomologyModule_unit`.
-/

universe w w' u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ClassicalLanglands.CurveBridge
open scoped TensorProduct

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [IsSmoothProjectiveCurve f] [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]

/-- The dimension of `H¹(X, 𝒪)` is the genus of the two-chart curve of a cover. -/
theorem finrank_cohomologyModule_unit (C : TwoChartCover f) :
    Module.finrank (CommRingCat.of k)
        (Scheme.Modules.cohomologyModule f (SheafOfModules.unit X.ringCatSheaf) 1) =
      (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1 := by
  have : X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from f]; infer_instance⟩
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let := Scheme.Modules.sectionsModuleOver f O
  let T := TwoChartCurve.Bundle.trivial C.toTwoChartCurve k
  let φ : T.M ≃ₗ[k] Γ(O, C.U₀ ⊓ C.U₁) :=
    { (TensorProduct.lid k C.toTwoChartCurve.A).toAddEquiv with
      map_smul' := fun c z ↦ (map_smul (TensorProduct.lid k C.toTwoChartCurve.A) c z).trans
        (Algebra.smul_def c _) }
  have h₀ : ∀ p, TensorProduct.lid k C.toTwoChartCurve.A (C.toTwoChartCurve.res₀ k p) =
      C.toTwoChartCurve.i₀ (TensorProduct.lid k C.toTwoChartCurve.A₀ p) := fun p ↦ by
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul c a => simp
  have h₁ : ∀ p, TensorProduct.lid k C.toTwoChartCurve.A (C.toTwoChartCurve.res₁ k p) =
      C.toTwoChartCurve.i₁ (TensorProduct.lid k C.toTwoChartCurve.A₁ p) := fun p ↦ by
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul c a => simp
  have hrange : (LinearMap.range T.cech).map φ.toLinearMap =
      LinearMap.range (Scheme.Modules.twoCechDiff f O C.U₀ C.U₁) := by
    have key : ∀ (p : k ⊗[k] C.toTwoChartCurve.A₀) (q : k ⊗[k] C.toTwoChartCurve.A₁),
        TensorProduct.lid k C.toTwoChartCurve.A
            (C.toTwoChartCurve.res₀ k p + C.toTwoChartCurve.res₁ k q) =
          C.toTwoChartCurve.i₀ (TensorProduct.lid k C.toTwoChartCurve.A₀ p) -
            C.toTwoChartCurve.i₁ (-TensorProduct.lid k C.toTwoChartCurve.A₁ q) := fun p q ↦ by
      rw [map_add, h₀, h₁, map_neg, sub_neg_eq_add]
    ext z
    constructor
    · rintro ⟨_, ⟨⟨(p : k ⊗[k] C.toTwoChartCurve.A₀), (q : k ⊗[k] C.toTwoChartCurve.A₁)⟩, rfl⟩,
        rfl⟩
      exact ⟨(TensorProduct.lid k C.toTwoChartCurve.A₀ p,
        -TensorProduct.lid k C.toTwoChartCurve.A₁ q), (key p q).symm⟩
    · rintro ⟨⟨(a : C.toTwoChartCurve.A₀), (b : C.toTwoChartCurve.A₁)⟩, rfl⟩
      refine ⟨_, ⟨((TensorProduct.lid k C.toTwoChartCurve.A₀).symm a,
        (TensorProduct.lid k C.toTwoChartCurve.A₁).symm (-b)), rfl⟩, ?_⟩
      have h := key ((TensorProduct.lid k C.toTwoChartCurve.A₀).symm a)
        ((TensorProduct.lid k C.toTwoChartCurve.A₁).symm (-b))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, neg_neg] at h
      exact h
  exact ((Submodule.Quotient.equiv _ _ φ hrange).trans
    (Scheme.Modules.cohomologyOneEquivTwoCechUnit f C.isAffineOpen₀ C.isAffineOpen₁
      C.sup_eq_top)).finrank_eq.symm

end ClassicalLanglands.Picard.TwoChartCover
