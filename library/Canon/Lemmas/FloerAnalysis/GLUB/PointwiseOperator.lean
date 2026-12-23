import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Pointwise linear operators on `L^p`

A bounded measurable field of linear maps `K x : F → G` acts on `L^p` maps by `f ↦ (x ↦ K x (f x))`
with norm at most the bound of the field.  First order operators on maps of class `W^{1,p}`, kept
with their partial derivatives, and cutoffs act in this way.

## Main statements

* `FloerAnalysis.GLUB.exists_pointwise_operator`: the operator of a bounded field.
-/

open MeasureTheory
open scoped ENNReal

namespace FloerAnalysis.GLUB

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A measurable field of linear maps of norm at most `C` acts pointwise as an operator on `L^p`
of norm at most `C`. -/
theorem exists_pointwise_operator {K : α → F →L[ℝ] G} (hK : AEStronglyMeasurable K μ) {C : ℝ}
    (hC : 0 ≤ C) (hbd : ∀ᵐ x ∂μ, ‖K x‖ ≤ C) :
    ∃ T : Lp F p μ →L[ℝ] Lp G p μ, ‖T‖ ≤ C ∧ ∀ f, T f =ᵐ[μ] fun x => K x (f x) := by
  have hmem : ∀ f : Lp F p μ, MemLp (fun x => K x (f x)) p μ := fun f =>
    (Lp.memLp f).of_le_mul (c := C)
      ((ContinuousLinearMap.id ℝ (F →L[ℝ] G)).aestronglyMeasurable_comp₂ hK
        (Lp.aestronglyMeasurable f)) <| by
      filter_upwards [hbd] with x hx using ContinuousLinearMap.le_of_opNorm_le _ hx _
  let T : Lp F p μ →ₗ[ℝ] Lp G p μ :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        simp only [hx, Pi.add_apply, map_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        simp only [hx, Pi.smul_apply, map_smul] }
  have hT : ∀ f, T f =ᵐ[μ] fun x => K x (f x) := fun f => (hmem f).coeFn_toLp
  refine ⟨T.mkContinuous C fun f => ?_, T.mkContinuous_norm_le hC _, hT⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hT f, hbd] with x h₁ h₂
  rw [h₁]
  exact ContinuousLinearMap.le_of_opNorm_le _ h₂ _

end FloerAnalysis.GLUB
