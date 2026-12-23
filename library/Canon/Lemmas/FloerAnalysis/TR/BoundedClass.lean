import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Bounded continuous families of linear maps act on `L^p`

* `FloerAnalysis.fibreApply`: pointwise application of bounded continuous families of linear maps.
* `FloerAnalysis.memLp_top_of_boundedContinuous`: a bounded continuous map is essentially bounded.
* `FloerAnalysis.toLpTop`: bounded continuous maps as essentially bounded ones.
* `FloerAnalysis.fibreMul`: multiplication of `L^p` maps by bounded continuous families of linear
  maps.
* `FloerAnalysis.coeFn_fibreMul`: multiplication is pointwise application almost everywhere.
-/

open Metric Set Filter MeasureTheory
open scoped BoundedContinuousFunction Topology ENNReal ContDiff

noncomputable section

namespace FloerAnalysis

universe u v

variable {α : Type v} [TopologicalSpace α]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Pointwise application of bounded continuous families of linear maps. -/
def fibreApply : (α →ᵇ V →L[ℝ] U) →L[ℝ] (α →ᵇ V) →L[ℝ] α →ᵇ U :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun (A : α →ᵇ V →L[ℝ] U) (h : α →ᵇ V) =>
        BoundedContinuousFunction.ofNormedAddCommGroup (fun x => A x (h x))
          (A.continuous.clm_apply h.continuous) (‖A‖ * ‖h‖) fun x =>
            ((A x).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm x) (h.norm_coe_le_norm x)
              (norm_nonneg _) (norm_nonneg A)))
      (fun A A' h => by ext; simp)
      (fun c A h => by ext; simp)
      (fun A h h' => by ext; simp)
      (fun c A h => by ext; simp))
    1 fun A h => by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      simpa using ((A x).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm x)
        (h.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

section Lp

variable [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [NormedSpace ℝ U] [Fact (1 ≤ p)] in
/-- A bounded continuous map is essentially bounded. -/
theorem memLp_top_of_boundedContinuous (f : α →ᵇ U) : MemLp f ∞ μ :=
  memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall f.norm_coe_le_norm)

variable (μ) in
/-- Bounded continuous maps as essentially bounded ones. -/
def toLpTop : (α →ᵇ U) →L[ℝ] Lp U ∞ μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_top_of_boundedContinuous f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp) }
    1 fun f => by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, eLpNorm_exponent_top]
      exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg f)
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall f.norm_coe_le_norm))

variable (μ p) in
/-- Multiplication of `L^p` maps by bounded continuous families of linear maps. -/
def fibreMul : (α →ᵇ V →L[ℝ] U) →L[ℝ] Lp V p μ →L[ℝ] Lp U p μ :=
  ((ContinuousLinearMap.id ℝ (V →L[ℝ] U)).holderL μ ∞ p p).comp (toLpTop μ)

/-- Multiplication is pointwise application almost everywhere. -/
theorem coeFn_fibreMul (M : α →ᵇ V →L[ℝ] U) (f : Lp V p μ) :
    fibreMul μ p M f =ᵐ[μ] fun x => M x (f x) := by
  refine ((ContinuousLinearMap.id ℝ (V →L[ℝ] U)).coeFn_holder (r := p) (toLpTop μ M) f).trans ?_
  filter_upwards [show toLpTop μ M =ᵐ[μ] M from MemLp.coeFn_toLp (memLp_top_of_boundedContinuous M)]
    with x hx
  simp [hx]

end Lp

end FloerAnalysis
