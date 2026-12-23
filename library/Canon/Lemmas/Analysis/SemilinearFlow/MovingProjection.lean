/-
Projections of bounded paths which move with the time.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Translates
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Projections of bounded paths which move with the time

Translations of bounded paths are continuous, but not smooth.  A finite-dimensional space of paths
has a projection which becomes a smooth family if it is moved along with the paths.

## Main results

* `SemilinearFlow.exists_movingProjection`: the projections.
-/

open Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsBddSmooth isBddSmooth_of_hasCompactSupport)
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace SemilinearFlow

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The integral of a bounded path over an interval, with a weight. -/
def moment (φ : X →L[ℝ] ℝ) (R : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ X) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (β : ℝ →ᵇ ℝ) (z : ℝ →ᵇ X) => ∫ t in -R..R, β t * φ (z t))
      (fun β β' z => by
        simp only [BoundedContinuousFunction.add_apply, add_mul]
        exact intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _))
      (fun c β z => by simp [mul_assoc])
      (fun β z z' => by
        simp only [BoundedContinuousFunction.add_apply, map_add, mul_add]
        exact intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _))
      fun c β z => by simp [mul_left_comm])
    (‖φ‖ * |R - -R|) fun β z => by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖β‖ * (‖φ‖ * ‖z‖))
        fun t _ => ?_).trans_eq (by ring)
      rw [norm_mul]
      exact mul_le_mul (β.norm_coe_le_norm t) ((φ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (z.norm_coe_le_norm t) (norm_nonneg φ))) (norm_nonneg _)
        (norm_nonneg β)

theorem moment_apply (φ : X →L[ℝ] ℝ) (R : ℝ) (β : ℝ →ᵇ ℝ) (z : ℝ →ᵇ X) :
    moment φ R β z = ∫ t in -R..R, β t * φ (z t) := rfl

/-- The smooth families of functionals which move with the paths. -/
private def movingForms (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Submodule ℝ (ℝ → (ℝ →ᵇ X) →L[ℝ] ℝ) where
  carrier := {m | ContDiff ℝ ∞ m ∧ ∀ᶠ τ in 𝓝 0, ∀ z, m τ (translate z τ) = m 0 z}
  add_mem' := fun ⟨h, h'⟩ ⟨k, k'⟩ => ⟨h.add k, by
    filter_upwards [h', k'] with τ h1 h2 z
    exact congrArg₂ (· + ·) (h1 z) (h2 z)⟩
  zero_mem' := ⟨contDiff_const, .of_forall fun _ _ => rfl⟩
  smul_mem' := fun c m ⟨h, h'⟩ => ⟨h.const_smul c, by
    filter_upwards [h'] with τ h1 z
    exact congrArg (c * ·) (h1 z)⟩

/-- These functionals separate the paths. -/
private theorem exists_mem_movingForms {z : ℝ →ᵇ X} (hz : z ≠ 0) :
    ∃ m ∈ movingForms X, m 0 z ≠ 0 := by
  by_contra! h
  refine hz (DFunLike.ext _ _ fun t =>
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ => ?_)
  have h1 : Continuous fun t => φ (z t) := by fun_prop
  refine congrFun ((h1.ae_eq_iff_eq MeasureTheory.volume continuous_const).1
    (ae_eq_zero_of_integral_contDiff_smul_eq_zero h1.locallyIntegrable fun β hβ hβc => ?_)) t
  obtain ⟨C, hC⟩ := hβc.exists_bound_of_continuous hβ.continuous
  obtain ⟨R, hR⟩ := hβc.isCompact.isBounded.exists_norm_le
  set q : ℝ →ᵇ ℝ := .ofNormedAddCommGroup β hβ.continuous C hC
  have h2 (τ : ℝ) (hτ : |τ| < 1) (z : ℝ →ᵇ X) :
      moment φ (R + 1) (translate q τ) (translate z τ) = ∫ t, β t * φ (z t) := by
    rw [moment_apply, intervalIntegral.integral_eq_integral_of_support_subset]
    · exact MeasureTheory.integral_add_right_eq_self (fun t => β t * φ (z t)) τ
    · intro t ht
      have h3 := abs_le.1 (hR (t + τ) (subset_tsupport _ (left_ne_zero_of_mul ht)))
      have h4 := abs_lt.1 hτ
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have h3 (z : ℝ →ᵇ X) : moment φ (R + 1) (translate q 0) z = ∫ t, β t * φ (z t) := by
    rw [← h2 0 (by simp) z]
    congr 1
    ext t
    simp
  refine (h3 z).symm.trans (h (fun τ => moment φ (R + 1) (translate q τ)) ⟨?_, ?_⟩)
  · exact (moment φ (R + 1)).contDiff.comp (contDiff_translate fun j =>
      isBddSmooth_of_hasCompactSupport hβ hβc j)
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with τ hτ z
    rw [h2 τ (by simpa using hτ), h3]

/-- Functionals which separate the vectors span the dual space. -/
private theorem eq_top_of_separates {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {W : Submodule ℝ (Module.Dual ℝ V)}
    (h : ∀ v, (∀ ℓ ∈ W, ℓ v = 0) → v = 0) : W = ⊤ := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), (Submodule.eq_bot_iff _).2
    fun v hv => h v ((Submodule.mem_dualCoannihilator _).1 hv), Submodule.dualAnnihilator_bot]

/-- **Moving projections** to a finite-dimensional space of bounded paths. -/
theorem exists_movingProjection (K : Submodule ℝ (ℝ →ᵇ X)) [FiniteDimensional ℝ K] :
    ∃ M : ℝ → (ℝ →ᵇ X) →L[ℝ] K, ContDiff ℝ ∞ M ∧ (∀ z : K, M 0 z = z) ∧
      ∀ᶠ τ in 𝓝 0, ∀ z, M τ (translate z τ) = M 0 z := by
  -- every functional on the space is the value at zero of a moving family
  have h1 (ℓ : Module.Dual ℝ K) : ∃ m ∈ movingForms X, ∀ z : K, m 0 z = ℓ z := by
    let r : (ℝ → (ℝ →ᵇ X) →L[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ K :=
      { toFun := fun m => (m 0).toLinearMap ∘ₗ K.subtype
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h2 : (movingForms X).map r = ⊤ := eq_top_of_separates fun z hz => by
      by_contra h3
      obtain ⟨m, hm, h4⟩ := exists_mem_movingForms (z := (z : ℝ →ᵇ X)) (by simpa using h3)
      exact h4 (hz _ (Submodule.mem_map_of_mem hm))
    obtain ⟨m, hm, h3⟩ := h2 ▸ Submodule.mem_top (x := ℓ)
    exact ⟨m, hm, fun z => congrArg (· z) h3⟩
  let v := Module.finBasis ℝ K
  choose m hm hmv using fun i => h1 (v.coord i)
  refine ⟨fun τ => ∑ i, (m i τ).smulRight (v i), .sum fun i _ => ?_, fun z => ?_, ?_⟩
  · exact (hm i).1.smulRight contDiff_const
  · simp [hmv]
  · filter_upwards [eventually_all.2 fun i => (hm i).2] with τ hτ z
    simp [hτ]

end SemilinearFlow
