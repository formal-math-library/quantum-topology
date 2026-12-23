/-
The unitary groups of position and momentum on L²(ℝ^n).
-/
import Canon.Analysis.UnitaryGroup
import Canon.Analysis.UnitaryGroup.Schrodinger
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Phases and translations on `L²(ℝ^I)`

## Main results

* `Schrodinger.unitaryGroup_phase_translation`: `t ↦ exp (i (t φ + t² c)) f (· + t v)` is a strongly
  continuous unitary group whenever `φ v = 2 c`.
* `Schrodinger.unitaryGroup_positionGroup`, `Schrodinger.unitaryGroup_momentumGroup`.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Schrodinger

variable {I : Type*} [Fintype I]

/-- A phase multiplies almost everywhere. -/
theorem coeFn_phase (g : C(I → ℝ, ℝ)) (f : L2 I) :
    (phase g f : (I → ℝ) → ℂ) =ᵐ[volume] fun x => Complex.exp ((g x : ℂ) * Complex.I) * f x := by
  filter_upwards [Lp.coeFn_circleMul_apply (Circle.exp.comp g) f] with x hx
  exact hx

/-- A translation shifts the argument almost everywhere. -/
theorem coeFn_translation (v : I → ℝ) (f : L2 I) :
    (translation v f : (I → ℝ) → ℂ) =ᵐ[volume] fun x => f (x + v) :=
  Lp.coeFn_compMeasurePreserving f _

/-- Phases are isometries. -/
theorem norm_phase_apply (g : C(I → ℝ, ℝ)) (f : L2 I) : ‖phase g f‖ = ‖f‖ :=
  (Lp.circleMul (Circle.exp.comp g)).norm_map f

/-- Translations are isometries. -/
theorem norm_translation_apply (v : I → ℝ) (f : L2 I) : ‖translation v f‖ = ‖f‖ :=
  LinearIsometry.norm_map _ f

/-- Translations depend strongly continuously on the vector. -/
theorem continuous_translation_apply (f : L2 I) :
    Continuous fun v : I → ℝ => translation v f := by
  have hg : Continuous fun v : I → ℝ => (⟨fun x => x + v, by fun_prop⟩ : C(I → ℝ, I → ℝ)) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (show Continuous fun p : (I → ℝ) × (I → ℝ) => p.2 + p.1 by fun_prop)
  exact (continuous_const (y := f)).compMeasurePreservingLp hg
    (fun v => measurePreserving_add_right volume v) ENNReal.ofNat_ne_top

/-- Translation and phase combine to a unitary group: for a linear form `φ` and a vector `v` with
`φ v = 2 c` the operators `f ↦ exp (i (t φ + t² c)) f (· + t v)` satisfy the group law. -/
theorem unitaryGroup_phase_translation (φ : (I → ℝ) →L[ℝ] ℝ) (v : I → ℝ) (c : ℝ)
    (hc : φ v = 2 * c) :
    UnitaryGroup fun t : ℝ =>
      phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩ * translation (t • v) where
  map_zero := by
    ext f : 1
    refine Lp.ext ?_
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    filter_upwards [coeFn_phase ⟨fun x => 0 * φ x + 0 ^ 2 * c, by fun_prop⟩
      (translation ((0 : ℝ) • v) f), coeFn_translation ((0 : ℝ) • v) f] with x h1 h2
    rw [h1, h2]
    simp
  map_add s t := by
    ext f : 1
    refine Lp.ext ?_
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hq := (measurePreserving_add_right volume (s • v)).quasiMeasurePreserving
    filter_upwards [coeFn_phase ⟨fun x => (s + t) * φ x + (s + t) ^ 2 * c, by fun_prop⟩
        (translation ((s + t) • v) f), coeFn_translation ((s + t) • v) f,
      coeFn_phase ⟨fun x => s * φ x + s ^ 2 * c, by fun_prop⟩
        (translation (s • v) (phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩
          (translation (t • v) f))),
      coeFn_translation (s • v) (phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩
          (translation (t • v) f)),
      hq.ae_eq_comp (coeFn_phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩
        (translation (t • v) f)),
      hq.ae_eq_comp (coeFn_translation (t • v) f)] with x h1 h2 h3 h4 h5 h6
    simp only [Function.comp_apply] at h5 h6
    rw [h1, h2, h3, h4, h5, h6, ← mul_assoc, ← Complex.exp_add, add_assoc x, ← add_smul]
    congr 2
    simp only [ContinuousMap.coe_mk, map_add, map_smul, smul_eq_mul, hc]
    push_cast
    ring
  norm_map t f := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, norm_phase_apply,
      norm_translation_apply]
  continuous f := by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    have h1 : Continuous fun t : ℝ => translation (t • v) f :=
      (continuous_translation_apply f).comp (continuous_id.smul continuous_const)
    have h2 : ∀ g : L2 I, Continuous fun t : ℝ =>
        phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩ g := fun g =>
      Lp.continuous_circleMul
        (h := fun t : ℝ => Circle.exp.comp ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩)
        (fun x => Circle.exp.continuous.comp
          (by fun_prop : Continuous fun t : ℝ => t * φ x + t ^ 2 * c)) g
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ t : ℝ,
        ‖phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩ (translation (t • v) f) -
          phase ⟨fun x => t₀ * φ x + t₀ ^ 2 * c, by fun_prop⟩ (translation (t₀ • v) f)‖ ≤
        ‖translation (t • v) f - translation (t₀ • v) f‖ +
          ‖phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩ (translation (t₀ • v) f) -
            phase ⟨fun x => t₀ * φ x + t₀ ^ 2 * c, by fun_prop⟩ (translation (t₀ • v) f)‖ := by
      intro t
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩ (translation (t₀ • v) f)) _).trans
          (add_le_add ?_ le_rfl)
      rw [← map_sub, norm_phase_apply]
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    have l1 := tendsto_iff_norm_sub_tendsto_zero.1 (h1.tendsto t₀)
    have l2 := tendsto_iff_norm_sub_tendsto_zero.1 ((h2 (translation (t₀ • v) f)).tendsto t₀)
    simpa using l1.add l2

/-- The position operators generate unitary groups. -/
theorem unitaryGroup_positionGroup (i : I) : UnitaryGroup (positionGroup i) := by
  have h := unitaryGroup_phase_translation (ContinuousLinearMap.proj i) (0 : I → ℝ) 0 (by simp)
  refine (funext fun t => ?_ : _ = positionGroup i) ▸ h
  have ht : translation (t • (0 : I → ℝ)) = (1 : L2 I →L[ℂ] L2 I) := by
    ext f : 1
    refine Lp.ext ?_
    filter_upwards [coeFn_translation (t • (0 : I → ℝ)) f] with x hx
    rw [hx]
    simp
  rw [ht, mul_one, positionGroup]
  congr 1
  ext x
  simp

/-- The momentum operators generate unitary groups. -/
theorem unitaryGroup_momentumGroup [DecidableEq I] (i : I) : UnitaryGroup (momentumGroup i) := by
  have h := unitaryGroup_phase_translation (0 : (I → ℝ) →L[ℝ] ℝ)
    (Pi.single i (1 / (2 * Real.pi))) 0 (by simp)
  refine (funext fun t => ?_ : _ = momentumGroup i) ▸ h
  have hp : ∀ g : C(I → ℝ, ℝ), (∀ x, g x = 0) → phase g = (1 : L2 I →L[ℂ] L2 I) := fun g hg => by
    ext f : 1
    refine Lp.ext ?_
    filter_upwards [coeFn_phase g f] with x hx
    rw [hx, hg]
    simp
  rw [hp _ (fun x => by simp), one_mul, momentumGroup, ← Pi.single_smul, smul_eq_mul,
    mul_one_div]

end Schrodinger
