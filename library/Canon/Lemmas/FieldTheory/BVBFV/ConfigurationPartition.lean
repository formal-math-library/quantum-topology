/-
Integrals over configurations with other partitions of unity.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.PointFunction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightIntegral

/-!
# The partition of unity in an integral over configurations

An integral over configurations is computed with a partition of unity.  Every other one, on the
products of any charts, gives the same integrable forms and the same integral.

## Main results

* `BVBFV.isConfigurationIntegrable_iff_partition`: **the integrable forms.**
* `BVBFV.configurationIntegral_eq_sum_partition`: **the integral.**
-/

open MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {M N : Type} {F : (Fin k → M) → (Fin m → N) →
    (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
  {J : Type*} [Fintype J] {f : J → (Fin k → M) × (Fin m → N) → ℝ} {c : J → Fin k → M}
  {e : J → Fin m → N}

/-- The parts of a form for a partition of unity add up to the form. -/
private theorem sum_parts (hsum : ∀ z, ∑ j, f j z = 1) :
    (fun x y w => ∑ j, (f j (x, y) : ℂ) * F x y w) = F :=
  funext fun x => funext fun y => funext fun w => by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]

variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

omit [Fintype J] in
/-- They are forms that live in products of charts. -/
private theorem isTopForm_part (hF : IsTopForm F)
    (hsupp : ∀ j x y, ¬IsInCharts (n := n) (c j) (e j) x y → f j (x, y) = 0) (j : J) :
    IsTopForm (fun x y w => (f j (x, y) : ℂ) * F x y w) ∧
      ∀ x y, ¬IsInCharts (n := n) (c j) (e j) x y → ∀ w, (f j (x, y) : ℂ) * F x y w = 0 := by
  refine ⟨fun x y => ?_, fun x y h w => by rw [hsupp j x y h, Complex.ofReal_zero, zero_mul]⟩
  obtain ⟨Ω, hΩ⟩ := hF x y
  exact ⟨(f j (x, y) : ℂ) • Ω, fun w => congrArg (_ * ·) (hΩ w)⟩

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] {oM : Manifold.Orientation (𝓡∂ (n + 1)) M}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- **A form is integrable over configurations** if and only if, for some or every partition of
unity in products of charts, its parts are integrable in the coordinates. -/
theorem isConfigurationIntegrable_iff_partition (hF : IsTopForm F) (hf : ∀ j, Continuous (f j))
    (hsum : ∀ z, ∑ j, f j z = 1)
    (hsupp : ∀ j x y, ¬IsInCharts (n := n) (c j) (e j) x y → f j (x, y) = 0) :
    IsConfigurationIntegrable oM oN F ↔ ∀ j, IntegrableOn
      (chartCoefficient oM oN (fun x y w => f j (x, y) * F x y w) (c j) (e j))
        (configurationTarget (c j) (e j)) := by
  have h (j) := isConfigurationIntegrable_iff_chart (oM := oM) (oN := oN)
    (isTopForm_part hF hsupp j).1 (c j) (e j) (isTopForm_part hF hsupp j).2
  refine ⟨fun hi j => (h j).1 (hi.mul_continuous (hf j)), fun hi => ?_⟩
  rw [← sum_parts (F := F) hsum]
  exact (configurationIntegral_finsetSum _ _ fun j _ => (h j).2 (hi j)).1

/-- **The integral over configurations** is the sum of the integrals of the parts of the form in the
coordinates, for every partition of unity in products of charts. -/
theorem configurationIntegral_eq_sum_partition (hF : IsTopForm F)
    (hi : IsConfigurationIntegrable oM oN F) (hf : ∀ j, Continuous (f j))
    (hsum : ∀ z, ∑ j, f j z = 1)
    (hsupp : ∀ j x y, ¬IsInCharts (n := n) (c j) (e j) x y → f j (x, y) = 0) :
    configurationIntegral oM oN F = ∑ j, ∫ u in configurationTarget (c j) (e j),
      chartCoefficient oM oN (fun x y w => f j (x, y) * F x y w) (c j) (e j) u := by
  have h := (configurationIntegral_finsetSum Finset.univ _ fun j _ => hi.mul_continuous (hf j)).2
  rw [sum_parts hsum] at h
  exact h.trans (Finset.sum_congr rfl fun j _ =>
    have hj := isTopForm_part hF hsupp j
    (configurationIntegral_eq_chart hj.1 (hi.mul_continuous (hf j)) (c j) (e j) hj.2).2)

end BVBFV
