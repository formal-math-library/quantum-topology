/-
One boundary point in the integrals over configurations.
-/
import Canon.Lemmas.FieldTheory.BVBFV.OneBoundaryPoint
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.Manifold.Integral.RealLinear

/-!
# One boundary point

The integral of a form of top degree over the configurations of a single boundary point does not
change when the charts are taken whole.

## Main results

* `BVBFV.finsum_setIntegral_oneBoundaryPoint`
* `BVBFV.finsum_setIntegral_oneBoundaryPoint_complex`: the same for a complex form given by its
  real and imaginary parts.
* `BVBFV.wedgeValue_oneEntry`: a kernel times a field on one entry.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- With one boundary point no condition of distinctness is left on the charts. -/
theorem finsum_setIntegral_oneBoundaryPoint
    {F : (Fin 0 → M) → (Fin 1 → N) →
      (Fin (0 * (n + 1) + 1 * n) → ConfigurationVector n 0 1) → ℂ}
    (hF : IsConfigurationIntegrable oM oN F) :
    (∑ᶠ ce : (Fin 0 → M) × (Fin 1 → N),
      ∫ u in {u : (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) × (Fin 1 → EuclideanSpace ℝ (Fin n)) |
          ∀ v, u.2 v ∈ (extChartAt (𝓡 n) (ce.2 v)).target},
        configurationIntegrand oM oN F ce.1 ce.2 u) =
      configurationIntegral oM oN F := by
  rw [Supplements.configurationIntegral_eq_finsum hF]
  refine finsum_congr fun ce => ?_
  congr 2
  ext u
  exact ⟨fun h => ⟨fun v => v.elim0, h, Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _⟩, fun h => h.2.1⟩

/-- A complex form on one boundary point through its real and imaginary parts. -/
theorem finsum_setIntegral_oneBoundaryPoint_complex
    {T T' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ}
    (hT : Manifold.ContinuousInCharts (𝓡 n) T) (hT' : Manifold.ContinuousInCharts (𝓡 n) T')
    (F : (Fin 0 → M) → (Fin 1 → N) →
      (Fin (0 * (n + 1) + 1 * n) → ConfigurationVector n 0 1) → ℂ)
    (hF : ∀ x y w, F x y w =
      (T (y 0) (fun a => (w (Fin.cast (by simp) a)).2 0) : ℂ) +
        Complex.I * (T' (y 0) (fun a => (w (Fin.cast (by simp) a)).2 0) : ℂ)) :
    (∑ᶠ ce : (Fin 0 → M) × (Fin 1 → N),
      ∫ u in {u : (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) × (Fin 1 → EuclideanSpace ℝ (Fin n)) |
          ∀ v, u.2 v ∈ (extChartAt (𝓡 n) (ce.2 v)).target},
        configurationIntegrand oM oN F ce.1 ce.2 u) =
      ((Manifold.integral (𝓡 n) oN T : ℝ) : ℂ) +
        Complex.I * ((Manifold.integral (𝓡 n) oN T' : ℝ) : ℂ) := by
  let α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℂ := fun y =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ)).compContinuousAlternatingMap (T y) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compContinuousAlternatingMap (T' y)
  have hclm : ∀ (L : ℝ →L[ℝ] ℂ) {η : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ},
      Manifold.ContinuousInCharts (𝓡 n) η →
      Manifold.ContinuousInCharts (𝓡 n) fun y => L.compContinuousAlternatingMap (η y) :=
    fun L _ hη c v => L.continuous.comp_continuousOn (hη c v)
  have hα : F = fun _ y w => α (y 0) fun a => (w (Fin.cast (by simp) a)).2 0 := by
    funext x y w
    simp [hF, α, mul_comm Complex.I]
    exact (congrArg₂ (· + ·) ((Complex.real_smul ..).trans (mul_one _)) (Complex.real_smul ..)).symm
  have hαc : Manifold.ContinuousInCharts (𝓡 n) α := fun c v =>
    (hclm _ hT c v).add (hclm _ hT' c v)
  rw [hα, finsum_setIntegral_oneBoundaryPoint oM oN
      (isConfigurationIntegrable_oneBoundaryPoint oM oN hαc),
    configurationIntegral_oneBoundaryPoint oM oN hαc,
    Manifold.integral_add_of_continuousInCharts (𝓡 n) oN (hclm _ hT) (hclm _ hT')
      finrank_euclideanSpace_fin.symm,
    Manifold.integral_compReal, Manifold.integral_compReal]
  simp [mul_comm Complex.I]

/-- The vector of the power with one entry. -/
def oneEntry (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin 1 → EuclideanSpace ℝ (Fin n)) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _

/-- A kernel times a field on one entry is their product at that entry. -/
theorem wedgeValue_oneEntry {n q d N : ℕ}
    (a : (Fin 1 → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin n) [⋀^Fin d]→L[ℝ] ℝ) (h : q + d = N)
    (w : Fin N → Fin 1 → EuclideanSpace ℝ (Fin n)) :
    wedgeValue [⟨q, a⟩, ⟨d, b.compContinuousLinearMap (ContinuousLinearMap.proj 0)⟩] w =
      Manifold.wedgeAt (a.compContinuousLinearMap (oneEntry n)) b
        (fun i => w (Fin.cast h i) 0) := by
  rw [wedgeValue_pair _ _ h]
  have ha : a = (a.compContinuousLinearMap (oneEntry n)).compContinuousLinearMap
      (ContinuousLinearMap.proj 0) := by
    ext v
    refine congrArg a (funext fun i => funext fun j => ?_)
    simp [oneEntry, Subsingleton.elim j 0]
  conv_lhs => rw [ha]
  rw [Manifold.WedgeAlgebra.wedgeAt_compContinuousLinearMap]
  rfl

end BVBFV

end
