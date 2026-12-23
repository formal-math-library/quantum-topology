/-
Integrals over configurations for the reversed orientation of the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Reversing the orientation of the boundary

Reversing the orientation of the boundary multiplies integrals over configurations by a sign for
each boundary point.

## Main results

* `BVBFV.isConfigurationIntegrable_neg`
* `BVBFV.configurationIntegral_neg`
-/

open MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n k m : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
  {F : (Fin k → M) → (Fin m → N) →
    (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- Reversing the orientation of the boundary changes the sign of each boundary point. -/
theorem configurationSign_neg (c x : Fin k → M) {e y : Fin m → N}
    (hy : ∀ v, y v ∈ (extChartAt (𝓡 n) (e v)).source) :
    configurationSign oM (-oN) c x e y = (-1) ^ m * configurationSign oM oN c x e y := by
  have h : ∀ v, Manifold.frameSign ((-oN).toFun (y v)) (fun a =>
      tangentCoordChange (𝓡 n) (e v) (y v) (y v)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) =
      (-1) * Manifold.frameSign (oN.toFun (y v)) (fun a =>
        tangentCoordChange (𝓡 n) (e v) (y v) (y v)
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) := fun v => by
    have h1 := Manifold.frameSign_neg_tangentCoordChange (𝓡 n) oN
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)) (hy v)
    simpa using h1
  simp only [configurationSign, h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- In coordinates the orientation of the boundary enters by a sign for each boundary point. -/
theorem configurationIntegrand_neg {c : Fin k → M} {e : Fin m → N} {u : ConfigurationVector n k m}
    (hu : u ∈ configurationTarget c e) :
    configurationIntegrand oM (-oN) F c e u =
      (-1 : ℂ) ^ m * configurationIntegrand oM oN F c e u := by
  simp only [configurationIntegrand]
  rw [configurationSign_neg c _ fun v => (extChartAt (𝓡 n) (e v)).map_target (hu.2.1 v)]
  push_cast
  ring

/-- Integrability does not depend on the orientation of the boundary. -/
theorem isConfigurationIntegrable_neg :
    IsConfigurationIntegrable oM (-oN) F ↔ IsConfigurationIntegrable oM oN F :=
  and_congr_right fun _ => forall₂_congr fun _ _ =>
    (integrableOn_congr_fun (fun _ hu => configurationIntegrand_neg hu) measurableSet_target).trans
      (integrable_const_mul_iff (pow_ne_zero m (neg_ne_zero.2 one_ne_zero)).isUnit _)

/-- **Reversing the orientation of the boundary** multiplies an integral over configurations by a
sign for each boundary point. -/
theorem configurationIntegral_neg (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ) :
    configurationIntegral oM (-oN) F = (-1 : ℂ) ^ m * configurationIntegral oM oN F := by
  refine Supplements.configurationIntegral_eq_mul _ isConfigurationIntegrable_neg ?_
  rw [← smul_eq_mul _ (∑ᶠ _, _), smul_finsum]
  refine finsum_congr fun ce => ?_
  rw [setIntegral_congr_fun measurableSet_target fun u hu => configurationIntegrand_neg hu,
    integral_const_mul, smul_eq_mul]

end BVBFV

end
