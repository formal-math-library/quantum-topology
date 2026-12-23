/-
The multiple points of a normal crossings divisor of a projective variety have a Kähler metric.
-/
import Canon.Lemmas.DeligneWeight.Crossing.Immersion
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.FubiniStudy

/-!
# Kähler metrics of immersed manifolds

A complex manifold with a holomorphic immersion in a smooth projective variety has a Kähler metric,
the one induced by the Fubini–Study metric.

## Main results

* `FurtherNotions.DeligneWeight.exists_isKahler_of_immersion`
* `FurtherNotions.DeligneWeight.MultiplePoint.exists_isKahler`
-/

open Bundle Set Filter Topology
open Module Module.Grassmannian FurtherNotions.WeightFiltration
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

section Deriv

variable {n k : ℕ} {N M : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a smooth map to a vector space on the model space is its derivative. -/
theorem modelDeriv_eq_mfderiv {g : M → F} (hg : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ g) (x : M) :
    modelDeriv (n := n) g x = mfderiv (𝓡 n) 𝓘(ℝ, F) g x := by
  rw [(hg.mdifferentiable (by simp) x).mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

/-- The chain rule for the derivatives on the model spaces. -/
theorem modelDeriv_comp {f : N → M} {g : M → F} (hf : ContMDiff (𝓡 k) (𝓡 n) ∞ f)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ g) (p : N) (v : EuclideanSpace ℝ (Fin k)) :
    modelDeriv (n := k) (g ∘ f) p v =
      modelDeriv (n := n) g (f p) (mfderiv (𝓡 k) (𝓡 n) f p v : EuclideanSpace ℝ (Fin n)) := by
  rw [modelDeriv_eq_mfderiv (hg.comp hf), modelDeriv_eq_mfderiv hg,
    mfderiv_comp p (hg.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) p)]
  rfl

end Deriv

attribute [local instance] Grassmannian.classicalTopology

variable {X : SmoothProjectiveVariety} {c : ConnectedComponents X.points} {k : ℕ} {N : Type*}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k))) N]
  [IsManifold (𝓡 (2 * k)) ∞ N]

/-- **A complex manifold that is immersed in a smooth projective variety has a Kähler metric.** -/
theorem exists_isKahler_of_immersion (hN : CommutesWithCharts (complexStructure k) N)
    {f : N → Component X c} (hf : ContMDiff (𝓡 (2 * k)) (𝓡 (2 * componentDim X c)) ∞ f)
    (hJ : ∀ (p : N) (v : EuclideanSpace ℝ (Fin (2 * k))),
      mfderiv (𝓡 (2 * k)) (𝓡 (2 * componentDim X c)) f p (complexStructure k v) =
        (complexStructure (componentDim X c)
          (mfderiv (𝓡 (2 * k)) (𝓡 (2 * componentDim X c)) f p v) :
            EuclideanSpace ℝ (Fin (2 * componentDim X c))))
    (hi : ∀ p : N, Function.Injective (mfderiv (𝓡 (2 * k)) (𝓡 (2 * componentDim X c)) f p)) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 (2 * k)) ∞ (EuclideanSpace ℝ (Fin (2 * k)))
        (fun p : N => TangentSpace (𝓡 (2 * k)) p), IsKahler (complexStructure k) g := by
  have hd := modelDeriv_comp hf (contMDiff_projections (X := X) (c := c))
  refine ⟨_, isKahler_inducedMetric (P := projections ∘ f) complexStructure_complexStructure hN
    (contMDiff_projections.comp hf) (fun p => projections_mul_self (f p))
      (pairTrace_mul_comm (m := X.dim)) (fun p v => ?_) (fun p v => ?_) fun p v hv => ?_⟩
  · rw [hd, hd, hJ]
    exact projections_mul_modelDeriv _ _
  · rw [hd, hd, hJ]
    exact modelDeriv_mul_projections _ _
  · rw [hd]
    exact traceForm_modelDeriv_pos _ _ fun h => hv (hi p (h.trans (map_zero _).symm))

/-- **The multiple points of a normal crossings divisor of a projective variety have a Kähler
metric.** -/
theorem MultiplePoint.exists_isKahler {D : Set (Component X c)} {m : ℕ} :
    ∃ g : ContMDiffRiemannianMetric (𝓡 (2 * (componentDim X c - m))) ∞
        (EuclideanSpace ℝ (Fin (2 * (componentDim X c - m))))
        (fun p : MultiplePoint (componentDim X c) D m =>
          TangentSpace (𝓡 (2 * (componentDim X c - m))) p),
      IsKahler (complexStructure (componentDim X c - m)) g :=
  exists_isKahler_of_immersion MultiplePoint.commutesWithCharts MultiplePoint.contMDiff_point
    MultiplePoint.mfderiv_point_complexStructure MultiplePoint.injective_mfderiv_point

end FurtherNotions.DeligneWeight
