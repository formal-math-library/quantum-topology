/-
Graphs are embedded circles.
-/
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslate
import Canon.Lemmas.FloerAnalysis.SURG.TorusModel
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Graphs are embedded circles

## Main results

* `FloerAnalysis.Surgery.isSmoothEmbedding_graphCircle`: graphs are embedded circles.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

/-- The closed curve on which `G` has the graph of `h`. -/
def graphCircle {X : Type*} (G : ℝ × ℝ → X) (h : ℝ → ℝ) : Circle → X :=
  circleDescent fun s => G (s, h s)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **Graphs are embedded circles.**  A smooth periodic graph along which the coordinates are
local diffeomorphisms, and injective up to the period, is a smoothly embedded circle. -/
theorem isSmoothEmbedding_graphCircle [RiemannSurface S] {G : ℝ × ℝ → S} {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h)
    (hloc : ∀ s, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G (s, h s))
    (hper : Periodic (fun s => G (s, h s)) (2 * Real.pi))
    (hinj : ∀ s t, G (s, h s) = G (t, h t) → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle G h) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hgr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s => (s, h s) :=
    (contDiff_id.prodMk hh).contMDiff
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun s => G (s, h s) := fun s =>
    (hloc s).contMDiffAt.comp s (hgr s)
  refine isSmoothEmbedding_circleDescent (by simp) hsm hper (fun s h0 => ?_) hinj
  have hd : HasFDerivAt (fun u => (u, h u))
      ((ContinuousLinearMap.id ℝ ℝ).prod (fderiv ℝ h s)) s :=
    (hasFDerivAt_id s).prodMk ((hh.differentiable (by simp)) s).hasFDerivAt
  have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (G ∘ fun u => (u, h u)) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, h s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => (u, h u)) s (1 : ℝ)) :=
    mfderiv_comp_apply s ((hloc s).mdifferentiableAt (by simp))
      hd.hasMFDerivAt.mdifferentiableAt _
  rw [hd.hasMFDerivAt.mfderiv, show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (G ∘ fun u => (u, h u)) s = 0 from h0]
    at hc
  have h1 := ((hloc s).bijective_mfderiv (by simp)).1 (hc.symm.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst h1)

end FloerAnalysis.Surgery
