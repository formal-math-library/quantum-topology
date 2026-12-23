/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.GLUA.RegularInChart
import Canon.Lemmas.FloerApplications.Based.TR.DiskSpace
import Canon.Lemmas.FloerAnalysis.GLUA.PairPieces

/-!
# The pieces of a pair of regular discs, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.GLUA.PairPieces`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Metric Filter MeasureTheory
open HeegaardFloer (strip IsAlmostComplexPath IsWhitneyDisk IsHolomorphicDisk)

noncomputable section

namespace FarFloer.Based.GLUA

open FloerAnalysis
open FloerAnalysis.GLUA

open FloerAnalysis.GLUB (Coefficients IsClampedChart IsCentre stripPointIn apply_stripPointIn)

section Diagram

open HeegaardFloer

variable {D : BasedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : A.PathsOf}
  {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R r K : ℝ}

/-- At a regular disc of index one the derivative of the clamped coefficients of any chart family
in which the disc lies well inside is onto with kernel of dimension one. -/
theorem surjective_and_finrank_ker_deriv_of_isClampedChart (hp : 2 < p) (hp' : p ≠ ⊤)
    (hI : TR.HasDiscIndex A p) (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hreg : TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    (hD : TR.IsDiscChart (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hW : IsJetSpace (TR.StripSections D.d p) isTimeInvariant_strip K) (hr : r < ρ)
    (hnear : ∀ q ∈ strip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ r / 2)
    (c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin D.d → ℂ))
    (hc : GLUB.IsClampedChart c Φ J.1 R r) (w : TR.StripSections D.d p)
    (h : c.InBall hW.jets w)
    (hw : ⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun q => Ψ (q, stripForm u q)) :
    Function.Surjective (c.deriv hW.jets h) ∧
      Module.finrank ℝ (c.deriv hW.jets h).ker = 1 :=
  surjective_and_finrank_ker_deriv_of_isRegularDisc (n := 1) hp hp' hI (by exact_mod_cast hμ) hu
    hreg hD hW c (hc.radius_eq ▸ hr) (fun q hq v hv => (hc.eq_chart hD hr q hq v hv).1)
    (fun q hq v hv => (hc.eq_chart hD hr q hq v hv).2)
    (fun q hq => hc.radius_eq.symm ▸ hnear q hq) w h hw

end Diagram

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : ℝ}
  {hW : IsJetSpace (TR.StripSections d p) isTimeInvariant_strip K}
  {Tα Tβ : Set X} {x y z : X}
  {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}
  {S : Set C(closedBall (0 : ℂ) 1, X)}

end FarFloer.Based.GLUA
