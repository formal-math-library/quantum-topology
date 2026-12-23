/-
A regular disc of a diagram in an arbitrary chart family along it.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.RegularKernel
import Canon.Lemmas.FloerAnalysis.GLUA.RegularTransport

/-!
# A regular disc in a given chart

Regularity asks for one chart family in which the linearisation is onto.  On a pointed diagram it
then is onto in every chart family in which the disc is a section, and when it is Fredholm of the
Maslov index its kernel has the dimension of the index.

## Main statements

* `FloerAnalysis.GLUA.surjective_linearisation_of_isRegularDisc`: onto in the given chart.
* `FloerAnalysis.GLUA.finrank_ker_linearisation_of_isRegularDisc`: the kernel there.
* `FloerAnalysis.GLUA.surjective_and_finrank_ker_deriv_of_isRegularDisc`: the same for the
  coefficients of a piece.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : A.PathsOf}
  {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {n : ℕ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}

/-- At a regular holomorphic disc of a diagram the linearisation in any chart family in which
the disc is a section is onto. -/
theorem surjective_linearisation_of_isRegularDisc (hp : 2 < p) (hp' : p ≠ ⊤)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J.1 u)
    (hreg : TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    (hD : TR.IsDiscChart (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : TR.StripSections D.d p} (hξ : TR.IsSectionOf Φ ρ ξ u) :
    Function.Surjective (TR.linearisation Φ J.1 ξ) :=
  (isRegularZero_of_isRegularDisc hp hp' J.2.1
    (fun _ hz => TorusChart.exists_straightening_upper A.toNearlySymmetricData J.2 hz)
    (fun _ hz => TorusChart.exists_straightening_lower A.toNearlySymmetricData J.2 hz)
    hhol.1 hreg hD hξ).2

/-- At a regular disc of a class of index `n` the linearisation in any chart family in which the
disc is a section is onto with kernel of dimension `n`. -/
theorem finrank_ker_linearisation_of_isRegularDisc (hp : 2 < p) (hp' : p ≠ ⊤)
    (hI : TR.HasDiscIndex A p) (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ n)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hreg : TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    (hD : TR.IsDiscChart (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : TR.StripSections D.d p} (hξ : TR.IsSectionOf Φ ρ ξ u) :
    Function.Surjective (TR.linearisation Φ J.1 ξ) ∧
      FiniteDimensional ℝ (TR.linearisation Φ J.1 ξ).ker ∧
        Module.finrank ℝ (TR.linearisation Φ J.1 ξ).ker = n := by
  obtain ⟨-, -, -, hhol⟩ := id hu
  have hs := surjective_linearisation_of_isRegularDisc hp hp' hhol hreg hD hξ
  exact ⟨hs, finrank_ker_linearisation hI hμ hu hD hξ hs⟩

/-- At a regular disc of a class of index `n` coefficients that are the equation of any chart
family in which the disc lies well inside have derivative onto with kernel of dimension `n`. -/
theorem surjective_and_finrank_ker_deriv_of_isRegularDisc (hp : 2 < p) (hp' : p ≠ ⊤)
    (hI : TR.HasDiscIndex A p) (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ n)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hreg : TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    (hD : TR.IsDiscChart (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {K : ℝ} (hW : IsJetSpace (TR.StripSections D.d p) isTimeInvariant_strip K)
    (c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin D.d → ℂ))
    (hrad : c.radius < ρ)
    (ha : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin D.d → ℂ) c.radius,
      c.a q v = GLUB.chartA Φ J.1 (q, v))
    (hb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin D.d → ℂ) c.radius,
      c.b q v = GLUB.chartB Φ J.1 (q, v))
    (hnear : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (q, stripForm u q) ∈ W ∧
      ‖Ψ (q, stripForm u q)‖ ≤ c.radius / 2)
    (w : TR.StripSections D.d p) (h : c.InBall hW.jets w)
    (hw : ⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun q => Ψ (q, stripForm u q)) :
    Function.Surjective (c.deriv hW.jets h) ∧
      Module.finrank ℝ (c.deriv hW.jets h).ker = n := by
  obtain ⟨-, -, -, hhol⟩ := id hu
  exact surjective_and_finrank_ker_deriv hp hp' hI hμ hu hD
    (fun _ hξ => surjective_linearisation_of_isRegularDisc hp hp' hhol hreg hD hξ)
    hW c hrad ha hb hnear w h hw

end FloerAnalysis.GLUA
