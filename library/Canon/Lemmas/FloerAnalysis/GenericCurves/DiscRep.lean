/-
The linearised equation of a regular disc in its chart.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.RegularDisc
import Canon.Lemmas.FloerAnalysis.GenericCurves.Variation
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence
import Canon.Lemmas.FloerAnalysis.TR.ZeroRegular
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass

/-!
# The linearised equation of a regular disc

A regular disc comes with coordinates along the strip.  They give a frame along the disc and the
linearised equation in this frame.

## Main results

* `FloerAnalysis.GenericCurves.RegularDisc.isOver_chartRep`: the class of the disc.
* `FloerAnalysis.GenericCurves.RegularDisc.isLinearization_chartRep`: **the linearised equation.**
-/

open FloerAnalysis.TR HeegaardFloer HeegaardFloer.CurveFamily Metric Set
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.GenericCurves.RegularDisc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : Fin g → Circle → S} {z : S}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {n : ℕ} (D : RegularDisc p a b z x y u n)

/-- **The class** of a regular disc. -/
theorem isOver_chartRep :
    (Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)).IsOver
      (Quot.mk _ ⟨u, D.isWhitneyDisk⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) :=
  Transverse.isOver_chartRep isAlmostComplexPath_complexStructurePath
    D.isDiscChart D.isStripCoeff D.isWhitneyDisk D.isSmoothUpToBoundary D.hasExponentialEnds
    D.isSectionOf

/-- **The linearised equation** of a regular disc in its coordinates. -/
theorem isLinearization_chartRep :
    (Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)).IsLinearization
      (complexStructurePath _) := by
  have hJ := isAlmostComplexPath_complexStructurePath (d := g) (X := SymmetricProductSpace S g)
  obtain ⟨ρ, hρ, hle⟩ := D.isSectionOf.1
  obtain ⟨hb, -⟩ := Transverse.exists_bounds_section D.isDiscChart D.isSmoothUpToBoundary
    D.hasExponentialEnds D.isSectionOf
  have h0 := stripMap_eq_zero_of_isSectionOf D.isDiscChart (c := (0 : EuclideanSpace ℝ (Fin 0)))
    (J := fun _ : EuclideanSpace ℝ (Fin 0) => complexStructurePath _) hJ.1 D.isHolomorphicDisk
    D.isSectionOf
  exact Transverse.isLinearization_chartRep D.isDiscChart hJ ((hb.1 ()).of_le le_rfl)
    (fun q _ => (hle q).trans_lt hρ) fun q hq => (contDiffOn_rep_of_stripMap_eq_zero D.two_lt
      D.ne_top D.isStripCoeff ⟨mem_univ _, ρ, hρ, hle⟩ h0).2 q hq.1

end FloerAnalysis.GenericCurves.RegularDisc
