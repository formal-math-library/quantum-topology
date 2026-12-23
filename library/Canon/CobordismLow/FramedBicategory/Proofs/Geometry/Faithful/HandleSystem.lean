import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.BandTurning
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.PlanarChart
import Canon.Lemmas.CobordismLow.HandleMoves

/-!
# Handles of a surface with ends and the parameters of a coframing

A handle system of a capped surface consists of bands whose cores cut the surface into the
punctured plane of a chart, a dual band through each of them, and a path from each end to the end
at infinity of the chart. The turns of a coframing along the loops and, relative to a coframing of
reference, along the paths are the parameters of a framed normal form.

## Main definitions

* `CobordismLow.IsPositiveFor`: an ordered pair of tangent vectors positive for a coframing.
* `CobordismLow.IsReframingOf`: a coframing with the orientation and the ends of another.
* `CobordismLow.HandleSystem`: bands, duals, chart and paths.
* `CobordismLow.HandleSystem.params`: the parameters of a coframing.
-/

noncomputable section

open Set Function Filter Topology Bundle Canon Canon.AxisPunctures
open scoped Manifold ContDiff

namespace CobordismLow

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {ι : Type} {g n : ℕ}

/-- Two tangent vectors are positive for a coframing if the second is to the left of the first. -/
def IsPositiveFor (Θ : TangentBundle (𝓡 2) F → ℂ) (v w : TangentBundle (𝓡 2) F) : Prop :=
  0 < ((starRingEnd ℂ) (Θ v) * Θ w).im

/-- A coframing which agrees with another outside a compact set and has the same orientation. -/
structure IsReframingOf (Θ Θ₀ : TangentBundle (𝓡 2) F → ℂ) : Prop where
  isCoframing : IsCoframing Θ
  exists_isCompact : ∃ K, IsCompact K ∧ ∀ w : TangentBundle (𝓡 2) F, w.proj ∉ K → Θ w = Θ₀ w
  isPositiveFor : ∀ (p : F) (v w : TangentSpace (𝓡 2) p),
    IsPositiveFor Θ₀ ⟨p, v⟩ ⟨p, w⟩ → IsPositiveFor Θ ⟨p, v⟩ ⟨p, w⟩

/-- The velocity of the core of a band. -/
def coreLoop (e : ℝ × ℝ → F) (t : ℝ) : TangentBundle (𝓡 2) F :=
  bandVector e ((t, 0), (1, 0))

/-- The part of a band within one unit of its core. -/
def bandStrip (e : ℝ × ℝ → F) : Set F :=
  e '' (univ ×ˢ Icc (-1) 1)

/-- Bands cutting a capped surface into a punctured plane, with duals and paths between the ends,
all positive for the coframing of reference `Θ₀`. The handle sides at heights `1` and `-1` have
degrees one more and one less than the turns of the core. -/
structure HandleSystem (C : EndCapping F ι) (g n : ℕ) (Θ₀ : TangentBundle (𝓡 2) F → ℂ) where
  /-- The cutting bands. -/
  core : Fin g → ℝ × ℝ → F
  /-- The dual bands. -/
  dual : Fin g → ℝ × ℝ → F
  isAnnularBand_core : ∀ i, IsAnnularBand (𝓡 2) (core i)
  isAnnularBand_dual : ∀ i, IsAnnularBand (𝓡 2) (dual i)
  disjoint_core : Pairwise (Disjoint on fun i ↦ range (core i))
  disjoint_dual : Pairwise (Disjoint on fun i ↦ range (dual i))
  disjoint_core_dual : ∀ i j, i ≠ j → Disjoint (range (core i)) (range (dual j))
  dual_eq_core : ∀ i u t, |u| ≤ 1 / 4 → |t| ≤ 1 → dual i (u, t) = core i (-t / 4, 4 * u)
  strip_inter_strip : ∀ i, bandStrip (core i) ∩ bandStrip (dual i) =
    dual i '' (Icc (-(1 / 4)) (1 / 4) ×ˢ Icc (-1) 1)
  isPositiveFor_core : ∀ i x, IsPositiveFor Θ₀
    (bandVector (core i) (x, (1, 0))) (bandVector (core i) (x, (0, 1)))
  /-- The chart of the complement of the cores. -/
  chart : CutChart C core n
  isPositiveFor_chart : ∀ z ∈ complement n, IsPositiveFor Θ₀
    (tangentMap 𝓘(ℝ, ℂ) (𝓡 2) chart.toFun ⟨z, (1 : ℂ)⟩)
    (tangentMap 𝓘(ℝ, ℂ) (𝓡 2) chart.toFun ⟨z, Complex.I⟩)
  endEquiv_none : IsEmpty ι ∨ ∃ l, chart.endEquiv (.inr l) = none
  /-- The path of tangent vectors from an end to infinity. -/
  arc : ι → ℝ → TangentBundle (𝓡 2) F
  continuous_arc : ∀ l, Continuous (arc l)
  arc_ne_zero : ∀ l t, (arc l t).2 ≠ 0
  arc_notMem : ∀ l t i, (arc l t).proj ∉ bandStrip (core i) ∪ bandStrip (dual i)
  tendsto_arc_atBot : ∀ l, chart.endEquiv (.inr l) ≠ none →
    Tendsto (fun t ↦ C.incl (arc l t).proj) atBot (𝓝 (C.disc l 0))
  tendsto_arc_atTop : ∀ l l', chart.endEquiv (.inr l) ≠ none → chart.endEquiv (.inr l') = none →
    Tendsto (fun t ↦ C.incl (arc l t).proj) atTop (𝓝 (C.disc l' 0))

namespace HandleSystem

variable {C : EndCapping F ι} {Θ₀ : TangentBundle (𝓡 2) F → ℂ} (H : HandleSystem C g n Θ₀)

/-- The turns of a coframing along the two loops of each handle. -/
def handleTurns (Θ : TangentBundle (𝓡 2) F → ℂ) (i : Fin g) : ℤ × ℤ :=
  (round (turning Θ (coreLoop (H.core i)) 0 1), round (turning Θ (coreLoop (H.dual i)) 0 1))

open scoped Classical in
/-- The turns of a coframing relative to the reference along the paths; zero at infinity. -/
def legTurns (Θ : TangentBundle (𝓡 2) F → ℂ) (l : ι) : ℤ :=
  if H.chart.endEquiv (.inr l) = none then 0 else round (relTurning Θ Θ₀ (H.arc l))

/-- The parameters of a coframing in a handle system. -/
def params (Θ : TangentBundle (𝓡 2) F → ℂ) : HandleMoves.Params ι :=
  ⟨List.ofFn (H.handleTurns Θ), H.legTurns Θ⟩

/-- The parameters have one pair of turns for each handle. -/
theorem length_params (Θ : TangentBundle (𝓡 2) F → ℂ) : (H.params Θ).handles.length = g :=
  List.length_ofFn

end HandleSystem

end CobordismLow
