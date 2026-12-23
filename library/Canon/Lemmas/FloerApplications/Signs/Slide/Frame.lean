/-
The pants and bands of a handleslide on any surface.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideCore

/-!
# Frames of slides

A slide of one of `d` circles over another is read in a disc that holds their pants and in bands
about the circles.  Nothing in this asks for a diagram, so the frame serves pointed and based
diagrams alike.  The circles before the slide are given with the frame, parametrised at will.

## Main definitions

* `FarFloer.Signs.SlideFrame`: the frame.
* `FarFloer.Signs.SlideFrame.ofBase`: the frame of a base, with its cores.
-/

open Set Function FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- **The frame of a slide**: the pants in a disc missing `K`, bands about the circles before the
slide, those on the pants centred, and parametrisations of these circles. -/
structure SlideFrame (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    (d : ℕ) (K : Set S) where
  /-- The kept circle. -/
  kept : Fin d
  /-- The slid circle. -/
  slid : Fin d
  /-- The kept circle is not the slid one. -/
  kept_ne : kept ≠ slid
  /-- The normal form of the pants. -/
  shape : PantsShape
  /-- The unit of the small distances. -/
  δ : ℝ
  /-- The unit is small against the pants. -/
  small : shape.IsSmall (8 * δ)
  /-- The chart of the pants. -/
  chart : ℂ → S
  /-- Its domain. -/
  domain : Set ℂ
  /-- The open window about the enlarged pants. -/
  window : Set ℂ
  /-- The chart is a disc. -/
  isDisc : BP.IsDisc chart domain
  /-- The window is open. -/
  isOpen_window : IsOpen window
  /-- The window is in the domain. -/
  window_subset : window ⊆ domain
  /-- The enlarged pants are in the window. -/
  enlarge_subset : (shape.enlarge small).pants ⊆ window
  /-- The chart of the window misses `K`. -/
  disjoint_avoid : Disjoint (chart '' window) K
  /-- The bands about the circles. -/
  shell : Fin d → ℝ × ℝ → S
  /-- They are a family of bands. -/
  isBandFamily_shell : IsBandFamily K shell
  /-- The band of the kept circle is centred. -/
  shell_kept : shell kept = roundBand chart ((shape.keptLeft + shape.keptRight) / 2)
    ((shape.keptRight - shape.keptLeft) / 2) δ
  /-- So is that of the old circle. -/
  shell_slid : shell slid = roundBand chart ((shape.oldLeft + shape.oldRight) / 2)
    ((shape.oldRight - shape.oldLeft) / 2) δ
  /-- The other bands miss the window. -/
  shell_window : ∀ l, l ≠ kept → l ≠ slid → ∀ p : ℝ × ℝ, |p.2| < 1 →
    shell l p ∉ chart '' window
  /-- The circles before the slide. -/
  coreCurve : Fin d → Circle → S
  /-- They are smoothly embedded. -/
  isSmoothEmbedding_coreCurve :
    ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (coreCurve l)
  /-- They are the middle lines of the bands. -/
  range_coreCurve : ∀ l, range (coreCurve l) = range fun θ => shell l (θ, 0)

namespace SlideFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {K : Set S} (B : SlideFrame S d K)

/-- The unit is positive. -/
theorem δ_pos : 0 < B.δ := by linarith [B.small.1]

/-- A circle whose ends lie within `8 δ` of the pants is in the window. -/
theorem range_roundCurve_subset_window {a b : ℝ} (hab : a < b)
    (ha : a ∈ B.shape.axis (8 * B.δ)) (hb : b ∈ B.shape.axis (8 * B.δ)) :
    range (roundCurve a b) ⊆ B.window :=
  (B.shape.range_roundCurve_subset_enlarge B.small hab ha hb).trans B.enlarge_subset

/-- The pants lie in the window. -/
theorem pants_subset_window : B.shape.pants ⊆ B.window :=
  (B.shape.pants_subset_enlarge B.small).trans B.enlarge_subset

/-- The graph of a small wave in a band off the pants misses the window. -/
theorem disjoint_bandCurve_window {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) {l : Fin d}
    (h1 : l ≠ B.kept) (h2 : l ≠ B.slid) :
    Disjoint (range (bandCurve B.shell v l)) (B.chart '' B.window) := by
  rw [B.isBandFamily_shell.range_bandCurve, disjoint_left]
  rintro _ ⟨θ, rfl⟩
  exact B.shell_window l h1 h2 _ ((abs_wave_le v θ).trans_lt hv)

end SlideFrame

/-- **The frame of a base**, with its cores. -/
def SlideFrame.ofBase {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K) :
    SlideFrame D.Surface D.d K where
  kept := B.kept
  slid := B.slid
  kept_ne := B.kept_ne
  shape := B.shape
  δ := B.δ
  small := B.small
  chart := B.chart
  domain := B.domain
  window := B.window
  isDisc := B.isDisc
  isOpen_window := B.isOpen_window
  window_subset := B.window_subset
  enlarge_subset := B.enlarge_subset
  disjoint_avoid := B.disjoint_avoid
  shell := B.shell
  isBandFamily_shell := B.isBandFamily_shell
  shell_kept := B.shell_kept
  shell_slid := B.shell_slid
  shell_window := B.shell_window
  coreCurve := B.coreCurve
  isSmoothEmbedding_coreCurve :=
    (B.isBandFamily.isCircleSystem_waveGraph (v := 0) (by simp)).isSmoothEmbedding_circleDescent
  range_coreCurve := B.range_coreCurve

end FarFloer.Signs
