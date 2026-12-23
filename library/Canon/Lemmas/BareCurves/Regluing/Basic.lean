/-
Lemmas only: surfaces that contain a given one without small discs.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lemmas.BareCurves.Node.Series
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Surfaces that contain a given one without small discs

Let a compact surface contain a given one without small discs.  If none of its components is hidden
in the discs, and its Euler characteristic is not smaller, then the discs are glued in again, by
maps that are close to the identity.  In coordinates these maps have small Laurent tails, which can
be cut off inside the disc.

## Main definitions

* `BareCurves.chartDisc`, `BareCurves.chartDiscCoord`: discs in charts and their coordinates.
* `BareCurves.tailChange`: the change of the unit disc with a given Laurent tail near its rim.
* `BareCurves.IsAlmostAll`: surfaces that contain a given one without small discs.

This file contains definitions for lemmas only.
-/

open AlgebraicTopology EuclideanHalfSpace Filter Set Topology TopologicalSpace
open BorderedRiemannSurface (IsHolomorphic)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- A function that is zero near the origin and one near the rim of the unit disc. -/
def tailCutoff (s : ℂ) : ℝ := Real.smoothTransition ((64 * ‖s‖ ^ 2 - 25) / 24)

theorem contDiff_tailCutoff : ContDiff ℝ ∞ tailCutoff :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const 24)

theorem tailCutoff_conj (s : ℂ) : tailCutoff (conj s) = tailCutoff s := by simp [tailCutoff]

theorem tailCutoff_of_le {s : ℂ} (h : ‖s‖ ≤ 5 / 8) : tailCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg s])

theorem tailCutoff_of_ge {s : ℂ} (h : 7 / 8 ≤ ‖s‖) : tailCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg s])

theorem norm_tailCutoff_le (s : ℂ) : ‖tailCutoff s‖ ≤ 1 := by
  rw [tailCutoff, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- The change of the unit disc with the Laurent tail `f.1 + I f.2` near the rim, and without it
inside. -/
def tailChange (f : Series × Series) (s : ℂ) : ℂ :=
  s + tailCutoff s • (f.1.outer s + Complex.I * f.2.outer s)

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]

/-- The disc, or half disc, of radius `r` round `p` in the chart at `p`. -/
def chartDisc (p : T) (r : ℝ) : Set T :=
  {q | q ∈ (chartAt (EuclideanHalfSpace 2) p).source ∧
    ‖toComplex (chartAt (EuclideanHalfSpace 2) p q) -
      toComplex (chartAt (EuclideanHalfSpace 2) p p)‖ < r}

/-- The coordinate that maps the disc of radius `ρ` round `p` to the unit disc. -/
def chartDiscCoord (p : T) (ρ : ℝ) (q : T) : ℂ :=
  ρ⁻¹ • (toComplex (chartAt (EuclideanHalfSpace 2) p q) -
    toComplex (chartAt (EuclideanHalfSpace 2) p p))

/-- Discs in charts are open. -/
theorem isOpen_chartDisc (p : T) (r : ℝ) : IsOpen (chartDisc p r) :=
  (chartAt (EuclideanHalfSpace 2) p).isOpen_inter_preimage
    (isOpen_lt (continuous_toComplex.sub continuous_const).norm continuous_const)

theorem mem_chartDisc (p : T) {r : ℝ} (hr : 0 < r) : p ∈ chartDisc p r :=
  ⟨mem_chart_source _ p, by rwa [sub_self, norm_zero]⟩

/-- Small discs lie in a given neighbourhood. -/
theorem eventually_chartDisc_subset {p : T} {N : Set T} (hN : N ∈ 𝓝 p) :
    ∀ᶠ r in 𝓝 (0 : ℝ), chartDisc p r ⊆ N := by
  set e := chartAt (EuclideanHalfSpace 2) p
  have h1 : {z : ℂ | e.symm (ofComplex z) ∈ N} ∈ 𝓝 (toComplex (e p)) := by
    refine ContinuousAt.preimage_mem_nhds (ContinuousAt.comp ?_ continuous_ofComplex.continuousAt)
      ?_
    · rw [ofComplex_toComplex]
      exact e.continuousAt_symm (mem_chart_target _ p)
    · rwa [ofComplex_toComplex, e.left_inv (mem_chart_source _ p)]
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  filter_upwards [gt_mem_nhds hδ] with r hr q hq
  have h3 := h2 (mem_ball_iff_norm.2 (hq.2.trans hr))
  rwa [mem_ofPred_eq, ofComplex_toComplex, e.left_inv hq.1] at h3

variable [BorderedRiemannSurface T]

/-- The surface `S` contains `T` without the small set `W`, by the map `ψ`.  All its components are
seen there, off `N`, and its Euler characteristic is not smaller. -/
structure IsAlmostAll (W N : Set T) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] (ψ : T → S) : Prop where
  exists_opens : ∃ O : Opens T, Wᶜ ⊆ O ∧ IsOpenEmbedding (fun p : O => ψ p) ∧
    IsHolomorphic fun p : O => ψ p
  exists_mem : ∀ C : Set S, IsClopen C → C.Nonempty → ∃ p ∉ N, ψ p ∈ C
  le : eulerCharacteristic T ≤ eulerCharacteristic S

end BareCurves
