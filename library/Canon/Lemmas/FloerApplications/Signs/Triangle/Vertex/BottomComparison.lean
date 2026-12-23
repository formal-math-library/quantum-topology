/-
Lemmas only: a reading at the disc at the two ends of a short piece of the neck at the first
vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.TriangleCoordinate
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomChart
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomReadings
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.EndComparison

/-!
# Comparison at the first vertex

Spliced at the vertex `-i` at the length `L`, a triangle has at the point `p₀ - (0, 2 T)` the
value of the disc at `p₀ + (0, L - 2 T)`.  So the form at that point in the glued chart family
takes at the lengths `2 T - δ / 2` and `2 T + δ / 2` values that differ with the sign of its
value on the velocity of the disc.

## Main results

* `FarFloer.Signs.exists_dist_bottom_point_le`: the value at the moved point.
* `FarFloer.Signs.eventually_bottom_coordinate_lt`: the comparison.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter FloerAnalysis
open FloerAnalysis.GLUB (stripPointIn)
open HeegaardFloer (strip)

noncomputable section

namespace FarFloer.Signs

variable {X : Type*} [MetricSpace X] {U W : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- **The value at the moved point.**  A map spliced at the vertex `-i` at a length `L` near `2 T`
has at `p₀ - (0, 2 T)` nearly the value of the disc at `p₀ + (0, L - 2 T)`. -/
theorem exists_dist_bottom_point_le (hnode : U (vertexPoint 2) = W (vertexPoint 0)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ strip) {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    ∃ ε > 0, ∃ T₀, ∀ T > T₀, ∀ L ∈ Icc (2 * T - 1) (2 * T + 1),
      ∀ u : C(Metric.closedBall (0 : ℂ) 1, X),
      GLUB.IsSplicedAt (fun s t => U (vertexReading 2 s t))
        (fun s t => Duality.halfTurn W (stripPointIn s t)) ε 0 L
        (fun s t => u (vertexReading 2 s t)) →
      dist (stripForm u (p₀.1, p₀.2 - 2 * T)) (stripForm W (p₀.1, p₀.2 + (L - 2 * T))) ≤ ε₂ := by
  obtain ⟨ε, hε, L₀, h⟩ := exists_dist_bottomSplice_le hnode hε₂
  refine ⟨ε, hε, |L₀| + |p₀.2| + 2, fun T hT L hL u hu => ?_⟩
  have hp := le_abs_self p₀.2
  have hLb := le_abs_self L₀
  have hLp := abs_nonneg L₀
  have hq : (p₀.1, p₀.2 - 2 * T) ∈ FloerAnalysis.triangleStrip :=
    ⟨⟨hp₀.1, mem_univ _⟩, fun h0 => by
      have h2 : p₀.2 - 2 * T = 0 := congrArg Prod.snd (mem_singleton_iff.1 h0)
      linarith [abs_nonneg p₀.2]⟩
  have hd := h L (by linarith [hL.1, abs_nonneg p₀.2]) u hu _ hq
  rw [if_pos (show p₀.2 - 2 * T ≤ -(L / 2) by linarith [hL.1, hL.2])] at hd
  rwa [show (p₀.1, p₀.2 - 2 * T) + (0, L) = (p₀.1, p₀.2 + (L - 2 * T)) from
    Prod.ext (add_zero _) (show p₀.2 - 2 * T + L = _ by ring)] at hd

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X]

/-- **The comparison.**  Let a form at `p₀` in a chart family along the disc change with speed `v`
along its translations.  For small `δ` it takes, in the glued family at `p₀ - (0, 2 T)`, values
at maps spliced at the lengths `2 T - δ / 2` and `2 T + δ / 2` that differ with the sign of `v`. -/
theorem eventually_bottom_coordinate_lt (hnode : U (vertexPoint 2) = W (vertexPoint 0))
    {Tα Tβ : Set X} {x x' : X} {Φ₁ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ} {V₁ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W₁ : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} (hc : TR.IsDiscChart Tα Tβ x x' Φ₁ Ψ₁ V₁ W₁ ρ R)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) (hW : (p₀, stripForm W p₀) ∈ W₁)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {v : ℝ}
    (hder : HasDerivAt (fun h => ℓ (Ψ₁ (p₀, stripForm W (p₀.1, p₀.2 + h)))) v 0) (hv : v ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ε > 0, ∃ T₀, ∀ T > T₀,
      ∀ u u' : C(Metric.closedBall (0 : ℂ) 1, X),
      GLUB.IsSplicedAt (fun s t => U (vertexReading 2 s t))
        (fun s t => Duality.halfTurn W (stripPointIn s t)) ε 0 (2 * T - δ / 2)
        (fun s t => u (vertexReading 2 s t)) →
      GLUB.IsSplicedAt (fun s t => U (vertexReading 2 s t))
        (fun s t => Duality.halfTurn W (stripPointIn s t)) ε 0 (2 * T + δ / 2)
        (fun s t => u' (vertexReading 2 s t)) →
      0 < v * (triangleCoordinate (glueBottom T Ψ₁ Ψ₂) (p₀.1, p₀.2 - 2 * T) ℓ u' -
        triangleCoordinate (glueBottom T Ψ₁ Ψ₂) (p₀.1, p₀.2 - 2 * T) ℓ u) := by
  have hγ : ContinuousAt (fun h => stripForm W (p₀.1, p₀.2 + h)) 0 := by
    have hpair : Continuous fun h : ℝ => ((⟨p₀.1, hp₀.1⟩ : Icc (0 : ℝ) 1), p₀.2 + h) := by
      fun_prop
    have h := W.continuous.comp' (GLUB.continuous_stripPointIn.comp' hpair)
    exact (h.congr fun h => GLUB.apply_stripPointIn W ⟨p₀.1, hp₀.1⟩ (p₀.2 + h)).continuousAt
  have hf : ∀ᶠ y in 𝓝 (stripForm W (p₀.1, p₀.2 + 0)),
      ContinuousAt (fun y => ℓ (Ψ₁ (p₀, y))) y := by
    have hopen : IsOpen {y | (p₀, y) ∈ W₁} :=
      hc.isOpen_target.preimage (continuous_const.prodMk continuous_id)
    rw [add_zero]
    filter_upwards [hopen.mem_nhds hW] with y hy
    exact ℓ.continuous.continuousAt.comp (ContinuousAt.comp
      (hc.contMDiffOn_inverse.continuousOn.continuousAt (hc.isOpen_target.mem_nhds hy))
      (continuous_const.prodMk continuous_id).continuousAt)
  filter_upwards [eventually_exists_mul_sub_pos (γ := fun h => stripForm W (p₀.1, p₀.2 + h))
      (f := fun y => ℓ (Ψ₁ (p₀, y))) hder hv hγ hf,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ ⟨e, he, hcmp⟩ ⟨hδ0, hδ1⟩
  obtain ⟨ε, hε, T₀, hpt⟩ := exists_dist_bottom_point_le hnode hp₀ he
  refine ⟨ε, hε, max T₀ |p₀.2|, fun T hT u u' hu hu' => ?_⟩
  obtain ⟨hT₀, hTp⟩ := max_lt_iff.1 hT
  have h := hpt T hT₀ (2 * T - δ / 2) ⟨by linarith, by linarith⟩ u hu
  have h' := hpt T hT₀ (2 * T + δ / 2) ⟨by linarith, by linarith⟩ u' hu'
  rw [show 2 * T - δ / 2 - 2 * T = -(δ / 2) by ring] at h
  rw [show 2 * T + δ / 2 - 2 * T = δ / 2 by ring] at h'
  have hq : p₀.2 - 2 * T ≤ -T := by linarith [le_abs_self p₀.2]
  simp only [triangleCoordinate, glueBottom_of_le (q := ((p₀.1, p₀.2 - 2 * T), _)) hq]
  rw [show ((p₀.1, p₀.2 - 2 * T) : ℝ × ℝ) + (0, 2 * T) = p₀ from
    Prod.ext (add_zero _) (show p₀.2 - 2 * T + 2 * T = _ by ring)]
  exact hcmp _ _ h h'

end FarFloer.Signs

end
