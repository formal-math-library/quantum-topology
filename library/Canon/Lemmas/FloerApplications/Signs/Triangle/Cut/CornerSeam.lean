/-
Lemmas only: the seam of two chart families joined at the middle vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerCoefficients

/-!
# The seam at the middle vertex

Deep at the middle vertex the family along the triangle is that along the disc at any late time,
at the abscissa of the coordinate at the puncture.  So their fibre derivatives at the zero section
are one there, in particular at the point of a level, which has the abscissa given to it.

## Main results

* `FarFloer.Signs.IsJoinedCorner.fibreDeriv_seam`: the seam.
* `FarFloer.Signs.IsJoinedCorner.fibreDeriv_seam_levelPoint`: the seam at a level.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter FloerAnalysis

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y' y v : X} {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ} {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ} {ρ R : ℝ}

/-- **The seam**: deep at the middle vertex the fibre derivative along the triangle is that along
the disc at the abscissa of the coordinate at the puncture and any late time. -/
theorem IsJoinedCorner.fibreDeriv_seam
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R) {p : ℝ × ℝ}
    (hp : p ∈ FloerAnalysis.triangleStrip) (hlev : (cornerCoord p).2 < -R) {t : ℝ} (ht : R < t) :
    GLUB.fibreDeriv Φ₁ (p, (0 : Fin d → ℂ)) =
      GLUB.fibreDeriv Φ₂ (((cornerCoord p).1, t), 0) := by
  have hO := h.subset_extension hp
  have hg : (g p).2 < -R := by rwa [h.eq_coordinate hp]
  have hm₁ : (p, (0 : Fin d → ℂ)) ∈ V₁ :=
    h.fst.subset_source ⟨hp, mem_ball_self h.fst.radius_pos⟩
  have hm₂ : ((((g p).1, t) : ℝ × ℝ), (0 : Fin d → ℂ)) ∈ V₂ :=
    ((h.agree p hO hg t ht 0).1).1 hm₁
  have hs := (h.smooth_extension p hO).contDiffAt (h.isOpen_extension.mem_nhds hO)
  have hD : DifferentiableAt ℝ (fun a => (((g a).1, t) : ℝ × ℝ)) p :=
    (hs.differentiableAt (by simp)).fst.prodMk (differentiableAt_const t)
  have hev : Φ₁ =ᶠ[𝓝 (p, (0 : Fin d → ℂ))] fun a => Φ₂ (((g a.1).1, t), a.2) := by
    have hc : ContinuousAt (fun a : (ℝ × ℝ) × (Fin d → ℂ) => (g a.1).2) (p, 0) :=
      (ContinuousAt.comp (g := g) (f := Prod.fst) hs.continuousAt continuousAt_fst).snd
    filter_upwards [h.fst.isOpen_source.mem_nhds hm₁,
      continuousAt_fst.preimage_mem_nhds (h.isOpen_extension.mem_nhds hO),
      hc.preimage_mem_nhds (Iio_mem_nhds hg)] with a ha hO' hlt
    exact (h.agree a.1 hO' hlt t ht a.2).2 ha
  have key := flatDeriv_of_eventuallyEq_comp (Φ := Φ₂) (q := (p, (0 : Fin d → ℂ))) hD
    ((h.snd.contMDiffOn.contMDiffAt (h.snd.isOpen_source.mem_nhds hm₂)).mdifferentiableAt
      (by simp)) hev
  rw [← h.eq_coordinate hp]
  refine ContinuousLinearMap.ext fun w => (key ((0 : ℝ × ℝ), w)).trans ?_
  rw [map_zero]
  rfl

/-- **The seam at a level**: at the point of the level below `-R` with abscissa `s` it is that of
the disc at `s`. -/
theorem IsJoinedCorner.fibreDeriv_seam_levelPoint
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R) {N s t : ℝ}
    (hN : 1 ≤ N) (hRN : R < N) (hs : s ∈ Icc (0 : ℝ) 1) (ht : R < t) :
    GLUB.fibreDeriv Φ₁ (levelPoint N s, (0 : Fin d → ℂ)) = GLUB.fibreDeriv Φ₂ ((s, t), 0) := by
  obtain ⟨hz, hc, -⟩ := levelPoint_mem hN hs
  rw [h.fibreDeriv_seam hz.1 (hz.2.trans (neg_lt_neg hRN)) ht, hc]

end FarFloer.Signs

end
