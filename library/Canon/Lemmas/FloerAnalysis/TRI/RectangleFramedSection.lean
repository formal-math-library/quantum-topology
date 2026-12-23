/-
The framed strip along the section of a rectangle from its four ends.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePerturbation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleReading
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedFamily
import Canon.Lemmas.FloerAnalysis.TRI.StripFramedSection
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients

/-!
# The framed strip along the section of a rectangle

Along a section of a chart family of a rectangle the scaled structures of a family over rectangles
at the height, in a frame of the chart family, are smooth off the two punctures.  When they have
turned ends and the frame has limits in the four ends, they are a framed strip, and the frame and
its inverse change frames of sections.

## Main results

* `FloerAnalysis.MultiAnalyticData.isFramedStrip_rectangle`: the framed strip and the gauge.
-/

open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open Gauge GLUB IndexBridge

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  {x y z v : SymmetricProductSpace D.Surface D.d} {h : ℝ}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
  (H : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W₀ ρ R)

include H in
/-- On each edge a chart family has one of the four tori as the real vectors. -/
theorem exists_rectangle_edge_torus {q : ℝ × ℝ} (hq : q ∈ rectangleStrip h)
    (he : q.1 = 0 ∨ q.1 = 1) :
    ∃ m : Fin N, ∀ w ∈ ball (0 : Fin D.d → ℂ) ρ, w ∈ realVectors D.d →
      Φ (q, w) ∈ torus (range ∘ D.curve m) := by
  obtain ⟨a, b⟩ := q
  rcases he with h0 | h1
  · obtain rfl : a = 0 := h0
    obtain ⟨hb0, hbh⟩ := (mem_rectangleStrip.1 hq).2 rfl
    rcases lt_or_gt_of_ne hb0 with hb | hb
    · exact ⟨j, fun w hw => (H.edge_lower b hb w hw).2⟩
    rcases lt_or_gt_of_ne hbh with hb' | hb'
    · exact ⟨l, fun w hw => (H.edge_middle b hb hb' w hw).2⟩
    · exact ⟨o, fun w hw => (H.edge_upper b hb' w hw).2⟩
  · obtain rfl : a = 1 := h1
    exact ⟨i, fun w hw => (H.edge_one b w hw).2⟩

/-- The point of the disc at a point of the strip without the punctures is one of the domain of
the families over rectangles, at the height. -/
theorem trianglePoint_mem_domain (hh : 0 < h) {q : ℝ × ℝ} (hq : q ∈ rectangleStrip h) :
    (h, trianglePoint q) ∈ rectangleDomain :=
  ⟨hh, stripMap_mem_of_mem_rectangleStrip hq⟩

variable (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → RealLinearMaps D.d} {f : ℝ × ℝ → Fin D.d → ℂ} {r r' : ℝ}
  (hQ : IsStripFrame (rectangleStrip h) Φ Q f ρ r r')

include Δ hJ H hQ in
/-- **The scaled structures and the term along a section** are smooth, resp. continuous, off the
punctures. -/
theorem contDiffOn_stripStructure_rectangle :
    ContDiffOn ℝ ∞ (stripStructure (rectangleStrip h) Φ Q (fun q => J (h, trianglePoint q)) f)
        (Icc (0 : ℝ) 1 ×ˢ rectangleStrip h) ∧
      ContinuousOn (stripTerm Φ Q (fun q => J (h, trianglePoint q)) f) (rectangleStrip h) := by
  refine Δ.contDiffOn_stripStructure (J := fun q => J (h, trianglePoint q)) H.isOpen_source
    H.contMDiffOn H.isInvertible H.subset_source
    (fun q hq => hJ.nearlySymmetric _ (trianglePoint_mem_domain H.height_pos hq)) hQ
    (fun x₀ => (contDiffOn_coefficients_family hJ.smooth x₀).comp
      (f := fun b : (ℝ × ℝ) × (Fin D.d → ℂ) => ((h, trianglePoint b.1), b.2))
      ((contDiffOn_const.prodMk ((contDiffOn_trianglePoint.mono sdiff_subset).comp contDiffOn_fst
        fun b hb => hb.1)).prodMk contDiffOn_snd)
      fun b hb => ⟨trianglePoint_mem_domain H.height_pos hb.1, hb.2⟩)
    (rectangleStrip_eq h ▸ Punctured.uniqueDiffOn_puncturedStrip _) fun q hq => ?_
  have hne : q ≠ (0, h) := fun e => hq.2 (Or.inr e)
  refine Filter.eventuallyEq_set.2 ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hne] with w hw
  exact ⟨fun hw' => (mem_triangleStrip_of_rectangleStrip hw').1,
    fun hw' => ⟨hw'.1, fun e => e.elim (fun e => hw'.2 e) hw⟩⟩

variable {φ : Fin 4 → Fin D.d → ℝ}

include Δ hJ H hQ in
/-- **The framed strip along a section**, with the frame as gauge, from the four ends. -/
theorem isFramedStrip_rectangle
    (htop : ∃ Jl, Punctured.IsTurnedEnd atTop (φ 3)
      (stripStructure (rectangleStrip h) Φ Q (fun q => J (h, trianglePoint q)) f)
      (stripTerm Φ Q (fun q => J (h, trianglePoint q)) f) Jl)
    (hbot : ∃ Jl, Punctured.IsTurnedEnd atBot (φ 0)
      (stripStructure (rectangleStrip h) Φ Q (fun q => J (h, trianglePoint q)) f)
      (stripTerm Φ Q (fun q => J (h, trianglePoint q)) f) Jl)
    (hcor : ∀ (c : ℝ) (k : Fin 4), c = 0 ∧ k = 1 ∨ c = h ∧ k = 2 →
      ∃ Jl, Punctured.IsTurnedEnd atBot (φ k)
        (Punctured.cornerPull c
          (stripStructure (rectangleStrip h) Φ Q (fun q => J (h, trianglePoint q)) f))
        (Punctured.cornerPullTerm c
          (stripStructure (rectangleStrip h) Φ Q (fun q => J (h, trianglePoint q)) f)
          (stripTerm Φ Q (fun q => J (h, trianglePoint q)) f)) Jl)
    (hgtop : Punctured.HasFrameLimits atTop fun q => Q (q, f q))
    (hgbot : Punctured.HasFrameLimits atBot fun q => Q (q, f q))
    (hgcor : ∀ c ∈ ({0, h} : Finset ℝ), Punctured.HasFrameLimits atBot fun w =>
      Q (holoMap (cornerInv c) w, f (holoMap (cornerInv c) w))) :
    Punctured.IsFramedStrip ({0, h} : Finset ℝ)
        (stripStructure (rectangleStrip h) Φ Q (fun q => J (h, trianglePoint q)) f)
        (stripTerm Φ Q (fun q => J (h, trianglePoint q)) f) (φ 3) (φ 0)
        (fun c => if (c : ℝ) = 0 then φ 1 else φ 2) ∧
      Punctured.IsScaledGauge ({0, h} : Finset ℝ) (fun q => Q (q, f q)) ∧
      Punctured.IsScaledGauge ({0, h} : Finset ℝ) fun q => Ring.inverse (Q (q, f q)) := by
  obtain ⟨hK, hB⟩ := Δ.contDiffOn_stripStructure_rectangle H hJ hQ
  refine Δ.isFramedStrip_strip (J := fun q => J (h, trianglePoint q)) H.isOpen_source H.contMDiffOn
    H.isInvertible H.subset_source
    (fun q hq => hJ.nearlySymmetric _ (trianglePoint_mem_domain H.height_pos hq)) hQ
    (rectangleStrip_eq h) (fun q hq he => exists_rectangle_edge_torus H hq he) hK hB htop hbot
    (fun c => ?_) hgtop hgbot hgcor
  by_cases hc : (c : ℝ) = 0
  · rw [if_pos hc, hc]
    exact hcor 0 1 (Or.inl ⟨rfl, rfl⟩)
  · have hc' : (c : ℝ) = h := by
      have := c.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    rw [if_neg hc, hc']
    exact hcor h 2 (Or.inr ⟨rfl, rfl⟩)

end MultiAnalyticData

end FloerAnalysis
