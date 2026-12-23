/-
The mirror image of a bordered diagram.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.Links3.HeegaardDiagram.ConjugateSurface
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# The mirror image of a diagram

The curves of a bordered diagram, on the surface with the opposite complex structure, form a
diagram for the reversed pointed matched circle.

## Main definitions

* `BorderedFloer.AnalyticBorderedDiagram.mirror`: the mirror image.
-/

open scoped Manifold ContDiff Real ComplexConjugate
open Set Published3 Published3.ConjugateSurface

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A holomorphic function followed by conjugation is holomorphic on the conjugate surface. -/
theorem mdifferentiableAt_conj_comp {f : S → ℂ} {p : S} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun q => conj (f ((of S).symm q))) (of S p) := by
  obtain ⟨hc, hd⟩ := (mdifferentiableAt_iff _ _).1 hf
  refine (mdifferentiableAt_iff _ _).2 ⟨Complex.continuous_conj.continuousAt.comp
    (hc.comp' (of S).symm.continuous.continuousAt), ?_⟩
  rw [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at hd ⊢
  have h := hd.conj_conj
  exact h

/-- Conjugation followed by a holomorphic curve is holomorphic into the conjugate surface. -/
theorem mdifferentiableAt_of_comp_conj {g : ℂ → S} {z : ℂ}
    (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (conj z)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => of S (g (conj w))) z := by
  obtain ⟨hc, hd⟩ := (mdifferentiableAt_iff _ _).1 hg
  refine (mdifferentiableAt_iff _ _).2 ⟨(of S).continuous.continuousAt.comp
    (hc.comp' Complex.continuous_conj.continuousAt), ?_⟩
  rw [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at hd ⊢
  have h := hd.conj_conj
  rw [extChartAt_self_eq, modelWithCornersSelf_coe, id, Complex.conj_conj] at h
  exact h

end

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The **mirror image** of a bordered diagram: its curves on the surface with the opposite complex
structure, with the points of the reversed circle in the opposite directions. -/
def mirror (H : AnalyticBorderedDiagram Z) : AnalyticBorderedDiagram Z.reverse where
  Surface := ConjugateSurface H.Surface
  compactSpace := (of H.Surface).compactSpace
  connectedSpace := (of H.Surface).surjective.connectedSpace (of H.Surface).continuous
  alphaCount := H.alphaCount
  genus_spec := H.genus_spec.map (of H.Surface).symm.trans
  puncture := of H.Surface H.puncture
  endChart := ConjugateSurface.chart H.endChart
  endChart_spec := by
    obtain ⟨hp, hp0, ht, hd, hd'⟩ := H.endChart_spec
    have htgt : (ConjugateSurface.chart H.endChart).target = Metric.ball 0 1 := by
      ext z
      show conj z ∈ H.endChart.target ↔ _
      rw [ht, mem_ball_zero_iff, mem_ball_zero_iff, Complex.norm_conj]
    refine ⟨hp, (congrArg conj hp0).trans (map_zero _), htgt, fun q hq => ?_, fun z hz => ?_⟩
    · exact (mdifferentiableAt_conj_comp (hd.mdifferentiableAt
        (H.endChart.open_source.mem_nhds hq))).mdifferentiableWithinAt
    · exact (mdifferentiableAt_of_comp_conj (hd'.mdifferentiableAt
        (H.endChart.open_target.mem_nhds hz))).mdifferentiableWithinAt
  angle q := -H.angle q.rev - 2 * π
  angle_spec := ⟨fun _ _ h => sub_lt_sub_right (neg_lt_neg (H.angle_spec.1 (Fin.rev_lt_rev.2 h))) _,
    fun q => ⟨by linarith [(H.angle_spec.2 q.rev).2], by linarith [(H.angle_spec.2 q.rev).1]⟩⟩
  beta j := of H.Surface ∘ H.beta j
  alpha i := of H.Surface ∘ H.alpha i
  arc i := of H.Surface ∘ H.arc i
  circle_spec := by
    obtain ⟨hβ, hα, hdβ, hdα⟩ := H.circle_spec
    refine ⟨fun j => ⟨(hβ j).1.diffeomorph_comp (diffeomorph H.Surface), (hβ j).2⟩,
      fun i => ⟨(hα i).1.diffeomorph_comp (diffeomorph H.Surface), (hα i).2⟩, hdβ, hdα⟩
  arc_spec := by
    refine ⟨fun i => ?_, H.arc_spec.2⟩
    obtain ⟨he, h1, hs, hd⟩ := H.arc_spec.1 i
    refine ⟨(of H.Surface).isEmbedding.comp he, h1, fun s h => ⟨?_, ?_⟩, hd⟩
    · exact contMDiff_of.contMDiffAt.comp s (hs s h).1
    · rw [velocity_of_comp]
      exact (map_ne_zero _).2 (hs s h).2
  arc_rays i z hz := by
    refine (H.arc_rays i (conj z) (by simpa using hz)).trans <| or_congr (map_eq_zero _) <|
      Fin.revPerm.exists_congr fun q => and_congr (by simp [PointedMatchedCircle.reverse]) ?_
    rw [← (starRingEnd ℂ).injective.eq_iff, Complex.conj_conj, map_mul, Complex.conj_ofReal,
      Complex.norm_conj, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Fin.revPerm_apply, Fin.rev_rev, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    simp
  transverse := by
    refine ⟨fun i j s t h => ?_, fun i j s t h => ?_⟩
    · rw [velocity_of_comp, velocity_of_comp, ← map_mul, Complex.conj_im]
      exact neg_ne_zero.2 (H.transverse.1 i j s t h)
    · rw [velocity_of_comp, velocity_of_comp, ← map_mul, Complex.conj_im]
      exact neg_ne_zero.2 (H.transverse.2 i j s t h)
  connected := H.connected

end BorderedFloer.AnalyticBorderedDiagram
