/-
Continuity of the moved representatives in all variables.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledRep

/-!
# Continuity of the moved representatives

The potential of a representative moved with the scaling of a family is continuous in parameters
and the point together where the potential and the structures before and after scaling are.

## Main results

* `FarFloer.Signs.continuousOn_scaledTriangleRep_potential`: continuity in all variables.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer
open FloerAnalysis (EndomorphismFamily)
open FarFloer.ContactIndependence (triangleStrip cornerCoordinate cornerDerivative scaleBy)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- **The moved potential is continuous** in the parameters and the point together. -/
theorem continuousOn_scaledTriangleRep_potential {Z : Type*} [TopologicalSpace Z]
    {r : Z → StripRep d X} {K : Z → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {t : Z → ℝ} {S : Set Z}
    (hB : ContinuousOn (fun a : Z × (ℝ × ℝ) => (r a.1).potential a.2) (S ×ˢ triangleStrip))
    (hA : ContinuousOn (fun a : Z × (ℝ × ℝ) =>
      ContactIndependence.frameStructure (r a.1) (K a.1) a.2) (S ×ˢ triangleStrip))
    (hAt : ContinuousOn (fun a : Z × (ℝ × ℝ) =>
      ContactIndependence.frameStructure (r a.1) (scaledFamily (t a.1) (K a.1)) a.2)
      (S ×ˢ triangleStrip)) :
    ContinuousOn (fun a : Z × (ℝ × ℝ) => (scaledTriangleRep (r a.1) (K a.1) (t a.1)).potential a.2)
      (S ×ˢ triangleStrip) := by
  rintro ⟨z, p⟩ ⟨hz, hp⟩
  by_cases hs : (1 / 2 : ℝ) ≤ p.1
  · -- right of the middle line the cut-off vanishes nearby
    have hev := eventually_neg_one_le_snd_cornerCoordinate hp hs
    refine (hB (z, p) ⟨hz, hp⟩).congr_of_eventuallyEq ?_
      (scaledTriangleRep_potential_of_le (hev.self_of_nhdsWithin hp))
    rw [nhdsWithin_prod_eq]
    filter_upwards [hev.prod_inr (𝓝[S] z)] with a ha
    exact scaledTriangleRep_potential_of_le ha
  · rw [not_le] at hs
    set T := triangleStrip ∩ {q : ℝ × ℝ | q.1 < 1 / 2}
    have hT : T ∈ 𝓝[triangleStrip] p :=
      inter_mem_nhdsWithin _ ((isOpen_lt continuous_fst continuous_const).mem_nhds hs)
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := S ×ˢ T) ?_
      (by rw [nhdsWithin_prod_eq]; exact prod_mem_prod self_mem_nhdsWithin hT)
    have hc : ContinuousOn cornerCoordinate T := contDiffOn_cornerCoordinate.continuousOn
    have hd : ContinuousOn (fun q => starRingEnd ℂ (cornerDerivative (cornerCoordinate q))) T :=
      Complex.conjCLE.continuous.comp_continuousOn
        ((contDiffOn_cornerDerivative.comp contDiffOn_cornerCoordinate
          fun q hq => (cornerCoordinate_mem hq.1 hq.2).2).continuousOn)
    have hd0 : ∀ q ∈ T, starRingEnd ℂ (cornerDerivative (cornerCoordinate q)) ≠ 0 := fun q hq =>
      (map_ne_zero _).2 (cornerDerivative_ne_zero (cornerCoordinate_mem hq.1 hq.2).2)
    have hsnd : MapsTo (fun a : Z × (ℝ × ℝ) => a.2) (S ×ˢ T) T := fun a ha => ha.2
    have hsub : S ×ˢ T ⊆ S ×ˢ triangleStrip := prod_mono_right inter_subset_left
    have hsc : ∀ {f : Z × (ℝ × ℝ) → ℂ} {A : Z × (ℝ × ℝ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
        ContinuousOn f (S ×ˢ T) → ContinuousOn A (S ×ˢ T) →
          ContinuousOn (fun a => scaleBy (f a) (A a)) (S ×ˢ T) :=
      fun hf hg => ((Complex.continuous_re.comp_continuousOn hf).smul continuousOn_const).add
        ((Complex.continuous_im.comp_continuousOn hf).smul hg)
    have hD := hd.comp continuous_snd.continuousOn hsnd
    exact ((hB.mono hsub).add ((Real.smoothTransition.continuous.comp_continuousOn
      (continuousOn_const.sub (continuous_snd.comp_continuousOn
        (hc.comp continuous_snd.continuousOn hsnd)))).smul
      (((hsc (hD.inv₀ fun a ha => hd0 _ ha.2) (hAt.mono hsub)).mul
        ((hsc hD (hA.mono hsub)).mul (hB.mono hsub))).sub (hB.mono hsub)))) (z, p) ⟨hz, hp, hs⟩

end FarFloer.Signs

end
