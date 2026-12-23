import Canon.Lemmas.BordismPresentation.StringNet.Marked.Basic
import Canon.Lemmas.BordismPresentation.StringNet.Marked.SameLegs

/-!
# Graphs at a marked point

## Main results

* `BordismPresentation.StringNets.IsMarkedGraph.sameStar`: at a marked point two graphs coincide.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U P : Set S} {I : Type*} {v : I → ℝ → S} {V : I → C}

/-- At a marked point two graphs coincide. -/
theorem IsMarkedGraph.sameStar {G G' : ColouredGraph C σ U}
    (hG : IsMarkedGraph P v V G.toGraphData) (hG' : IsMarkedGraph P v V G'.toGraphData) (i : I)
    {p : Fin G.numVertices} {p' : Fin G'.numVertices} (hp : G.vertex p = v i 0)
    (hp' : G'.vertex p' = v i 0) : SameStar G.toGraphData G'.toGraphData p p' := by
  obtain ⟨q, e, hq, hh, hc, hcol, ε, hε, ψ, h0, hm, hcont, hmaps, he⟩ := hG.leg i
  obtain ⟨q', e', hq', hh', hc', hcol', ε', hε', ψ', h0', hm', hcont', hmaps', he'⟩ := hG'.leg i
  obtain rfl := G.vertex_injective (hp.trans hq.symm)
  obtain rfl := G'.vertex_injective (hp'.trans hq'.symm)
  refine ⟨by simp [GraphData.ends, hh, hh', hcol, hcol'], by simp [hc, hc'],
    fun j a a' ha ha' => ?_⟩
  rw [hh] at ha
  rw [hh'] at ha'
  obtain ⟨rfl, rfl⟩ : a = (e, true) ∧ a' = (e', true) := by
    rcases j with _ | j <;> simp_all
  exact (SameStart.of_time ⟨ε, hε, ψ, h0, hm, hcont, hmaps, he⟩).symm.trans
    (SameStart.of_time ⟨ε', hε', ψ', h0', hm', hcont', hmaps', he'⟩)

end BordismPresentation.StringNets
