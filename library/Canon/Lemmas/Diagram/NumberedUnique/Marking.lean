/-
One code, one link, with the numbers of the components.
-/
import Canon.Lemmas.Diagram.Layout.FreeArcs
import Canon.Lemmas.Diagram.Layout.OfMarking
import Canon.Lemmas.Diagram.PresentsReorient
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# Marked diagrams of one code

Two links with marked diagrams of one oriented code are isotopic, the numbers of their components
being matched as the markings match them.

## Main results

* `Diagram.PD.IsMarking.exists_isotopicB_reindex`
-/

open scoped Manifold

namespace Diagram.PD

variable {k : ℕ} {P : PD} {o o' : P.Orientation}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
  {D D' : PlaneDiagram k} {comp comp' : P.Dart → Fin k} {par par' : P.Dart → ℝ}

/-- **Links with marked diagrams of one oriented code** are isotopic after the renumbering that
carries one marking to the other. -/
theorem IsMarking.exists_isotopicB_reindex (hm : P.IsMarking o D comp par)
    (hm' : P.IsMarking o D' comp' par') (hD : D.IsDiagramOf L) (hD' : D'.IsDiagramOf L') :
    ∃ σ : Equiv.Perm (Fin k), (∀ d, σ (comp d) = comp' d) ∧ L.IsotopicB (L'.reindex σ) := by
  obtain ⟨L₁, hL₁, hP⟩ := hD
  obtain ⟨L₂, hL₂, hP'⟩ := hD'
  obtain ⟨σ, φ, hφ, hplace⟩ := hm.isCourse.exists_reparam hm'.isCourse
  obtain ⟨T, -, hT, hT'⟩ := hm.isCourse.frame.exists_forest_avoiding ∅ (fun e he => he.elim)
  obtain ⟨η, hη⟩ := ({ hm.isCourse.frame with tree := T } :
    Layout.Frame k).eventually_isMargin.exists
  obtain ⟨p, z, hp, hs, hpe⟩ := hm.isCourse.exists_layout T hP (σ := 1) (φ := fun _ => id)
    (fun _ => isCircleReparam_id) (fun d => ⟨rfl, 0, by simp⟩) hm.2.1 hm.2.2.1 hm.2.2.2.1 hη
    (rank := fun _ => 0) fun x y e hne hpair => absurd
      (hm.isCourse.isPair_of_doublePoint hm (σ := 1) (φ := fun _ => id)
        (fun _ => isCircleReparam_id) (fun d => ⟨rfl, 0, by simp⟩) e hne) hpair
  obtain ⟨q, w, hq, hs', hqe⟩ := hm.isCourse.exists_layout T hP' hφ hplace hm'.2.1 hm'.2.2.1
    hm'.2.2.2.1 hη (rank := fun _ => 0) fun x y e hne hpair => absurd
      (hm.isCourse.isPair_of_doublePoint hm' hφ hplace e hne) hpair
  obtain ⟨hs₁, hs₂, hiso⟩ := hp.spatiallyJoined hq hT hT'
  rw [Knot.Link.reindex_one] at hpe
  exact ⟨σ, fun d => (hplace d).1,
    hL₁.trans (hpe.symm.trans (hiso.trans (hqe.trans (hL₂.reindex σ).symm)))⟩

/-- **Marked diagrams of one code in two directions**: if the directions differ on whole
components, by `ε`, the components so numbered are reversed. -/
theorem IsMarking.exists_isotopicB_reorient (hm : P.IsMarking o D comp par)
    (hm' : P.IsMarking o' D' comp' par') (hD : D.IsDiagramOf L) (hD' : D'.IsDiagramOf L')
    (ε : Fin k → Bool) (hε : ∀ d, o.out d = (o'.out d != ε (comp' d))) :
    ∃ σ : Equiv.Perm (Fin k), (∀ d, σ (comp d) = comp' d) ∧
      L.IsotopicB ((L'.reorient ε).reindex σ) :=
  hm.exists_isotopicB_reindex (hm'.reorient ε hε) hD (hD'.reorient ε)

end Diagram.PD
