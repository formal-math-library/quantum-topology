/-
Diagrams of one code, and of a code and its subdivision, with numbered components.
-/
import Canon.Lemmas.Diagram.Layout.FreeArcs
import Canon.Lemmas.Diagram.Layout.OfSubdivision

/-!
# One code, one link with numbered components

Two layouts of one frame with a spanning forest have isotopic links, the numbers of the
components kept.  So a code whose darts carry the numbers of their curves determines the link
with numbered components, and so does a code subdivided at two arcs.

## Main results

* `Diagram.PD.IsSubdivision.isotopicB`: a subdivided code has the numbered link of the code.
* `Diagram.PD.IsMarking.isotopicB`: one numbered code, one numbered link.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D D' : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- **A second move on a numbered code.**  Let `Y` be `P` subdivided at two arcs whose ends are
joined by other arcs, and let the old darts keep their numbers up to the renumbering `σ`.  Then
the link of `P` is the link of `Y` renumbered by `σ`. -/
theorem IsSubdivision.isotopicB {Y : PD} {o' : Y.Orientation} {f : P.Crossing → Y.Crossing}
    {d : Bool → P.Dart} {z : Bool → Bool → Y.Dart} {ov : Bool}
    (h : IsSubdivision o o' f d z ov) {comp' : Y.Dart → Fin k} {par' : Y.Dart → ℝ}
    (hm : P.IsMarking o D comp par) (hm' : Y.IsMarking o' D' comp' par')
    (hjoin : ∀ b, Relation.EqvGen (fun c c' : P.Crossing => ∃ a : P.Dart,
      a.1 = c ∧ (P.edge a).1 = c' ∧ ∀ b, a ≠ d b ∧ a ≠ P.edge (d b))
        (d b).1 (P.edge (d b)).1)
    (hL : D.IsDiagramOf L) (hL' : D'.IsDiagramOf L') {σ : Equiv.Perm (Fin k)}
    (hσ : ∀ a, σ (comp a) = comp' (f a.1, a.2)) : L.IsotopicB (L'.reindex σ) := by
  obtain ⟨L₁, hL₁, hD⟩ := hL
  obtain ⟨L₂, hL₂, hD'⟩ := hL'
  obtain ⟨F, η, rank, p, z, q, w, hF, hS, hp, hq, ⟨hsp, e⟩, hsq, e'⟩ :=
    h.exists_layouts hm hm' hjoin hD hD' hσ
  obtain ⟨hsp', hsq', hiso⟩ := hp.spatiallyJoined hq hF hS
  exact hL₁.trans (e.symm.trans (hiso.trans (e'.trans (hL₂.symm.reindex σ))))

/-- **One numbered code, one numbered link.**  If one code is marked on two diagrams and every
dart is on the curves with the same number, up to the renumbering `σ`, then the two links are
isotopic, the second renumbered by `σ`. -/
theorem IsMarking.isotopicB {comp' : P.Dart → Fin k} {par' : P.Dart → ℝ}
    (hm : P.IsMarking o D comp par) (hm' : P.IsMarking o D' comp' par') (hL : D.IsDiagramOf L)
    (hL' : D'.IsDiagramOf L') {σ : Equiv.Perm (Fin k)} (hσ : ∀ a, σ (comp a) = comp' a) :
    L.IsotopicB (L'.reindex σ) := by
  obtain ⟨L₁, hL₁, hD⟩ := hL
  obtain ⟨L₂, hL₂, hD'⟩ := hL'
  obtain ⟨φ, hφ, hplace⟩ := hm.isCourse.exists_reparam_of_eq hm'.isCourse hσ
  obtain ⟨T, -, hT, hT'⟩ := hm.isCourse.frame.exists_forest_avoiding ∅ (fun e he => he.elim)
  obtain ⟨η, hη⟩ := ({ hm.isCourse.frame with tree := T } :
    Layout.Frame k).eventually_isMargin.exists
  obtain ⟨p, z, hp, hs, hpe⟩ := hm.isCourse.exists_layout T hD (σ := 1) (φ := fun _ => id)
    (fun _ => isCircleReparam_id) (fun d => ⟨rfl, 0, by simp⟩) hm.2.1 hm.2.2.1 hm.2.2.2.1 hη
    (rank := fun _ => 0) fun x y e hne hpair => absurd
      (hm.isCourse.isPair_of_doublePoint hm (σ := 1) (φ := fun _ => id)
        (fun _ => isCircleReparam_id) (fun d => ⟨rfl, 0, by simp⟩) e hne) hpair
  obtain ⟨q, w, hq, hs', hqe⟩ := hm.isCourse.exists_layout T hD' hφ hplace hm'.2.1 hm'.2.2.1
    hm'.2.2.2.1 hη (rank := fun _ => 0) fun x y e hne hpair => absurd
      (hm.isCourse.isPair_of_doublePoint hm' hφ hplace e hne) hpair
  obtain ⟨hsp', hsq', hiso⟩ := hp.spatiallyJoined hq hT hT'
  exact hL₁.trans (hpe.symm.trans (hiso.trans (hqe.trans (hL₂.symm.reindex σ))))

end PD

end Diagram
