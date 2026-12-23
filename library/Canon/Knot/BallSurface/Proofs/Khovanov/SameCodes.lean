/-
Frames and marked diagrams whose codes differ by a relabelling.
-/
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Bridge.Proofs.Knot.Movie.Frame
import Canon.Lemmas.Diagram.NumberedUnique.Marking
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Other.Proofs.Knot.Diagram.MorseMove
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents

/-!
# One link for relabelled codes

A frame and a marked plane diagram whose codes, read with fixed slots, differ by a relabelling
have isotopic links, after a renumbering of the components.

## Main results

* `FarFloer.HaydenSundberg.exists_isotopicB_of_relabelling`.
-/

noncomputable section

open Diagram
open Canon (LinkDiagram)
open scoped Manifold

namespace FarFloer.HaydenSundberg

/-- A relabelling is an isomorphism of codes. -/
theorem isIso_of_relabelling {D D' : LinkDiagram} (M : D.Relabelling D') : D.IsIso D' :=
  ⟨by simpa using Fintype.card_congr M.circle, M.crossing, M.isPositive_eq, M.edge_eq⟩

/-- **One link for relabelled codes.** -/
theorem exists_isotopicB_of_relabelling {k : ℕ} {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation}
    (M : (P.toLinkDiagram o).Relabelling (P'.toLinkDiagram o'))
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {D D' : PlaneDiagram k} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}
    {comp' : P'.Dart → Fin k} {par' : P'.Dart → ℝ}
    (hm : P.IsMarking o D comp par) (hm' : P'.IsMarking o' D' comp' par')
    (hD : D.IsDiagramOf L) (hD' : D'.IsDiagramOf L') :
    ∃ σ : Equiv.Perm (Fin k), L.IsotopicB (L'.reindex σ) := by
  obtain ⟨e, r, hv, ho⟩ := PD.exists_isIsoVia_of_isIso_toLinkDiagram (isIso_of_relabelling M)
  obtain ⟨σ, -, hσ⟩ := (hv.isMarking hm).exists_isotopicB_reorient hm' hD hD' (fun _ => false)
    fun d => by
      rw [PD.IsIsoVia.mapOrientation_out_apply, ← ho, Equiv.apply_symm_apply]
      exact (Bool.bne_false _).symm
  refine ⟨σ, ?_⟩
  have : L'.reorient (fun _ => false) = L' := Knot.Link.ext fun i t => by simp
  rwa [this] at hσ

end FarFloer.HaydenSundberg

end
