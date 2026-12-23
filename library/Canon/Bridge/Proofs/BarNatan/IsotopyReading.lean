import Canon.Bridge.Proofs.BarNatan.CircleReading
import Canon.Bridge.Proofs.BarNatan.IsotopyValue

/-!
# Every reading of an isotopy of the plane has the value

The renaming that a reading of an isotopy of the plane induces is that of the isotopy, so the map
of every reading is the value.

## Main results

* `Knot.IsIsotopyStep.isStepValue`.
-/

noncomputable section

open CategoryTheory Canon Canon.BarNatan Canon.LinkHomology
open scoped Manifold

namespace Knot

open Knot.MovieStep

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The map of every reading of an isotopy of the plane is the value. -/
theorem IsIsotopyStep.isStepValue (hk : s.kind = .isotopy) (h : IsIsotopyStep F G E s)
    {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)} (hμ : μ.Underlies s) :
    IsStepValue μ F G E := by
  obtain ⟨M, hw, hdart, hloop, -, -⟩ := h.exists_relabelling
  obtain ⟨E₀, E₁, pre, step, post⟩ := μ
  cases step with
  | relabel N =>
    obtain ⟨-, hd, hl, -, -⟩ := hμ
    set R := LinkDiagram.Relabelling.between (identityRelabelling (X.1.toLinkDiagram X.2)) pre
    have hcr : ∀ c : Fin E₀.numCrossings,
        M.crossing (R.crossing c) = post.crossing (N.crossing c) := fun c => by
      obtain ⟨c, rfl⟩ := pre.crossing.surjective c
      have e := (hdart (c, 0) (post.crossing (N.crossing (pre.crossing c)), 0)).1 ((hd _ _).2
        ⟨(DressedStep.stepRel_crossing_iff _ _ _).2 ⟨_, rfl, rfl⟩, rfl⟩)
      exact (congrArg M.crossing (pre.crossing.symm_apply_apply c)).trans (congrArg Prod.fst e).symm
    have hkr : ∀ k : Fin E₀.numFreeCircles,
        M.circle (R.circle k) = post.circle (N.circle k) := fun k => by
      obtain ⟨k, rfl⟩ := pre.circle.surjective k
      have e := (hloop k (post.circle (N.circle (pre.circle k)))).1 ((hl _ _).2
        ((DressedStep.stepRel_circle_iff _ _ _).2 ⟨_, rfl, rfl⟩))
      refine (congrArg M.circle (pre.circle.symm_apply_apply k)).trans ?_
      exact e
    -- the composite relabelling from the pulled back source
    let P : E₀.Relabelling (Y.1.toLinkDiagram Y.2) :=
      { crossing := N.crossing.trans post.crossing
        circle := N.circle.trans post.circle
        isPositive_eq := fun c => (post.isPositive_eq _).trans (N.isPositive_eq c)
        edge_eq := fun x => by
          have e : ∀ z : Fin E₀.numCrossings × Fin 4,
              Prod.map (N.crossing.trans post.crossing) id z =
                Prod.map post.crossing id (Prod.map N.crossing id z) := fun _ => rfl
          rw [e, e, N.edge_eq, post.edge_eq] }
    have hw' : (Canon.LinkHomology.MovieStep.relabel N).IsSweptOut E.toSlab 0 1
        (F.toDrawing.pullback R) (G.toDrawing.pullback post) :=
      (hw.pullback_source R P (fun c => (hcr c).symm) (fun k => (hkr k).symm)).pullback_target
        post N (fun _ => rfl) (fun _ => rfl)
    refine isStepValue_of_sweptOut (T := E.toSlab) (.refl _) ⟨_, _, pre, .relabel N, post⟩
      (F.toDrawing.pullback R) (G.toDrawing.pullback post) ⟨fun c i => ?_, fun k => ?_⟩
      ⟨fun _ _ => rfl, fun _ => rfl⟩ hw'
    · show F.toDrawing.strand (pre.crossing.symm (pre.crossing c), i) = _
      rw [Equiv.symm_apply_apply]
    · show ((F.toDrawing.freeCircle (pre.circle.symm (pre.circle k))).1 :
        Fin F.link.toPeriodOne.numComponents) = _
      rw [Equiv.symm_apply_apply]
  | _ => exact absurd (hμ.1.trans hk) (by simp [Canon.LinkHomology.MovieStep.codeKind])

end Knot

end
