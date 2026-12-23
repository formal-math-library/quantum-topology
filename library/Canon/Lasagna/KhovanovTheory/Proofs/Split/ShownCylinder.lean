/-
Product cobordisms show renumberings.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.RelabelledFrame
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Beside
import Canon.Lemmas.BarNatan.Union.StepUnion

/-!
# Product cobordisms show renumberings

The product cobordism of a drawn record shows the step that renames nothing, and that of two unions
of the same records shows the renumbering from one union to the other.

## Main results

* `Lasagna.DrawnRecord.isShownBy_cylinder`, `Lasagna.DrawnRecord.isShownBy_cylinder_beside`.
-/

noncomputable section

open BarNatan
open scoped Manifold

namespace Lasagna.DrawnRecord

variable {X Y : DrawnRecord} {W W' : OrientedTangleDiagram []}

/-- The product cobordism shows the step that renames nothing. -/
theorem isShownBy_cylinder (X : DrawnRecord) :
    (MovieStep.relabel _ _ _ X.diagram.isRelabelling_id).toKnot.IsShownBy X.frame X.frame
      (Knot.LinkCobordism.cylinder X.link) := by
  have hd : ∀ d, (X.diagram.isRelabelling_id).mapDart d = d := fun d =>
    Prod.ext rfl (add_zero d.2)
  exact Knot.MovieStep.isShownBy_of_isRealizedBy
    ((X.diagram.isRelabelling_id).isRealizedBy_cylinder (fun d => congrArg _ (hd d))
      (fun d => congrArg _ (hd d)) fun l => rfl)

/-- The product cobordism of two unions of the same records shows their renumbering. -/
theorem isShownBy_cylinder_beside (u : X.diagram.Union Y.diagram W)
    (v : X.diagram.Union Y.diagram W') (h : X.IsLeftOf Y) :
    (MovieStep.relabel _ _ _ (u.isRelabelling v X.diagram.isRelabelling_id
        Y.diagram.isRelabelling_id)).toKnot.IsShownBy (X.beside Y u h).frame (X.beside Y v h).frame
      (Knot.LinkCobordism.cylinder (X.beside Y u h).link) := by
  set R := u.isRelabelling v X.diagram.isRelabelling_id Y.diagram.isRelabelling_id
  have hd : ∀ d, R.mapDart (u.toCodeUnion.dart d) = v.toCodeUnion.dart d := by
    rintro (⟨c, i⟩ | ⟨c, i⟩)
    · refine Prod.ext (u.crossingMap_inl v c) ?_
      show i + R.turn (u.crossing (Sum.inl c)) = i
      rw [show R.turn (u.crossing (Sum.inl c)) = 0 by
        simp [OrientedTangleDiagram.IsRelabelling.turn, OrientedTangleDiagram.Union.turnMap]
        rfl, add_zero]
    · refine Prod.ext (u.crossingMap_inr v c) ?_
      show i + R.turn (u.crossing (Sum.inr c)) = i
      rw [show R.turn (u.crossing (Sum.inr c)) = 0 by
        simp [OrientedTangleDiagram.IsRelabelling.turn, OrientedTangleDiagram.Union.turnMap]
        rfl, add_zero]
  refine Knot.MovieStep.isShownBy_of_isRealizedBy
    (R.isRealizedBy_cylinder (fun d => ?_) (fun d => ?_) fun l => ?_)
  · obtain ⟨d, rfl⟩ := u.toCodeUnion.dart.surjective d
    rw [hd]
    simp only [Knot.Frame.besideComp, Equiv.symm_apply_apply]
  · obtain ⟨d, rfl⟩ := u.toCodeUnion.dart.surjective d
    rw [hd]
    simp only [Knot.Frame.besidePar, Equiv.symm_apply_apply]
  · obtain ⟨l | l, rfl⟩ := u.toCodeUnion.loop.surjective l
    · show ((X.frame.beside v.toCodeUnion Y.frame h.apart).loop (u.loopMap v (Equiv.refl _)
          (Equiv.refl _) (u.loop (Sum.inl l)))).1 = _
      rw [show u.loopMap v (Equiv.refl _) (Equiv.refl _) (u.loop (Sum.inl l)) = v.loop (Sum.inl l)
          by
        simp [OrientedTangleDiagram.Union.loopMap]]
      exact (Knot.Frame.beside_loop_inl v.toCodeUnion X.frame Y.frame h.apart l).trans
        (Knot.Frame.beside_loop_inl u.toCodeUnion X.frame Y.frame h.apart l).symm
    · show ((X.frame.beside v.toCodeUnion Y.frame h.apart).loop (u.loopMap v (Equiv.refl _)
          (Equiv.refl _) (u.loop (Sum.inr l)))).1 = _
      rw [show u.loopMap v (Equiv.refl _) (Equiv.refl _) (u.loop (Sum.inr l)) = v.loop (Sum.inr l)
          by
        simp [OrientedTangleDiagram.Union.loopMap]]
      exact (Knot.Frame.beside_loop_inr v.toCodeUnion X.frame Y.frame h.apart l).trans
        (Knot.Frame.beside_loop_inr u.toCodeUnion X.frame Y.frame h.apart l).symm

end Lasagna.DrawnRecord

end
