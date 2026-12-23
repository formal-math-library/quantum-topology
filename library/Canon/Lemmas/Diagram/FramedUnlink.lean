/-
The crossingless diagrams of the framed unlinks.
-/
import Canon.Diagram.FramedDiagram
import Canon.Knot.Standard
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Knot.Isotopy

/-!
# Crossingless diagrams of framed unlinks

* `Diagram.PD.isFramedDiagramOfSphere_unlink`: the code without crossings with `k` circles, with
  integers written on the circles, is a diagram of the trivial link with `k` components framed by
  these integers.
* `Diagram.PD.isFramedDiagramOfSphere_unknot`: the round circle with the integer `n` is a diagram
  of the unknot with framing `n`.
-/

open scoped Manifold ContDiff

namespace Diagram.PD

/-- The code without crossings with `k` circles, with any integers written on the circles, is a
diagram of the trivial link with `k` components framed by these integers: for framings `g` of the
link there is a matching `e` of the circles with the components such that the integers `g ∘ e` on
the circles work. -/
theorem isFramedDiagramOfSphere_unlink (k : ℕ) (g : Fin k → ℤ)
    (o : (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, k⟩ : PD).Orientation) :
    ∃ e : (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
        PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, k⟩ : PD).Component ≃ Fin k,
      (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
        PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, k⟩ : PD).IsFramedDiagramOfSphere o
          (fun s => g (e s)) ⟨(Knot.unlink k).toSphere, g⟩ := by
  set D : PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, k⟩
  have : IsEmpty D.Dart := by
    refine ⟨fun d => ?_⟩
    exact (d.1 : Fin 0).elim0
  have : IsEmpty (Quotient D.componentSetoid) :=
    ⟨fun q => Quotient.inductionOn q fun d => isEmptyElim d⟩
  let e : D.Component ≃ Fin k := Equiv.emptySum (Quotient D.componentSetoid) (Fin k)
  refine ⟨e, Knot.unlink k,
    PlaneDiagram.ofLinkInjective (Knot.unlink k)
      (Knot.vertProj_deriv_ne_zero_of_flat _ (Knot.unlink_apply_two k))
      (Knot.sameParam_of_vertProj_eq_of_flat _ (Knot.unlink_apply_two k)),
    fun d => isEmptyElim d, fun d => isEmptyElim d, e, Knot.Link.IsotopicB.refl _,
    PlaneDiagram.isProjectionOf_ofLink _ _ _ _, ?_, fun d => isEmptyElim d, fun _ => rfl⟩
  have hcr := PlaneDiagram.crossings_ofLinkInjective (Knot.unlink k)
    (Knot.vertProj_deriv_ne_zero_of_flat _ (Knot.unlink_apply_two k))
    (Knot.sameParam_of_vertProj_eq_of_flat _ (Knot.unlink_apply_two k))
  refine ⟨fun d => isEmptyElim d, fun c => (c : Fin 0).elim0, fun c => (c : Fin 0).elim0,
    fun c => (c : Fin 0).elim0, ?_, fun d => isEmptyElim d, ?_⟩
  · rw [hcr]
    have hu : (Set.univ : Set D.Crossing) = ∅ :=
      Set.eq_empty_of_forall_notMem fun c _ => (c : Fin 0).elim0
    rw [hu]
    exact Set.bijOn_empty _
  · rw [hcr]
    simp

/-- The round circle with the integer `n` written on it is a diagram of the unknot with framing
`n`. -/
theorem isFramedDiagramOfSphere_unknot (n : ℤ)
    (o : (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩ : PD).Orientation) :
    (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩ : PD).IsFramedDiagramOfSphere o
        (fun _ => n) ⟨(Knot.unlink 1).toSphere, fun _ => n⟩ := by
  obtain ⟨e, h⟩ := isFramedDiagramOfSphere_unlink 1 (fun _ => n) o
  exact h

end Diagram.PD
