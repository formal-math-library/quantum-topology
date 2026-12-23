/-
Arcs between open bottom points survive partial closures.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.GridResolution
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TraceKink

/-!
# Turnbacks under partial traces

An arc between two bottom points of a tangle outside the traced strands is an arc of the partial
trace.

## Main results

* `BarNatan.hasTurnback_traceFunctor`: such a tangle has a turnback after tracing.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ArcDiagram (SubstRel substRel_arc substRel_rim_out substIncl SubstEnd)

variable {R : Type} [CommRing R] {a b l : ℕ}

/-- An arc between two open bottom points of a smoothing is an arc of its partial closure. -/
theorem traceArcs_smoothing_bottom_arc (O : Fin 1 → Smoothing ((a + l) + (b + l))) {i j : Fin a}
    (hij : i ≠ j)
    (h : (Smoothing.toDiagram (m := a + l) (n := b + l) (O 0)).1 (Sum.inl (i.castAdd l)) =
      Sum.inl (j.castAdd l)) :
    (Smoothing.toDiagram (m := a) (n := b) ((traceArcs a b l).smoothing O)).1 (Sum.inl i) =
      Sum.inl j := by
  have : IsEmpty (Σ _ : Fin 1, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  change (boundaryEquiv a b).symm
    (((traceArcs a b l).smoothing O).pair (boundaryEquiv a b (Sum.inl i))) = _
  rw [Equiv.symm_apply_eq, (isDrawable_traceArcs a b l).smoothing_pair]
  refine Sum.inl_injective (β := Σ y : Σ _ : Fin 1, Fin 0, Fin y.2.elim0) ?_
  refine (((traceArcs a b l).subst fun i => (O i).toArcDiagram).inl_outerPair _).trans
    (ArcDiagram.subst_pair_eq_of_rel (fun e => hij (Sum.inl_injective
      ((boundaryEquiv a b).injective (Sum.inl_injective e)))) ?_)
  exact ((substRel_rim_out (traceArcs_pair_open_bottom a b l i)).symm.trans
    (substRel_arc (E := fun i => (O i).toArcDiagram) (0 : Fin 1) (congrArg Sum.inl
      ((Smoothing.pair_boundaryEquiv_of_toDiagram rfl _).trans (congrArg _ h))))).trans
    (substRel_rim_out (traceArcs_pair_open_bottom a b l j))

/-- **A turnback outside the traced strands survives the trace.** -/
theorem hasTurnback_traceFunctor (X : ShiftedDotted R ((a + l) + (b + l)))
    (h : BottomTurnback a X) :
    HasTurnback (Smoothing.toDiagram (m := a) (n := b)
      ((traceFunctor a b l R).obj X).smoothing) := by
  obtain ⟨i, j, hi, hj, h⟩ := h
  have hi' : i = (⟨(i : ℕ), hi⟩ : Fin a).castAdd l := Fin.ext rfl
  have hj' : j = (⟨(j : ℕ), hj⟩ : Fin a).castAdd l := Fin.ext rfl
  refine Or.inl ⟨⟨i, hi⟩, ⟨j, hj⟩, traceArcs_smoothing_bottom_arc (fun _ => X.smoothing)
    (fun e => (Smoothing.toDiagram (m := a + l) (n := b + l) X.smoothing).2.2.1 (Sum.inl i)
      (h.trans (congrArg Sum.inl (Fin.ext (congrArg Fin.val e).symm)))) ?_⟩
  rw [← hi', ← hj']
  exact h

end BarNatan

end
