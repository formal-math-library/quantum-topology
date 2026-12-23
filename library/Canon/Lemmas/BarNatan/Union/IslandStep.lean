/-
A Reidemeister move of a link diagram in a hole of an arc diagram.
-/
import Canon.Lemmas.BarNatan.Assembly.SharedCurves
import Canon.Lemmas.BarNatan.Union.Island
import Canon.Lemmas.BarNatan.Union.StepNames

/-!
# A move on an island

A link diagram in a hole without marked points changes, and the rest of the diagram stays.  Then the
step between codes is the one of the link diagram, beside the record of the rest.

## Main results

* `BarNatan.OrientedPlanarArcCode.Assembly.exists_stepOfCurves_eq_beside`.
-/

namespace BarNatan.OrientedPlanarArcCode.Assembly

variable {d : ℕ} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)} {X Y P W V : OrientedTangleDiagram []}

/-- **A move on an island** is a move beside the record `P` of the rest, whose curves stay. -/
theorem exists_stepOfCurves_eq_beside
    (A₀ : D.Assembly (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) P)
    (A : D.Assembly (withActive X T) W) (B : D.Assembly (withActive Y T) V)
    (K : X.Strand → Y.Strand → Prop) :
    ∃ (u : OrientedTangleDiagram.Union X (P.withBase (A₀.innerRegion ⟨0, (0 : Fin 1)⟩))
        (W.withBase (A.innerRegion ⟨0, X.base none⟩)))
      (v : OrientedTangleDiagram.Union Y (P.withBase (A₀.innerRegion ⟨0, (0 : Fin 1)⟩))
        (V.withBase (B.innerRegion ⟨0, Y.base none⟩))),
      W.base none = u.regionRight (P.base none) ∧ V.base none = v.regionRight (P.base none) ∧
        stepOfCurves (X := W) (Y := V) (A.Share B (Fin.cases K fun _ => Eq)) =
          Knot.MovieStep.beside u.toCodeUnion v.toCodeUnion (stepOfCurves K) ∧
        ∀ p w, A.Share B (Fin.cases K fun _ => Eq) (u.swap.strand p) w → w = v.swap.strand p := by
  obtain ⟨u, -, hu, hui, huo, hus⟩ := A₀.exists_union A
  obtain ⟨v, -, hv, hvi, hvo, hvs⟩ := A₀.exists_union B
  have key : ∀ w w', A.Share B (Fin.cases K fun _ => Eq) w w' ↔
      (∃ a b, K a b ∧ u.strand a = w ∧ v.strand b = w') ∨
        ∃ p, u.swap.strand p = w ∧ v.swap.strand p = w' := fun w w' => by
    constructor
    · rintro (⟨c, rfl, rfl⟩ | ⟨i, c, c', h, rfl, rfl⟩)
      · exact .inr ⟨_, huo c, hvo c⟩
      · induction i using Fin.cases with
        | zero => exact .inl ⟨c, c', h, hui c, hvi c'⟩
        | succ j =>
          obtain rfl : c = c' := h
          exact .inr ⟨_, hus j c, hvs j c⟩
    · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨p, rfl, rfl⟩)
      · exact .inr ⟨0, a, b, h, (hui a).symm, (hvi b).symm⟩
      · rcases A₀.isGlued.cover p with ⟨c, rfl⟩ | ⟨⟨i, c⟩, rfl⟩
        · exact .inl ⟨c, (huo c).symm, (hvo c).symm⟩
        · induction i using Fin.cases with
          | zero => exact isEmptyElim (α := (OrientedTangleDiagram.circles 0 Fin.elim0).Strand) c
          | succ j => exact .inr ⟨j.succ, c, c, rfl, (hus j c).symm, (hvs j c).symm⟩
  have key' : ∀ p w, A.Share B (Fin.cases K fun _ => Eq) (u.swap.strand p) w →
      w = v.swap.strand p := fun p w h => by
    rcases (key _ _).1 h with ⟨a, b, -, ha, -⟩ | ⟨q, hq, rfl⟩
    exacts [(u.strand_ne_swap _ _ ha).elim, congrArg _ (u.swap.strand_injective hq)]
  refine ⟨u, v, hu, hv, stepOfCurves_beside u v (fun a b => (key _ _).trans ⟨?_, fun h =>
    .inl ⟨a, b, h, rfl, rfl⟩⟩)
    (fun p q => ⟨fun h => (v.swap.strand_injective (key' p _ h)).symm, ?_⟩) (fun a q h => ?_)
    fun p b h => v.strand_ne_swap _ _ (key' p _ h), key'⟩
  · rintro (⟨a', b', h, ha, hb⟩ | ⟨p, hp, -⟩)
    · exact u.strand_injective ha ▸ v.strand_injective hb ▸ h
    · exact (u.strand_ne_swap _ _ hp.symm).elim
  · rintro rfl
    exact (key _ _).2 (.inr ⟨p, rfl, rfl⟩)
  · rcases (key _ _).1 h with ⟨a', b', -, -, hb⟩ | ⟨p, hp, -⟩
    exacts [v.strand_ne_swap _ _ hb, u.strand_ne_swap _ _ hp.symm]

end BarNatan.OrientedPlanarArcCode.Assembly
