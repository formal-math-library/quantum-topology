/-
Exchanges that keep the same curves, and the crossings outside the small disk.
-/
import Canon.Lemmas.BarNatan.Assembly.Unique.KeptCrossings

/-!
# Exchanges that keep the same curves

If two exchanges of the same tangle diagrams keep the same curves, and one of the tangle diagrams is
rigid, they agree: they take place at the same crossings and curves, and leave the other crossings
where they are.

## Main definitions and results

* `BarNatan.Exchange.SameCrossings`: two exchanges agree on the crossings.
* `BarNatan.Exchange.sameCrossings_and_sameCurves`: exchanges of a rigid tangle diagram.
-/

namespace BarNatan

open ArcDiagram

variable {s₀ s : List Bool} {L L' : OrientedTangleDiagram s₀} {X Y : OrientedTangleDiagram s}

/-- A tangle diagram is **plain** if it has no crossings and at most one closed curve. -/
structure OrientedTangleDiagram.IsPlain (L : OrientedTangleDiagram s₀) : Prop where
  numCrossings_eq : L.numCrossings = 0
  loops_le : L.arcs.loops ≤ 1

namespace Exchange

/-- Two exchanges agree on the crossings: they take place at the same crossings, and leave the other
crossings where they are. -/
structure SameCrossings (E F : Exchange L L' X Y) : Prop where
  before : ∀ c, E.before.cross ⟨0, c⟩ = F.before.cross ⟨0, c⟩
  after : ∀ c, E.after.cross ⟨0, c⟩ = F.after.cross ⟨0, c⟩
  rest : ∀ w : E.context.Crossing,
    ∃ w' : F.context.Crossing,
      E.before.cross ⟨w.1.succ, w.2⟩ = F.before.cross ⟨w'.1.succ, w'.2⟩ ∧
      E.after.cross ⟨w.1.succ, w.2⟩ = F.after.cross ⟨w'.1.succ, w'.2⟩

/-- Two exchanges take place at the same curves. -/
structure SameCurves (E F : Exchange L L' X Y) : Prop where
  before : ∀ c, E.before.inner ⟨0, c⟩ = F.before.inner ⟨0, c⟩
  after : ∀ c, E.after.inner ⟨0, c⟩ = F.after.inner ⟨0, c⟩

variable {E F : Exchange L L' X Y}

theorem SameCrossings.symm (h : E.SameCrossings F) : F.SameCrossings E := by
  refine ⟨fun c => (h.before c).symm, fun c => (h.after c).symm, fun w => ?_⟩
  obtain ⟨⟨i, c⟩, hc⟩ := E.before.cross.surjective (F.before.cross ⟨w.1.succ, w.2⟩)
  cases i using Fin.cases with
  | zero =>
    exact absurd (congrArg Sigma.fst (F.before.cross.injective ((h.before c).symm.trans hc)))
      (Fin.succ_ne_zero w.1).symm
  | succ j =>
    obtain ⟨w', h1, h2⟩ := h.rest ⟨j, c⟩
    obtain rfl : w' = w := by
      have h3 := F.before.cross.injective (h1.symm.trans hc)
      obtain ⟨j', c'⟩ := w'
      obtain ⟨k, e⟩ := w
      obtain ⟨h4, h5⟩ := Sigma.mk.inj h3
      obtain rfl := Fin.succ_injective _ h4
      exact congrArg _ (eq_of_heq h5)
    exact ⟨⟨j, c⟩, h1.symm, h2.symm⟩

theorem SameCurves.symm (h : E.SameCurves F) : F.SameCurves E :=
  ⟨fun c => (h.before c).symm, fun c => (h.after c).symm⟩

variable (h : ∀ u v, E.Keeps u v ↔ F.Keeps u v)

include h in
/-- **Exchanges of a rigid tangle diagram** that keep the same curves agree. -/
theorem sameCrossings_and_sameCurves (hL : L.IsRigid) (hL' : L'.IsRigid ∨ L'.IsPlain) :
    E.SameCrossings F ∧ E.SameCurves F := by
  have hs := keeps_symm_iff h
  have h0 := fun c => (cross_eq_of_isRigid h hL c).1
  have h1 := inner_eq_of_isRigid h hL
  have hi : Function.Injective F.before.rest := rest_injective_of_isRigid hL
  have key : ∀ {o o'}, F.before.rest o' = E.before.rest o → F.after.rest o' = E.after.rest o := by
    intro o o' ho
    obtain ⟨o'', h2, h3⟩ := (h _ _).1 ⟨o, rfl, rfl⟩
    obtain rfl := hi (h2.trans ho.symm)
    exact h3
  have h0' : ∀ c, E.after.cross ⟨0, c⟩ = F.after.cross ⟨0, c⟩ := by
    rcases hL' with hL' | hL'
    · exact fun c => (cross_eq_of_isRigid (E := E.symm) (F := F.symm) hs hL' c).1
    · exact fun c => Fin.elim0 (hL'.numCrossings_eq ▸ c)
  refine ⟨⟨h0, h0', fun w => ?_⟩, h1, ?_⟩
  · obtain ⟨w', h2, h3⟩ := ((E.keepsCrossing_cross w).congr h).exists_eq_of_isRigid hL
    exact ⟨w', h2.symm, h3.symm⟩
  · rcases hL' with hL' | hL'
    · exact inner_eq_of_isRigid (E := E.symm) (F := F.symm) hs hL'
    · intro c
      by_cases hc : ∃ q, Curves.thru (Sum.inl q) = c
      · obtain ⟨q, rfl⟩ := hc
        refine (E.after.isGlued_rest.seam q).symm.trans (Eq.trans (key ?_).symm
          (F.after.isGlued_rest.seam q))
        exact (F.before.isGlued_rest.seam q).trans ((h1 _).symm.trans
          (E.before.isGlued_rest.seam q).symm)
      · obtain ⟨c', h2, h3⟩ := exists_inner_eq (E := E.symm) (F := F.symm) hs (not_exists.1 hc)
        have key : ∀ c : L'.Strand, (∀ q, Curves.thru (Sum.inl q) ≠ c) → ∃ l, Curves.closed l = c :=
          fun c hc => by
          rcases c.exists_rep with ⟨q | x, rfl⟩ | h
          · exact absurd rfl (hc q)
          · exact Fin.elim0 (hL'.numCrossings_eq ▸ x.1)
          · exact h
        obtain ⟨l, rfl⟩ := key c (not_exists.1 hc)
        obtain ⟨l', rfl⟩ := key c' h3
        obtain rfl : l' = l := Fin.ext (by have := hL'.loops_le; omega)
        exact h2.symm

end Exchange

end BarNatan
