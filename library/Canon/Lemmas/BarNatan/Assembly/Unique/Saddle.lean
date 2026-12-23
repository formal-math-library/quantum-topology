/-
Exchanges of tangle diagrams without crossings in a small disk.
-/
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.Assembly.Unique.SameSurface

/-!
# Saddles

If tangle diagrams without crossings are exchanged in a small disk, and only two strands run through
it, exchanges that keep the same curves agree on the crossings.  This applies to saddles.

## Main results

* `BarNatan.Exchange.sameCrossings_of_two`: two strands without crossings.
* `BarNatan.OrientedTangleDiagram.isJoined_saddle`: the strands of a saddle are connected.
-/

namespace BarNatan

open ArcDiagram

variable {s₀ s : List Bool} {L L' : OrientedTangleDiagram s₀} {X Y : OrientedTangleDiagram s}
  {E F : Exchange L L' X Y}

namespace Exchange

/-- **Exchanges of tangle diagrams without crossings**, the second of which has at most two strands,
agree on the crossings if they keep the same curves. -/
theorem sameCrossings_of_two (hL : L.numCrossings = 0) (hL' : L'.numCrossings = 0)
    (hc : ∀ c₁ c₂ c₃ : L'.Strand, c₁ ≠ c₂ → c₃ = c₁ ∨ c₃ = c₂)
    (hk : ∀ u v, E.Keeps u v ↔ F.Keeps u v) : E.SameCrossings F := by
  refine ⟨fun c => Fin.elim0 (hL ▸ c), fun c => Fin.elim0 (hL' ▸ c), fun w => ?_⟩
  obtain ⟨w', h1, h2⟩ := ((E.keepsCrossing_cross w).congr hk).exists_eq_of_two hL hc
  exact ⟨w', h1.symm, h2.symm⟩

end Exchange

namespace OrientedTangleDiagram

/-- The strands of a saddle run between its ends. -/
theorem exists_thru_eq {L : OrientedTangleDiagram s₀} (hL : L.numCrossings = 0)
    (hl : L.arcs.loops = 0) (c : L.Strand) : ∃ q, Curves.thru (Sum.inl q) = c := by
  rcases c.exists_rep with ⟨q | x, rfl⟩ | ⟨l, rfl⟩
  · exact ⟨q, rfl⟩
  · exact Fin.elim0 (hL ▸ x.1)
  · exact Fin.elim0 (hl ▸ l)

/-- The strands before and after a saddle are connected at its ends. -/
theorem isJoined_saddle (a : Bool) : (flat a).IsJoined (turnback a) := by
  intro Z f g h
  have h1 : ∀ q : Fin 4, f (Curves.thru ((flat a).arcs.pair (Sum.inl q))) =
      f (Curves.thru (Sum.inl q)) := fun q => congrArg f (Curves.thru_apply _)
  have h2 : ∀ q : Fin 4, g (Curves.thru ((turnback a).arcs.pair (Sum.inl q))) =
      g (Curves.thru (Sum.inl q)) := fun q => congrArg g (Curves.thru_apply _)
  have h3 : ∀ q : Fin 4, f (Curves.thru (Sum.inl q)) = f (Curves.thru (Sum.inl (0 : Fin 4))) := by
    have h4 : f (Curves.thru (Sum.inl (1 : Fin 4))) = f (Curves.thru (Sum.inl (0 : Fin 4))) :=
      (h 1).trans ((h2 0).trans (h 0).symm)
    intro q
    match q with
    | 0 => rfl
    | 1 => exact h4
    | 2 => exact (h1 1).trans h4
    | 3 => exact h1 0
  exact ⟨f (Curves.thru (Sum.inl (0 : Fin 4))), fun c => by
    obtain ⟨q, rfl⟩ := exists_thru_eq rfl rfl c
    exact h3 q, fun c => by
    obtain ⟨q, rfl⟩ := exists_thru_eq rfl rfl c
    exact (h q).symm.trans (h3 q)⟩

/-- At most two strands run through a saddle. -/
theorem eq_or_eq_turnback (a : Bool) (c₁ c₂ c₃ : (turnback a).Strand) (h : c₁ ≠ c₂) :
    c₃ = c₁ ∨ c₃ = c₂ := by
  have h1 : ∀ q : Fin 4, (Curves.thru ((turnback a).arcs.pair (Sum.inl q)) : (turnback a).Strand) =
      Curves.thru (Sum.inl q) := fun q => Curves.thru_apply _
  have key : ∀ c : (turnback a).Strand, c = Curves.thru (Sum.inl (0 : Fin 4)) ∨
      c = Curves.thru (Sum.inl (2 : Fin 4)) := fun c => by
    obtain ⟨q, rfl⟩ := exists_thru_eq rfl rfl c
    match q with
    | (0 : Fin 4) => exact Or.inl rfl
    | (1 : Fin 4) => exact Or.inl (h1 0)
    | (2 : Fin 4) => exact Or.inr rfl
    | (3 : Fin 4) => exact Or.inr (h1 2)
  rcases key c₁ with rfl | rfl <;> rcases key c₂ with rfl | rfl <;> rcases key c₃ with rfl | rfl <;>
    simp_all

end OrientedTangleDiagram

end BarNatan
