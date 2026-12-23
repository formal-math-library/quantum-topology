/-
The three Reidemeister moves between pictures in small disks, without directions.
-/
import Canon.BarNatan.OrientedTangle

/-!
# The local Reidemeister moves without directions

## Main definitions

* `BarNatan.TangleDiagram.ModelMove`: the three Reidemeister moves between the pictures in
  small disks, without directions.
-/

namespace BarNatan

namespace TangleDiagram

/-- The three Reidemeister moves in their local form, each in one direction and one position,
between tangle diagrams in a small disk: the first removes a curl of a strand, the second
separates two strands of which one passes over the other and back, the third moves a strand
across the crossing of two other strands, the three strands lying at three different heights. -/
def ModelMove {k : ℕ} (L L' : TangleDiagram k) : Prop :=
  (∃ b, (⟨k, L, L'⟩ : Σ k, TangleDiagram k × TangleDiagram k) = ⟨2, kink b, strand⟩) ∨
    (⟨k, L, L'⟩ : Σ k, TangleDiagram k × TangleDiagram k) = ⟨4, bigon, parallel⟩ ∨
    ∃ h : Equiv.Perm (Fin 3),
      (⟨k, L, L'⟩ : Σ k, TangleDiagram k × TangleDiagram k) = ⟨6, triangle h, triangle' h⟩

/-- The first local move removes the curl of `kink b`. -/
theorem ModelMove.r1 (b : Bool) : ModelMove (kink b) strand := Or.inl ⟨b, rfl⟩

/-- The second local move separates the two strands of `bigon`. -/
theorem ModelMove.r2 : ModelMove bigon parallel := Or.inr (Or.inl rfl)

/-- The third local move takes `triangle h` to `triangle' h`. -/
theorem ModelMove.r3 (h : Equiv.Perm (Fin 3)) : ModelMove (triangle h) (triangle' h) :=
  Or.inr (Or.inr ⟨h, rfl⟩)

/-- A property of local moves holds as soon as it holds for the three moves. -/
@[cases_eliminator, induction_eliminator]
theorem ModelMove.casesOn' {motive : ∀ {k : ℕ} (L L' : TangleDiagram k), ModelMove L L' → Prop}
    (r1 : ∀ b, motive (kink b) strand (ModelMove.r1 b))
    (r2 : motive bigon parallel ModelMove.r2)
    (r3 : ∀ h, motive (triangle h) (triangle' h) (ModelMove.r3 h))
    {k : ℕ} {L L' : TangleDiagram k} (h : ModelMove L L') : motive L L' h := by
  rcases h with ⟨b, hb⟩ | hb | ⟨p, hp⟩
  · cases hb
    exact r1 b
  · cases hb
    exact r2
  · cases hp
    exact r3 p

end TangleDiagram

end BarNatan
