/-
The second Reidemeister move, read off its two forms.
-/
import Canon.Diagram.Reidemeister

/-!
# Reading off the second Reidemeister move

The second Reidemeister move of `Canon.Diagram.Reidemeister` asks, besides the bigon, that the two
diagrams have the same genus.  Every diagram is drawn on the sphere, so this always holds
(`Diagram.PD.sameGenus`), and the move is the addition or the removal of a bigon
(`Diagram.PD.isOmega2_iff`); likewise an oriented move of the second kind is the addition of an
oriented bigon (`Diagram.PD.isOrientedMove_bigon_iff`).

Accessors: a move `Ω₂` adds a bigon in one of the two directions
(`Diagram.PD.IsOmega2.addsBigon`) and is symmetric (`Diagram.PD.IsOmega2.symm`); an oriented move
of the second kind adds an oriented bigon (`Diagram.PD.IsOrientedMove.addsOrientedBigon`) and gives
a move `Ω₂` of the underlying diagrams (`Diagram.PD.IsOrientedMove.isOmega2_of_addsBigon`).
-/

namespace Diagram

namespace PD

/-- Any two diagrams have the same genus: both are drawn on the sphere. -/
theorem sameGenus (D D' : PD) : SameGenus D D' := by
  unfold SameGenus
  rw [D.numFaces_eq, D'.numFaces_eq]
  omega

/-- A second Reidemeister move is the addition or the removal of a bigon. -/
theorem isOmega2_iff {D D' : PD} : D.IsOmega2 D' ↔ AddsBigon D D' ∨ AddsBigon D' D :=
  and_iff_left (sameGenus D D')

/-- An oriented move of the second kind is the addition of an oriented bigon. -/
theorem isOrientedMove_bigon_iff {parallel firstPositive : Bool} {X Y : Σ D : PD, D.Orientation} :
    IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y ↔
      AddsOrientedBigon parallel firstPositive X Y :=
  and_iff_left (sameGenus X.1 Y.1)

/-- Two diagrams that differ by a second Reidemeister move: one of them is the other with one
strand pushed over another. -/
theorem IsOmega2.addsBigon {D D' : PD} (h : D.IsOmega2 D') : AddsBigon D D' ∨ AddsBigon D' D :=
  h.1

/-- An oriented Reidemeister move of the second kind adds an oriented bigon. -/
theorem IsOrientedMove.addsOrientedBigon {parallel firstPositive : Bool}
    {X Y : Σ D : PD, D.Orientation}
    (h : IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y) :
    AddsOrientedBigon parallel firstPositive X Y :=
  h.1

/-- The second Reidemeister move is symmetric. -/
theorem IsOmega2.symm {D D' : PD} (h : D.IsOmega2 D') : D'.IsOmega2 D :=
  ⟨h.1.symm, h.2.symm⟩

/-- An oriented Reidemeister move of the second kind whose underlying diagrams differ by the
addition of a bigon is a second Reidemeister move of the underlying diagrams. -/
theorem IsOrientedMove.isOmega2_of_addsBigon {parallel firstPositive : Bool}
    {X Y : Σ D : PD, D.Orientation}
    (h : IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y) (hb : AddsBigon X.1 Y.1) :
    X.1.IsOmega2 Y.1 :=
  ⟨Or.inl hb, h.2⟩

end PD

end Diagram
