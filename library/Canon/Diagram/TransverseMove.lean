/-
Transverse Reidemeister moves on oriented link diagrams.
-/
import Canon.Diagram.Reidemeister

/-!
# Transverse Reidemeister moves

A sequence of positive stabilisations, conjugations and braid relations changes the closed braid
diagram by oriented Reidemeister moves of ten of the sixteen oriented forms only: a curl with a
positive crossing, two strands pushed over each other where they run in the same direction, and a
triangle whose three sides do not run around it in one sense.

## Main definitions

* `Diagram.PD.IsTransverseReidemeisterMove`: two oriented diagrams differ by a move of one of
  these forms.
-/

namespace Diagram

namespace PD

/-- The oriented forms of the transverse moves, in the parameters of
`IsOrientedReidemeisterMove`.  A curl is positive exactly when the strand meets it first on top
and the loop runs clockwise, or first below and the loop runs counterclockwise.  For the signs of
the crossings top-middle, top-bottom and middle-bottom of a triangle the three sides run around in
one sense exactly when the first and the last agree and the second differs from them. -/
def IsTransverseForm : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool → Prop
  | .inl (ccw, firstOver) => firstOver ≠ ccw
  | .inr (.inl (parallel, _)) => parallel = true
  | .inr (.inr (tm, tb, mb)) => tm = mb → tb = tm

instance : DecidablePred IsTransverseForm := fun τ => by
  unfold IsTransverseForm; split <;> infer_instance

/-- The oriented diagrams `X` and `Y` differ by a **transverse Reidemeister move**: a first move
with a positive crossing (the other version is not allowed), a second move on two strands that
run in the same direction, in either of its two versions, or a third move as it occurs between
closed braids, in any of its six versions.  These are the moves that positive stabilisations and
braid isotopies give on closed braid diagrams.

See more: plamenevskaya-transverse-knots-khovanov p.6
Convention: a version is an oriented form of `IsOrientedReidemeisterMove`; the curl may lie on either side of the strand, and a move and its inverse count alike. -/
def IsTransverseReidemeisterMove (X Y : Σ D : PD, D.Orientation) : Prop :=
  ∃ τ, IsTransverseForm τ ∧ IsOrientedReidemeisterMove τ X Y

instance (X Y : Σ D : PD, D.Orientation) : Decidable (IsTransverseReidemeisterMove X Y) :=
  decidable_of_iff (∃ τ ∈ (Finset.univ : Finset (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)),
    IsTransverseForm τ ∧ IsOrientedReidemeisterMove τ X Y)
    ⟨fun ⟨τ, _, h⟩ => ⟨τ, h⟩, fun ⟨τ, h⟩ => ⟨τ, Finset.mem_univ τ, h⟩⟩

end PD

end Diagram
