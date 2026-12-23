/-
Tests for the transverse Reidemeister moves.
-/
import Canon.Braid.ClosureDiagram
import Canon.Diagram.TransverseMove
import Canon.Diagram.Witnesses.Moves

/-!
# Tests for `Diagram.PD.IsTransverseReidemeisterMove`

A positive stabilisation, both insertions of a letter with its inverse and all six versions of the
braid relation give transverse moves of closed braid diagrams; a negative curl, a strand pushed
over itself in the opposite direction and a triangle whose sides run around in one sense give
moves that are not transverse.
-/

namespace Diagram.TransverseMoveSanity

open PD

/-- The closure diagram of a word on `n` strands, directed down the braid. -/
abbrev closed (n : ℕ) (w : List (Fin (n - 1) × Bool)) : Σ D : PD, D.Orientation :=
  ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩

/-- Example. A positive stabilisation is a transverse move, with its inverse. -/
theorem positive_stabilisation :
    IsTransverseReidemeisterMove (closed 1 []) (closed 2 [(0, true)]) ∧
      IsTransverseReidemeisterMove (closed 2 [(0, true)]) (closed 1 []) := by
  decide +kernel

/-- Example. A positive curl is allowed with either sense of its loop. -/
theorem positive_curl_both_senses :
    IsTransverseReidemeisterMove (Example.unknotOriented true) Example.kinkOriented ∧
      IsTransverseReidemeisterMove (Example.unknotOriented false) Example.kinkOriented := by
  decide +kernel

/-- Non-example. A negative stabilisation is no transverse move, although it is an oriented first
move. -/
theorem negative_stabilisation :
    ¬ IsTransverseReidemeisterMove (closed 1 []) (closed 2 [(0, false)]) ∧
      ∃ τ, IsOrientedReidemeisterMove (.inl τ) (closed 1 []) (closed 2 [(0, false)]) :=
  ⟨by decide +kernel, (true, true), by decide +kernel⟩

/-- Example. Both versions of the second move on braids: `σ₁σ₁⁻¹` and `σ₁⁻¹σ₁`, inserted after
`σ₂` on three strands. -/
theorem parallel_bigons :
    IsTransverseReidemeisterMove (closed 3 [(1, true)])
        (closed 3 [(1, true), (0, true), (0, false)]) ∧
      IsTransverseReidemeisterMove (closed 3 [(1, true)])
        (closed 3 [(1, true), (0, false), (0, true)]) := by
  decide +kernel

/-- Non-example. A circle pushed over itself makes a second move of two strands that run in
opposite directions, which is no transverse move. -/
theorem antiparallel_bigon :
    ¬ IsTransverseReidemeisterMove (Example.unknotOriented true)
        Example.twoCrossingUnknotOriented ∧
      ∃ b, IsOrientedReidemeisterMove (.inr (.inl (false, b))) (Example.unknotOriented true)
        Example.twoCrossingUnknotOriented :=
  ⟨by decide +kernel, false, by decide +kernel⟩

/-- Example. The six versions of the braid relation in `B₃`: three positive crossings, three
negative ones, and the four mixed versions. -/
theorem braid_relations :
    IsTransverseReidemeisterMove (closed 3 [(0, true), (1, true), (0, true)])
        (closed 3 [(1, true), (0, true), (1, true)]) ∧
      IsTransverseReidemeisterMove (closed 3 [(0, false), (1, false), (0, false)])
        (closed 3 [(1, false), (0, false), (1, false)]) ∧
      IsTransverseReidemeisterMove (closed 3 [(0, true), (1, true), (0, false)])
        (closed 3 [(1, false), (0, true), (1, true)]) ∧
      IsTransverseReidemeisterMove (closed 3 [(0, false), (1, true), (0, true)])
        (closed 3 [(1, true), (0, true), (1, false)]) ∧
      IsTransverseReidemeisterMove (closed 3 [(0, true), (1, false), (0, false)])
        (closed 3 [(1, false), (0, false), (1, true)]) ∧
      IsTransverseReidemeisterMove (closed 3 [(0, false), (1, false), (0, true)])
        (closed 3 [(1, true), (0, false), (1, false)]) := by
  decide +kernel

/-- Non-example. The triangle of the trefoil diagram with one crossing changed runs around in one
sense, so moving a strand across it is a third move but no transverse move. -/
theorem cyclic_triangle :
    ¬ IsTransverseReidemeisterMove Example.trefoilChangedOriented Example.threeCurlsOriented ∧
      IsOrientedReidemeisterMove (.inr (.inr (false, true, false)))
        Example.trefoilChangedOriented Example.threeCurlsOriented := by
  decide +kernel

/-- Value. Ten of the sixteen oriented forms are transverse: two of the first move, two of the
second and six of the third. -/
theorem card_transverseForms :
    (Finset.univ.filter fun τ : Bool × Bool => IsTransverseForm (.inl τ)).card = 2 ∧
      (Finset.univ.filter fun τ : Bool × Bool => IsTransverseForm (.inr (.inl τ))).card = 2 ∧
      (Finset.univ.filter fun τ : Bool × Bool × Bool =>
        IsTransverseForm (.inr (.inr τ))).card = 6 := by
  decide

/-- Property. Moves and their inverses count alike. -/
theorem symm {X Y : Σ D : PD, D.Orientation} (h : IsTransverseReidemeisterMove X Y) :
    IsTransverseReidemeisterMove Y X := by
  obtain ⟨τ, hτ, h⟩ := h
  exact ⟨τ, hτ, h.symm⟩

/-- Non-example. Every move changes the diagram: no crossingless circle is one move from
itself. -/
theorem not_refl_unknot :
    ¬ IsTransverseReidemeisterMove (Example.unknotOriented true) (Example.unknotOriented true) := by
  decide +kernel

end Diagram.TransverseMoveSanity
