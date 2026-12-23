/-
Proof: coloured complexes of tangle diagrams are invariants of framed tangles.
-/
import Canon.Lemmas.Khovanov.ColouredTangle.Proofs.FramedInvariance
import Canon.Lemmas.FurtherTheorems.FramedTangle.FramedMoves
import Canon.FurtherTheorems.FramedTangle.Statements
import Canon.Models.FurtherTheorems.FramedTangle.Slide

/-!
# Invariants of framed tangles from the projectors: proof

All Reidemeister moves that keep the writhe give equivalent complexes.  A projector slides through a
crossing because two projectors, on either side of the crossing, absorb each other.
-/

open BarNatan

namespace FurtherTheorems.FramedTangle

/-- With projectors on all arcs the complex is that of the cable with the projector in every box. -/
theorem ProjectorDiagram.complex_obj_univ {s : List Bool} (T : OrientedTangleDiagram s) (R : Type)
    [CommRing R] (m : ℕ) {c : ComplexShape ℤ} (hc : StepsByOne c) :
    (ProjectorDiagram.complex R m hc ⟨T, Set.univ⟩).obj =
      FurtherTheory.CobordismDual.projectorComplex R T m hc := by
  have h : ProjectorDiagram.holes R m hc ⟨T, Set.univ⟩ =
      T.colouredHoles R m (fun ov => readAlong hc (cabledCrossing R m ov))
        (categorifiedProjector R hc m) := by
    funext x
    rcases x with x | j
    · rfl
    · exact if_pos (Set.mem_univ j)
  unfold ProjectorDiagram.complex FurtherTheory.CobordismDual.projectorComplex
    OrientedTangleDiagram.boxedTangleComplexAlong OrientedTangleDiagram.boxedBracketAlong
  congr!

/-- Two diagrams of one framed tangle with projectors on all arcs have equivalent complexes. -/
theorem nonempty_homotopyEquiv_complex_univ {R : Type} [CommRing R] {c : ComplexShape ℤ}
    (hc : StepsByOne c) {m : ℕ} {s : List Bool} {T T' : OrientedTangleDiagram s}
    (h : FramedReidemeisterEquivalent T T') :
    Nonempty (HomotopyEquiv (ProjectorDiagram.complex R m hc ⟨T, Set.univ⟩).obj
      (ProjectorDiagram.complex R m hc ⟨T', Set.univ⟩).obj) := by
  rw [ProjectorDiagram.complex_obj_univ, ProjectorDiagram.complex_obj_univ]
  exact OrientedTangleDiagram.nonempty_homotopyEquiv_projectorComplex_of_eqvGen hc
    (Quot.eqvGen_exact h.mk_eq_and_writhe_eq.1) h.mk_eq_and_writhe_eq.2

/-- **The coloured complex is an invariant of framed tangles.**

Route: the lemma on projector isotopy is `nonempty_homotopyEquiv_boxesComplex_slide`.  As in the
source, each of the two complexes is equivalent to the one with projectors on both sides of the
crossing: expanding one of them gives the identity tangle and turnbacks, which slide through the
crossing (`FurtherTheory.ColouredLink.killedAt_cableUnit_mul`) and are killed by the other one
(`FurtherTheory.ColouredLink.absorbs_cabledCrossing`, `nonempty_attach_of_absorbs`).  The second
and the third move of cables with projectors,
`BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_bigon` and
`BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_triangle`, rest on Bar-Natan's moves of
single crossings (`BarNatan.letterMoves`); that two projectors on one strand can be replaced by one
is `BarNatan.ArcDiagram.IsBoxedForm.nonempty_homotopyEquiv_cutBands`.  Departures: the source stops
at these two moves; the framed first move is covered because a curl only moves the quantum degree
(`StatementNotions.ColouredTangle.mk_boxedBracket_kink`).  The moves are checked for rising
differentials, and those of the source are obtained from the dual complex of the mirror image
(`FurtherTheory.CobordismDual.nonempty_homotopyEquiv_dualComplex_mirror`). -/
theorem nonempty_homotopyEquiv_colouredTangleComplex_proved (R : Type) [CommRing R]
    {c : ComplexShape ℤ} (hc : c = ComplexShape.up ℤ ∨ c = ComplexShape.down ℤ) {m : ℕ}
    (_hm : 1 ≤ m) {s : List Bool} :
    (∃ F : OrientedTangleDiagram s → Kom R c (s.length * m),
      (∀ T, F T = ProjectorDiagram.complex R m hc ⟨T, Set.univ⟩) ∧
        ∀ T T', FramedReidemeisterEquivalent T T' →
          Nonempty (HomotopyEquiv (F T).obj (F T').obj)) ∧
    ∀ D D' : ProjectorDiagram s, D.Slide D' →
      Nonempty (HomotopyEquiv (D.complex R m hc).obj (D'.complex R m hc).obj) :=
  ⟨⟨_, fun _ => rfl, fun _ _ => nonempty_homotopyEquiv_complex_univ hc⟩,
    fun _ _ => nonempty_homotopyEquiv_of_slide hc⟩

end FurtherTheorems.FramedTangle
