/-
The invariance theorem for the Khovanov bracket of a tangle diagram, proved.
-/
import Canon.BarNatan.Bracket.Statements
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.ReidemeisterThree
import Canon.Lemmas.BarNatan.ReidemeisterTwo

/-!
# Invariance of the Khovanov bracket: proof

The proof of Bar-Natan's invariance theorem for the formal Khovanov bracket of an oriented tangle
diagram in a disk: independence of the auxiliary orders, invariance under the Reidemeister
moves, and hence invariance of the bracket, up to isomorphism modulo homotopy, of the oriented
tangle.
-/

open CategoryTheory

namespace BarNatan

/-- **The invariance theorem for the Khovanov bracket**, proved.

Route: the proof of Bar-Natan's Section 4.3.  The bracket of a diagram in the disk, regarded within
`Kob`, is the formal complex of the cube of the classes of its edge cobordisms modulo the local
relations (`BarNatan.toKob_obj_khovanovBracket`), the complex `BarNatan.bracket` of which the lemmas
speak.  The independence of the order of the layers and of the order of the crossings (left as
exercises there) is `BarNatan.nonempty_cubeComplex_iso`, in the form
`BarNatan.nonempty_bracket_iso_of_orders`.  Invariance under the local Reidemeister moves:
`BarNatan.nonempty_homotopyEquiv_bracket_kink` for R1 (Figure 5, relations T and 4Tu),
`BarNatan.nonempty_homotopyEquiv_bracket_bigon` for R2 (Figure 6, relations S and 4Tu), and
`BarNatan.nonempty_homotopyEquiv_bracket_triangle` for R3, which rests on Lemma 4.4 (the bracket as
a cone, `BarNatan.cubeComplexConeIso`), on Lemma 4.5 (cones and strong deformation retracts,
`CochainComplex.mappingCone.nonempty_homotopyEquiv_of_zigzag`, for cubes
`BarNatan.nonempty_homotopyEquiv_cubeComplex_of_retractTwo` and its primed variant) and on the
retraction of R2 (Remark 4.2).  Departures in R3: Lemma 4.5 is not proved with the morphisms and the
homotopy of Figure 8, but for arbitrary homotopy equivalences, from the mapping cones
(`CochainComplex.mappingCone.homotopyEquivalences_mapOfHomotopy`, with its two halves
`CochainComplex.mappingCone.homotopyEquivalences_map_comp_left` and
`CochainComplex.mappingCone.homotopyEquivalences_map_comp_right`); the source treats one variant of
the third move, and here the cubes of the two triangles, for all six orders of the heights of the
three strands, are obtained from the cube of one model triangle by reversing coordinates
(`BarNatan.IsTriModel.exists_iso_cubeComplex`), both halves of Lemma 4.5 being used.  The passage to
moves inside larger tangles, for which the source refers to Theorem 2, the planar algebra structure
of its Section 5: a result of placing diagrams into the holes of an oriented planar arc diagram has
the crossings, the arcs, the over strands and the directions of the composite formed from the wiring
diagrams alone (`BarNatan.OrientedPlanarArcCode.IsActOriented.codeIso`), the bracket depends on
nothing else (`BarNatan.nonempty_bracket_iso_of_codeIso`), and for that composite the step is
`BarNatan.ArcDiagram.nonempty_bracket_iso_wireActOriented`: the bracket of a composite diagram is
the operation of the arc diagram on the brackets of the pieces
(`BarNatan.ArcDiagram.nonempty_bracket_wireActOriented_iso`), and that operation preserves homotopy
equivalences (`BarNatan.nonempty_homotopyEquiv_complexOperation`); the induction over the moves is
`BarNatan.OrientedTangleDiagram.RMove.nonempty_bracket_iso`, and the last clause is
`BarNatan.nonempty_bracket_iso_of_eqvGen`. Departures: diagrams are given by records, so the bracket
is also shown not to depend on the record (`BarNatan.nonempty_bracket_iso_of_iso`, a renumbering of
the crossings, of the closed curves and of the regions and rotations of the darts of the crossings);
the cobordisms along the edges of the cubes of the local pictures are saddles, which a labelling of
their ends describes (`BarNatan.Cobordism.eq_ofLabel_of_degree`,
`BarNatan.Cobordism.eq_ofLabel_of_rel`), and the identities between them are evaluated by the kernel
instead of being read off pictures; the homotopy equivalences of R1 and R2 are given on cubes by
`BarNatan.CubeRetractBot`, `BarNatan.CubeRetractTop` and `BarNatan.CubeRetractTwo`. -/
theorem nonempty_bracket_iso_of_rMove_proved {s : List Bool} (T : OrientedTangleDiagram s) :
    (∀ (lo : LinearOrder (Fin T.numCrossings)) (so so' : LinearOrder (Fin T.numCrossings → Bool)),
      Nonempty (Iso (C := KomH (Mat_ (Cob3l s.length)))
        ⟨(toKob s.length).obj (khovanovBracket T lo so)⟩
        ⟨(toKob s.length).obj (khovanovBracket T lo so')⟩)) ∧
    (∀ (lo lo' : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool)),
      Nonempty (Iso (C := KomH (Mat_ (Cob3l s.length)))
        ⟨(toKob s.length).obj (khovanovBracket T lo so)⟩
        ⟨(toKob s.length).obj (khovanovBracket T lo' so)⟩)) ∧
    (∀ T' : OrientedTangleDiagram s, T.RMove T' →
      ∀ (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
        (lo' : LinearOrder (Fin T'.numCrossings))
        (so' : LinearOrder (Fin T'.numCrossings → Bool)),
        Nonempty (Iso (C := KomH (Mat_ (Cob3l s.length)))
          ⟨(toKob s.length).obj (khovanovBracket T lo so)⟩
          ⟨(toKob s.length).obj (khovanovBracket T' lo' so')⟩)) ∧
    ∀ (T' : OrientedTangleDiagram s) (x : OrientedTangle s),
      Quot.mk _ T = x → Quot.mk _ T' = x →
      ∀ (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
        (lo' : LinearOrder (Fin T'.numCrossings))
        (so' : LinearOrder (Fin T'.numCrossings → Bool)),
        Nonempty (Iso (C := KomH (Mat_ (Cob3l s.length)))
          ⟨(toKob s.length).obj (khovanovBracket T lo so)⟩
          ⟨(toKob s.length).obj (khovanovBracket T' lo' so')⟩) := by
  have key : ∀ {k : ℕ} {A B : TangleDiagram k}, TangleDiagram.ModelMove A B →
      ∀ (s : List Bool) (_ : s.length = k) (L L' : OrientedTangleDiagram s),
        HEq L.toTangleDiagram A → HEq L'.toTangleDiagram B →
        ∀ (lo : LinearOrder L.Crossing) (so : LinearOrder L.State)
          (lo' : LinearOrder L'.Crossing) (so' : LinearOrder L'.State),
          Nonempty (HomotopyEquiv (bracket L lo so).obj (bracket L' lo' so').obj) := by
    intro k A B hAB
    cases hAB with
    | r1 b =>
      intro s hk L L' hL hL' lo so lo' so'
      obtain ⟨a, c, rfl⟩ : ∃ a c, s = [a, c] := by
        rcases s with _ | ⟨a, _ | ⟨c, _ | ⟨x, s⟩⟩⟩ <;> simp at hk
        exact ⟨a, c, rfl⟩
      exact (nonempty_homotopyEquiv_bracket_kink b L L' (eq_of_heq hL) (eq_of_heq hL') lo so lo'
        so').map HomotopyEquiv.symm
    | r2 =>
      intro s hk L L' hL hL' lo so lo' so'
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, s = [a, b, c, d] := by
        rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨x, s⟩⟩⟩⟩⟩ <;> simp at hk
        exact ⟨a, b, c, d, rfl⟩
      exact (nonempty_homotopyEquiv_bracket_bigon L L' (eq_of_heq hL) (eq_of_heq hL') lo so lo'
        so').map HomotopyEquiv.symm
    | r3 h =>
      intro s hk L L' hL hL' lo so lo' so'
      obtain ⟨a, b, c, d, e, f, rfl⟩ : ∃ a b c d e f, s = [a, b, c, d, e, f] := by
        rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨x, s⟩⟩⟩⟩⟩⟩⟩ <;>
          simp at hk
        exact ⟨a, b, c, d, e, f, rfl⟩
      exact nonempty_homotopyEquiv_bracket_triangle h L L' (eq_of_heq hL) (eq_of_heq hL') lo so
        lo' so'
  have hloc : ∀ {s : List Bool} (L L' : OrientedTangleDiagram s),
      TangleDiagram.ModelMove L.toTangleDiagram L'.toTangleDiagram →
      ∀ (lo : LinearOrder L.Crossing) (so : LinearOrder L.State) (lo' : LinearOrder L'.Crossing)
        (so' : LinearOrder L'.State),
        Nonempty (HomotopyEquiv (bracket L lo so).obj (bracket L' lo' so').obj) :=
    fun {s} L L' h => key h s rfl L L' HEq.rfl HEq.rfl
  refine ⟨fun lo so so' => ?_, fun lo lo' so => ?_, fun T' h lo so lo' so' => ?_,
    fun T' x hx hx' lo so lo' so' => ?_⟩
  · rw [toKob_obj_khovanovBracket T, toKob_obj_khovanovBracket T]
    exact nonempty_bracket_iso_of_orders T lo lo so so'
  · rw [toKob_obj_khovanovBracket T, toKob_obj_khovanovBracket T]
    exact nonempty_bracket_iso_of_orders T lo lo' so so
  · rw [toKob_obj_khovanovBracket T, toKob_obj_khovanovBracket T']
    exact h.nonempty_bracket_iso hloc lo so lo' so'
  · rw [toKob_obj_khovanovBracket T, toKob_obj_khovanovBracket T']
    exact nonempty_bracket_iso_of_eqvGen hloc (A := T) (B := T')
      (Quot.eqvGen_exact (hx.trans hx'.symm)) lo so lo' so'

end BarNatan
