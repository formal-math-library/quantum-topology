/-
Reidemeister moves and the complexes of drawn tangle diagrams.
-/
import Canon.Lemmas.BarNatan.DiskCob3.DrawingBracket
import Canon.Lemmas.BarNatan.TangleActUnoriented

/-!
# Reidemeister moves and the complexes of drawn tangle diagrams

## Main results

* `BarNatan.OrientedTangleDiagram.RMove.nonempty_complex_iso`: if the complexes of the two sides of
  the local Reidemeister moves are homotopy equivalent, then so are those of tangle diagrams that
  differ by a Reidemeister move.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

variable {s : List Bool}

/-- The complexes of two drawings of one oriented tangle diagram are isomorphic modulo homotopy. -/
theorem TangleDiagram.Drawing.nonempty_komH_iso {T T' : OrientedTangleDiagram s} (h : T.Iso T')
    (P : T.Drawing) (P' : T'.Drawing) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)
    (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State) :
    Nonempty ((⟨P.complex lo so T.numNegative⟩ : DiskKobH s.length) ≅
      ⟨P'.complex lo' so' T'.numNegative⟩) := by
  obtain ⟨α⟩ := P.nonempty_complex_iso h.toTangleDiagram P' lo so lo' so' T.numNegative
  rw [← h.codeIso.numNegative_eq]
  exact (KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso α)

/-- **From local moves to Reidemeister moves.**  If the complexes of the two sides of every local
Reidemeister move are homotopy equivalent, then the complexes of two tangle diagrams that differ by
a Reidemeister move are isomorphic modulo homotopy. -/
theorem OrientedTangleDiagram.RMove.nonempty_complex_iso
    (hloc : ∀ {s : List Bool} {L L' : OrientedTangleDiagram s},
      TangleDiagram.ModelMove L.toTangleDiagram L'.toTangleDiagram →
      ∀ (P : L.Drawing) (P' : L'.Drawing) (lo : LinearOrder L.Crossing) (so : LinearOrder L.State)
        (lo' : LinearOrder L'.Crossing) (so' : LinearOrder L'.State),
        Nonempty (HomotopyEquiv (P.complex lo so L.numNegative).obj
          (P'.complex lo' so' L'.numNegative).obj))
    {T T' : OrientedTangleDiagram s} (h : T.RMove T') :
    ∀ (P : T.Drawing) (P' : T'.Drawing) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)
      (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State),
      Nonempty ((⟨P.complex lo so T.numNegative⟩ : DiskKobH s.length) ≅
        ⟨P'.complex lo' so' T'.numNegative⟩) := by
  induction h with
  | r1 b a =>
    exact fun P P' lo so lo' so' => (KomH.nonempty_iso_iff _ _).2
      (hloc (TangleDiagram.ModelMove.r1 b) P P' lo so lo' so')
  | r2 a c =>
    exact fun P P' lo so lo' so' => (KomH.nonempty_iso_iff _ _).2
      (hloc TangleDiagram.ModelMove.r2 P P' lo so lo' so')
  | r3 h a b c =>
    exact fun P P' lo so lo' so' => (KomH.nonempty_iso_iff _ _).2
      (hloc (TangleDiagram.ModelMove.r3 h) P P' lo so lo' so')
  | symm _ ih => exact fun P P' lo so lo' so' => (ih P' P lo' so' lo so).map CategoryTheory.Iso.symm
  | @relabel s T T' T'' _ hiso ih =>
    intro P P'' lo so lo'' so''
    obtain ⟨P'⟩ : Nonempty T'.Drawing := PlanarArcDiagram.nonempty_drawing _
    obtain ⟨lo', so'⟩ := T'.nonempty_linearOrder
    obtain ⟨i1⟩ := ih P P' lo so lo' so'
    obtain ⟨i2⟩ := P'.nonempty_komH_iso hiso P'' lo' so' lo'' so''
    exact ⟨i1 ≪≫ i2⟩
  | @act d ss s D T T' i m m' J ν hJ J' ν' hJ' _ hj ih =>
    intro R R' lo so lo' so'
    obtain ⟨Q⟩ := PlanarArcDiagram.nonempty_drawing (.mk D.toPlanarArcCode)
    have P j : (T j).Drawing := (PlanarArcDiagram.nonempty_drawing _).some
    have P' j : (T' j).Drawing := (PlanarArcDiagram.nonempty_drawing _).some
    have lo₁ j := (T j).nonempty_linearOrder.some
    have lo₂ j := (T' j).nonempty_linearOrder.some
    obtain ⟨a⟩ := TangleDiagram.Drawing.nonempty_complex_iso_complexOp
      (OrientedPlanarArcCode.isActOriented_composite hJ ν).isPlacement Q P R lo so
      (fun j => (lo₁ j).1) (fun j => (lo₁ j).2) fun j => (T j).numNegative
    obtain ⟨a'⟩ := TangleDiagram.Drawing.nonempty_complex_iso_complexOp
      (OrientedPlanarArcCode.isActOriented_composite hJ' ν').isPlacement Q P' R' lo' so'
      (fun j => (lo₂ j).1) (fun j => (lo₂ j).2) fun j => (T' j).numNegative
    have h j : Nonempty (HomotopyEquiv ((P j).complex (lo₁ j).1 (lo₁ j).2 (T j).numNegative).obj
        ((P' j).complex (lo₂ j).1 (lo₂ j).2 (T' j).numNegative).obj) := by
      refine (KomH.nonempty_iso_iff _ _).1 ?_
      by_cases hji : j = i
      · subst hji
        exact ih _ _ _ _ _ _
      · exact (P j).nonempty_komH_iso (hj j hji ▸ .refl (T j)) (P' j) _ _ _ _
    obtain ⟨b⟩ := nonempty_homotopyEquiv_complexOperation Q.isSlotAdditive_coblOp
      fun j => (h j).some
    have hn : (D.composite T J ν hJ).numNegative = ∑ j, (T j).numNegative :=
      ArcDiagram.numNegative_wireActOriented _ D.toPlanarArcCode.isRegions.1 D.oriented T
    have hn' : (D.composite T' J' ν' hJ').numNegative = ∑ j, (T' j).numNegative :=
      ArcDiagram.numNegative_wireActOriented _ D.toPlanarArcCode.isRegions.1 D.oriented T'
    rw [hn, hn', Nat.cast_sum, Nat.cast_sum]
    exact (KomH.nonempty_iso_iff _ _).2 ⟨((Kom.nonempty_homotopyEquiv_of_iso a).some.trans b).trans
      (Kom.nonempty_homotopyEquiv_of_iso a').some.symm⟩

end BarNatan
