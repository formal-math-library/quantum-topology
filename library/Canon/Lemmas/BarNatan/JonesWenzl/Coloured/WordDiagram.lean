/-
The complex of a braid word is the Khovanov complex of its diagram.
-/
import Canon.Lemmas.BarNatan.DottedInvariance
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CrossingCube
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.WordArcs

/-!
# The diagram of a braid word and its Khovanov complex

The letters of a braid word, stacked with the first on top, make up a tangle diagram. The normalised
complex of the word is the formal complex of the cube of smoothings of this diagram, with both
degrees of a smoothing lowered by the number of crossings, so the smoothing of all crossings into
vertical strands has the bidegree `(0, 0)`.

## Main definitions

* `BarNatan.wordDiagram w`: the diagram of the word `w`.

## Main results

* `BarNatan.nonempty_braidWordComplex_iso_cubeComplex`: the complex of a word from the cube of its
  diagram.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

variable {N : ℕ}

/-- The **diagram of a braid word**: its letters stacked, the first on top, the strand from the
lower right to the upper left passing over in each of them. Its regions are chosen among the
possible ones. -/
def wordDiagram (w : List (Fin (N - 1))) : TangleDiagram (N + N) where
  numCrossings := w.length
  arcs := wordArcs w
  oddOver _ := true
  regions := (isDrawable_wordArcs w).exists_isRegions.choose
  region := (isDrawable_wordArcs w).exists_isRegions.choose_spec.choose
  base := (isDrawable_wordArcs w).exists_isRegions.choose_spec.choose_spec.choose
  sides := (isDrawable_wordArcs w).exists_isRegions.choose_spec.choose_spec.choose_spec.choose
  isRegions :=
    (isDrawable_wordArcs w).exists_isRegions.choose_spec.choose_spec.choose_spec.choose_spec

variable (R : Type) [CommRing R] (w : List (Fin (N - 1)))

/-- The complex of a word is composed from the complexes of its crossings, with both degrees
lowered by their number. -/
theorem nonempty_braidWordComplex_iso_crossingsComplex :
    Nonempty (braidWordComplex R w ≅
      shiftedComplex (ShiftedDotted.shiftBy R (N + N) (-w.length)) (-w.length) (Or.inl rfl)
        ((wordDiagram w).crossingsComplex R)) := by
  obtain ⟨e⟩ := nonempty_braidWordComplex_wordArcs R w
  obtain ⟨e'⟩ := nonempty_boundedAboveOperation_shift
    (fun _ : Fin w.length => ShiftedDotted.shiftBy R 4 (-1))
    (ShiftedDotted.shiftBy R (N + N) (∑ _ : Fin w.length, -1))
    (ArcDiagram.shiftedDotOpShiftIso (wordArcs w) (isDrawable_wordArcs w) fun _ => -1)
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_wordArcs w))
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_wordArcs w)) (Or.inl rfl)
    (fun _ => -1) (fun _ => crossingBracket R true) fun _ => boundedAbove_crossingBracket R true
  have h : (∑ _ : Fin w.length, (-1 : ℤ)) = -w.length := by simp
  rw [h] at e'
  exact ⟨e ≪≫ e'⟩

variable [Nontrivial R]

/-- **The complex of a braid word is the formal complex of the cube of its diagram**, both degrees
lowered by the number of crossings. The Khovanov complex of the diagram, oriented in any way, is the
complex of the same cube, moved by the signs of the crossings (`dottedKhovanovComplexIso`). -/
theorem nonempty_braidWordComplex_iso_cubeComplex {T : TangleDiagram (N + N)}
    (hT : T.CodeIso (wordDiagram w)) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Nonempty (braidWordComplex R w ≅ cubeComplex (T.dottedEdge R (-w.length))
      (T.isCommCube_dottedEdge R _) lo so w.length) := by
  obtain ⟨e⟩ := nonempty_braidWordComplex_iso_crossingsComplex R w
  let so' : LinearOrder (wordDiagram w).State :=
    LinearOrder.lift' _ (Fintype.equivFin (wordDiagram w).State).injective
  obtain ⟨e₁⟩ := (wordDiagram w).nonempty_cubeComplex_iso_crossingsComplex R (-w.length) w.length
    Fin.instLinearOrder so'
  obtain ⟨e₂⟩ := hT.nonempty_dottedCubeComplex_iso (R := R) (c := -w.length) rfl
    (shift := w.length) rfl lo so Fin.instLinearOrder so'
  exact ⟨e ≪≫ e₁.symm ≪≫ ((ObjectProperty.ι _).mapIso e₂).symm⟩

end BarNatan

end
