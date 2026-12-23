import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CableMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.WordArcs

/-!
# The diagram of a word in crossings of one kind

The complex of a word all of whose crossings have the kind `o` is the operation of the diagram of
the word on copies of the bracket of that crossing, moved so that its vertical smoothing is
unshifted in degree `0`.

## Main definitions

* `BarNatan.signedHole`: the moved bracket.

## Main results

* `BarNatan.nonempty_signedWord_wordArcs`: the complex of the word.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

variable (R : Type) [CommRing R]

/-- The complex in a hole of a word of crossings of the kind `o`. -/
def signedHole : Bool → CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ
  | true => holeComplex R
  | false => crossingBracket R false

/-- It is bounded above. -/
theorem boundedAbove_signedHole : ∀ o : Bool, boundedAbove (signedHole R o)
  | true => boundedAbove_holeComplex R
  | false => boundedAbove_crossingBracket R false

/-- A letter is its hole, placed into the crossing. -/
theorem nonempty_signedLetter_iso {N : ℕ} (i : Fin (N - 1)) (hi : (i : ℕ) + 1 < N) (o : Bool) :
    haveI := additive_mapMat (oneHoleOp (R := R) (crossingArcs (n := N) i hi)
      (isDrawable_crossingArcs i hi))
    Nonempty ((signedLetter R (i, o)).1 ≅
      ((oneHoleOp (crossingArcs (n := N) i hi)
        (isDrawable_crossingArcs i hi)).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (signedHole R o)) := by
  cases o
  · obtain ⟨e⟩ := nonempty_mapped_holeEdge_iso (R := R) (sh := ComplexShape.up ℤ) (Or.inl rfl)
      (i : ℕ) hi false 0 (show (ComplexShape.up ℤ).Rel 0 1 by simp)
    exact ⟨e.symm⟩
  · obtain ⟨e⟩ := nonempty_mapped_holeEdge_iso (R := R) (sh := ComplexShape.up ℤ) (Or.inl rfl)
      (i : ℕ) hi true (-1) (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
    obtain ⟨eH⟩ := nonempty_twoTerm_holeEdge_iso (R := R)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
    exact ⟨e.symm ≪≫ ((oneHoleOp (crossingArcs (n := N) i hi)
      (isDrawable_crossingArcs i hi)).mapMat_.mapHomologicalComplex _).mapIso eH⟩

/-- **The complex of a word in crossings of one kind** is the operation of its diagram on the
moved brackets. -/
theorem nonempty_signedWord_wordArcs {N : ℕ} (o : Bool) : ∀ w : List (Fin (N - 1)),
    Nonempty ((signedWord R (w.map fun i => (i, o))).1 ≅
      boundedAboveOperation ((wordArcs w).shiftedDotOp (isDrawable_wordArcs w))
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_wordArcs w)) (Or.inl rfl)
        (fun _ => signedHole R o) fun _ => boundedAbove_signedHole R o)
  | [] => by
    obtain ⟨e⟩ := nonempty_boundedAboveOperation_isEmpty (c := ComplexShape.up ℤ)
      (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_flatArcs _)) (Or.inl rfl)
      (fun _ : Fin 0 => signedHole R o) fun _ => boundedAbove_signedHole R o
    exact ⟨diagramIsoOneSummand _ ≪≫ oneSummandMapIso 0 (flatArcsObjIso _ _).symm ≪≫ e.symm⟩
  | i :: w => by
    obtain ⟨eW⟩ := nonempty_signedWord_wordArcs o w
    have hi : (i : ℕ) + 1 < N := by omega
    have := additive_mapMat (oneHoleOp (R := R) (crossingArcs (n := N) i hi)
      (isDrawable_crossingArcs i hi))
    obtain ⟨eC⟩ := nonempty_signedLetter_iso R i hi o
    have : (Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R 4)) ⋙
        (crossingArcs (n := N) i hi).shiftedDotOp (isDrawable_crossingArcs i hi)).Additive :=
      oneHoleOp_additive (R := R) _ (isDrawable_crossingArcs i hi)
    obtain ⟨eU⟩ := nonempty_boundedAboveOperation_unique
      (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_crossingArcs (n := N) i hi))
      (Or.inl rfl) (signedHole R o) (boundedAbove_signedHole R o)
    let ec := eC ≪≫ eU.symm
    obtain ⟨eT⟩ := ArcDiagram.nonempty_boundedAboveOperation_compose (R := R)
      (sh := ComplexShape.up ℤ) (stackArcs N N N) (isDrawable_stackArcs N N N)
      (letterParts i (wordArcs w)) (isDrawable_letterParts i (isDrawable_wordArcs w))
      (letterSlots w.length) (fun _ => rfl) (wordArcs (i :: w)) (isDrawable_wordArcs (i :: w))
      (fun x => wordArcs_cons_pair i w rfl) rfl (Or.inl rfl) (fun _ _ => signedHole R o)
      (fun _ _ => boundedAbove_signedHole R o) (fun _ => signedHole R o)
      (fun _ => boundedAbove_signedHole R o) fun _ => HEq.rfl
    refine ⟨boundedAboveMapIso (hF := isSlotAdditive_stackOp) (hc := Or.inl rfl) _ _ ?_ ≪≫
      eT.symm⟩
    intro ⟨s, hs⟩
    match s, hs with
    | 0, _ => exact ec
    | 1, _ => exact eW

end BarNatan

end
