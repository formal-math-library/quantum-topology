/-
The coloured complex of a tangle diagram as an invariant of framed tangles.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedEquiv
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TangleComposite

/-!
# Invariance of coloured complexes of tangle diagrams

The second and the third move in small disks are all that remains to be checked for the coloured
complex to be the same, up to homotopy equivalence, for diagrams that differ by a step that keeps
the writhe and for all choices of the projector.

## Main results

* `BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_boxedTangleComplex`: equivalent boxes.
* `BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_boxedTangleComplex_of_step`.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

namespace OrientedTangleDiagram

variable {R : Type} [CommRing R] {m : ℕ} {s : List Bool}

/-- Homotopy equivalent complexes in the boxes give homotopy equivalent complexes. -/
theorem nonempty_homotopyEquiv_boxedTangleComplex (T : OrientedTangleDiagram s)
    {C C' : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ} (hC : boundedAbove C)
    (hC' : boundedAbove C') (h : Nonempty (HomotopyEquiv C C')) :
    Nonempty (HomotopyEquiv (T.boxedTangleComplex R m C hC)
      (T.boxedTangleComplex R m C' hC')) :=
  nonempty_homotopyEquiv_shiftedComplex _ _ _
    (nonempty_homotopyEquiv_boundedAboveOperation _ _
      (isSlotAdditive_shiftedDotOp R _ (T.isDrawable_colouredArcs m)) (Or.inl rfl) fun
      | Sum.inl _ => ⟨HomotopyEquiv.refl _⟩
      | Sum.inr _ => h)

/-- **Invariance under a step that keeps the writhe**, given the second and the third move in
small disks. -/
theorem nonempty_homotopyEquiv_boxedTangleComplex_of_step
    {C C' : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ} (hC : boundedAbove C)
    (hC' : boundedAbove C')
    (hP : ∃ Q, IsCategorifiedProjector (Or.inl rfl) Q ∧ Nonempty (HomotopyEquiv C Q))
    (hP' : ∃ Q, IsCategorifiedProjector (Or.inl rfl) Q ∧ Nonempty (HomotopyEquiv C' Q))
    (h2 : ∀ a c, Nonempty (HomotopyEquiv ((bigon a c).boxedTangleComplex R m C hC)
      ((parallel a c).boxedTangleComplex R m C hC)))
    (h3 : ∀ h a b c, Nonempty (HomotopyEquiv ((triangle h a b c).boxedTangleComplex R m C hC)
      ((triangle' h a b c).boxedTangleComplex R m C hC)))
    {T T' : OrientedTangleDiagram s}
    (h : T.Iso T' ∨ RMove T T' ∧
      (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative) :
    Nonempty (HomotopyEquiv (T.boxedTangleComplex R m C hC)
      (T'.boxedTangleComplex R m C' hC')) := by
  obtain ⟨e⟩ : Nonempty (HomotopyEquiv (T.boxedTangleComplex R m C hC)
      (T'.boxedTangleComplex R m C hC)) :=
    h.elim (fun hi => hi.nonempty_homotopyEquiv_boxedTangleComplex R m C hC) fun hm =>
      nonempty_homotopyEquiv_of_rMove R m C hC (compositesCompose R m C hC hP) h2 h3 hm.1 hm.2
  obtain ⟨Q, hQ, ⟨i⟩⟩ := hP
  obtain ⟨Q', hQ', ⟨i'⟩⟩ := hP'
  obtain ⟨q⟩ := hQ.nonempty_homotopyEquiv hQ'
  obtain ⟨e'⟩ := T'.nonempty_homotopyEquiv_boxedTangleComplex hC hC'
    ⟨(i.trans q).trans i'.symm⟩
  exact ⟨e.trans e'⟩

end OrientedTangleDiagram

end BarNatan
