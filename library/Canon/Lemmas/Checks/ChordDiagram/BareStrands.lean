import Canon.Lemmas.ChordDiagram.HorizontalCombed

/-!
# Adding bare strands to horizontal chord diagrams

The diagrams on `j + 1` strands whose chords all end on the last strand form a free algebra.  The
map `strandFree` at the strand `j` of a larger number of strands is this algebra followed by the
map that adds strands without chords on the right.
-/

namespace Checks.BareStrands

open ChordDiagram ChordDiagram.HorizontalAlgebra

variable (k : Type*) [CommRing k]

/-- The algebra map `A_h(m) → A_h(m + d)` that adds `d` strands without chords on the right. -/
noncomputable def addStrands (m : ℕ) :
    (d : ℕ) → HorizontalAlgebra k m →ₐ[k] HorizontalAlgebra k (m + d)
  | 0 => AlgHom.id k _
  | d + 1 => (inclSucc k (m + d)).comp (addStrands m d)

/-- Adding bare strands on the right keeps the two strands that a chord joins. -/
theorem addStrands_chord (m d : ℕ) (i j : Fin m) (h : i ≠ j) :
    addStrands k m d (chord k i j h) =
      chord k (i.castAdd d) (j.castAdd d) fun e => h (Fin.castAdd_injective m d e) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [addStrands, AlgHom.comp_apply, ih, inclSucc_chord]
    rfl

/-- **The map of the free algebra, by adding strands.** A diagram on `j + 1` strands whose chords
all end on the last strand, with `d` bare strands added on the right, is the value of
`strandFree` at the strand `j` of `j + 1 + d` strands. -/
theorem strandFree_castAdd_last (j d : ℕ) (x : FreeAlgebra k (Fin j)) :
    strandFree k (Fin.castAdd d (Fin.last j)) x =
      addStrands k (j + 1) d (strandFree k (Fin.last j) x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [addStrands, AlgHom.comp_apply, ← ih]
    exact (inclSucc_strandFree (Fin.castAdd d (Fin.last j)) x).symm

end Checks.BareStrands
