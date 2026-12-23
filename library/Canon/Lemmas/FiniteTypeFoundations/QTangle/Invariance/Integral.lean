import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Assembly

/-!
# The Kontsevich integral depends only on the framed tangle

For a group-like associator two diagrams of one framed tangle with the same words on the boundary
lines have the same Kontsevich integral.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.Presents.integral_eq`.
-/

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

open StrandChord

variable {X : Type} [Fintype X] [DecidableEq X] {R : Type*} [Field R] [Algebra ℚ R]
  {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The Kontsevich integral is an invariant of framed tangles with words on their boundary
lines**: two diagrams of one framed tangle with the same words have the same closed components
and, for a group-like associator, the same integral. -/
theorem Presents.integral_eq (hΦ : IsAssociator R Φ) (hG : IsGroupLike Φ) {a c : ℕ}
    {e : X ≃ Fin a ⊕ Fin c} {S : FramedTangleB a c} {D D' : QTangleDecomposition X}
    (hD : D.Presents e S) (hD' : D'.Presents e S) (ht : D.top = D'.top)
    (hb : D.bottom = D'.bottom) :
    ∃ h : D'.closed = D.closed, D.integral Φ = h ▸ D'.integral Φ := by
  have hcl : D'.closed = D.closed := by
    obtain ⟨T, T₁, -, hT, -⟩ := hD
    obtain ⟨T', T₁', -, hT', -⟩ := hD'
    exact funext fun x => (hT'.1 x).trans (hT.1 x).symm
  refine ⟨hcl, ?_⟩
  have key : D.integral Φ = completedChordsToJacobi R D.closed (D'.withNu Φ D'.numMinima) :=
    hD.completedChordsToJacobi_withNu_eq hΦ hG hD' ht hb fun _ => 0
  rw [key, integral]
  generalize D'.withNu Φ D'.numMinima = z
  clear key hD hD'
  generalize D.closed = k at hcl ⊢
  subst hcl
  rfl

end FiniteTypeFoundations.QTangleDecomposition

end
