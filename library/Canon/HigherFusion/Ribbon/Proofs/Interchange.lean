import Canon.HigherFusion.Ribbon.Proofs.ColumnInterchange
import Canon.HigherFusion.Ribbon.Proofs.StackCrossing

/-!
# The interchange of the two products of words

The slide from a frame to itself between the two straightenings of the four quarters is the middle
crossing of the four words, so the products of words at vertices satisfy the interchange.

## Main results

* `HigherFusion.Ribbon.columnInterchange_at`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

/-- A slide from a frame to itself waits there. -/
theorem frameSlide_self {k : Fin 3 → ℕ} {l : ℕ} {I : ∀ i, IntSimplex (k i) l} (F : BoxFrame I)
    (p : ExtSimplex l) (i : Fin (k 2 + 1)) : frameSlide F F p i = restFramed F p i := by
  simp only [frameSlide, framedSweep, sweep, restFramed]
  congr
  all_goals
    funext
    ring

/-- A morphism equal to the middle crossing, up to the words. -/
theorem comp_eqToHom_of_heq_tensorμ {X X' A B C D : TangleB.FT} {f : X ⟶ X'}
    (h : HEq f (tensorμ A B C D)) (e : X = (A ⊗ B) ⊗ (C ⊗ D))
    (e' : X' = (A ⊗ C) ⊗ (B ⊗ D)) : f ≫ eqToHom e' = eqToHom e ≫ tensorμ A B C D := by
  subst e e'
  obtain rfl := eq_of_heq h
  simp

/-- **The interchange at vertices.** -/
theorem columnInterchange_at (x : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋2⦌ ⦋0⦌) 0) :
    InterchangeAtVertex columnTensor columnStack x := by
  refine interchange_of_quadrants x fun {y} F {a b c d P₂₂ P₀₂ P₂₀ P₀₀} S₂₂ S₀₂ S₂₀ S₀₀ hA hB => ?_
  obtain ⟨δ, hδ⟩ := hA.exists_wordSlide hB
    (((S₂₂.juxtapose S₀₂).rescale (c := 1 / 2) one_half_pos).stack
      ((S₂₀.juxtapose S₀₀).rescale (c := 1 / 2) one_half_pos))
    (((S₂₂.stack S₂₀).juxtapose (S₀₂.stack S₀₀)).rescale (c := 1 / 2) one_half_pos)
  refine ⟨δ, hδ, ?_⟩
  have h := hδ.2
  rw [frameSlide_self] at h
  exact comp_eqToHom_of_heq_tensorμ
    (h.heq_tensorμ S₂₂ S₀₂ S₂₀ S₀₀ one_half_pos hA) _ _

end HigherFusion.Ribbon

end
