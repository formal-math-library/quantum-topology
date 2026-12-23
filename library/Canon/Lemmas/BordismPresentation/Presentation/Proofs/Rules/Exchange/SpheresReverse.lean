/-
Exchange when one of the pieces has index zero or three.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Spheres
import Canon.Lemmas.BordismPresentation.Presentation.Rules.Opposite

/-!
# Exchange with births and deaths

Exchange with a birth in the other position is the same equation read the other way, and exchange
with a death is exchange with a birth for the standard pieces read backwards.

## Main results

* `Surgery.StandardPieces.exchange_of_index_zero_or_three`: exchange when one of the two pieces is
  a birth or a death.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB Opposite

noncomputable section

namespace BordismPresentation.Surgery.StandardPieces

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {S : StandardPieces D Z}

/-- Exchange when either piece is a birth. -/
theorem exchange_of_either_index_zero (hsq : S.HasBirthSquares) (hcan : CancelsBirths)
    {L M M' N : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ N} {x' : L ⟶ M'} {y' : M' ⟶ N}
    (p : Piece x) (q : Piece y) (q' : Piece x') (p' : Piece y') (heq : x ≫ y = x' ≫ y')
    (hi : p.index = p'.index) (hj : q.index = q'.index)
    (c₁ : Carried y p.outCircle p'.outCircle) (c₂ : Carried y' q'.outCircle q.outCircle)
    (c₃ : Carried x q'.inCircle q.inCircle) (c₄ : Carried x' p.inCircle p'.inCircle)
    (h0 : p.index = 0 ∨ q.index = 0) : S.el p ≫ S.el q = S.el q' ≫ S.el p' := by
  rcases h0 with h0 | h0
  · exact exchange_of_index_zero hsq hcan p q q' p' heq hi hj c₂ c₃ h0
  · exact (exchange_of_index_zero hsq hcan q' p' p q heq.symm hj.symm hi.symm c₁ c₄
      (hj ▸ h0)).symm

/-- **Exchange when one of the pieces is a birth or a death.** -/
theorem exchange_of_index_zero_or_three (hsq : S.HasBirthSquares) (hsq' : S.op.HasBirthSquares)
    (hcan : CancelsBirths)
    {L M M' N : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ N} {x' : L ⟶ M'} {y' : M' ⟶ N}
    (p : Piece x) (q : Piece y) (q' : Piece x') (p' : Piece y') (heq : x ≫ y = x' ≫ y')
    (hi : p.index = p'.index) (hj : q.index = q'.index)
    (c₁ : Carried y p.outCircle p'.outCircle) (c₂ : Carried y' q'.outCircle q.outCircle)
    (c₃ : Carried x q'.inCircle q.inCircle) (c₄ : Carried x' p.inCircle p'.inCircle)
    (h : p.index = 0 ∨ p.index = 3 ∨ q.index = 0 ∨ q.index = 3) :
    S.el p ≫ S.el q = S.el q' ≫ S.el p' := by
  have hp := p.index_le_three
  have hq := q.index_le_three
  by_cases h0 : p.index = 0 ∨ q.index = 0
  · exact exchange_of_either_index_zero hsq hcan p q q' p' heq hi hj c₁ c₂ c₃ c₄ h0
  have e := exchange_of_either_index_zero hsq' hcan q.reverse p.reverse p'.reverse q'.reverse
    (by rw [← Hom.reverse_comp_eq, heq, Hom.reverse_comp_eq])
    (by rw [Piece.index_reverse, Piece.index_reverse, hj])
    (by rw [Piece.index_reverse, Piece.index_reverse, hi])
    (by rw [Piece.outCircle_reverse, Piece.outCircle_reverse]; exact c₃.reverse)
    (by rw [Piece.outCircle_reverse, Piece.outCircle_reverse]; exact c₄.reverse)
    (by rw [Piece.inCircle_reverse, Piece.inCircle_reverse]; exact c₁.reverse)
    (by rw [Piece.inCircle_reverse, Piece.inCircle_reverse]; exact c₂.reverse)
    (by rw [Piece.index_reverse, Piece.index_reverse]; omega)
  simp only [el_op_reverse] at e
  exact congrArg Quiver.Hom.unop e

end BordismPresentation.Surgery.StandardPieces
