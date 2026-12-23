/-
Exchange of pieces of any indices, from the squares of the standard pieces.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.IndexOne
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Mixed
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SpheresReverse

/-!
# Exchange of pieces of any indices

The exchange of two pieces follows from squares over all pairs of pairs of points, from squares of
births in the standard pieces and their opposite, and from the cancellation of births.  The indices
one and two are four cases: two of index one, two of index two, and the mixed case in either order
of the pieces.

## Main results

* `BordismPresentation.Surgery.exchange_of_index_one_or_two`: exchange of two handles.
* `BordismPresentation.Surgery.StandardPieces.exchange_of_squares`: exchange of any two pieces.
-/

open scoped Manifold ContDiff
open Set CategoryTheory BordismB
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {S : StandardPieces D Z} {K L L' M : ClosedOrientedManifold 2}
  (hsq : ∀ (K : ClosedOrientedManifold 2) (p q : Bool → K.carrier), HasSquareOver S p q)
  {x : K ⟶ L} {y : L ⟶ M} {x' : K ⟶ L'} {y' : L' ⟶ M} (p : Piece x) (q : Piece y)
  (q' : Piece x') (p' : Piece y') (heq : x ≫ y = x' ≫ y') (hi : p.index = p'.index)
  (hj : q.index = q'.index) (c₁ : Carried y p.outCircle p'.outCircle)
  (c₂ : Carried y' q'.outCircle q.outCircle) (c₃ : Carried x q'.inCircle q.inCircle)
  (c₄ : Carried x' p.inCircle p'.inCircle) (a₁ : Apart p.outCircle q.inCircle)
  (a₂ : Apart q'.outCircle p'.inCircle) (a₃ : Apart p'.outCircle q.outCircle)
  (a₄ : Apart p.inCircle q'.inCircle)

include hsq heq hi hj c₁ c₂ c₃ c₄ a₁ a₂ a₃ a₄ in
/-- **Exchange of two handles.** -/
theorem exchange_of_index_one_or_two (hp : p.index = 1 ∨ p.index = 2)
    (hq : q.index = 1 ∨ q.index = 2) : S.el p ≫ S.el q = S.el q' ≫ S.el p' := by
  by_cases h22 : p.index = 2 ∧ q.index = 2
  · exact exchange_two_two hsq p q q' p' h22.1 h22.2 heq hi hj c₁ c₂ c₃ c₄ a₁ a₂ a₃ a₄
  cases p with
  | zero _ => simp [Piece.index] at hp
  | three _ => simp [Piece.index] at hp
  | one a hx =>
    cases p' <;> simp [Piece.index] at hi
    cases q with
    | zero _ => simp [Piece.index] at hq
    | three _ => simp [Piece.index] at hq
    | one b hy =>
      cases q' <;> simp [Piece.index] at hj
      exact exchange_one_one hsq _ _ _ _ heq c₁ c₂ a₃
    | two b hy =>
      cases q' <;> simp [Piece.index] at hj
      exact exchange_one_two S hsq _ _ _ _ heq c₃ c₁ a₁
  | two a hx =>
    cases p' <;> simp [Piece.index] at hi
    cases q with
    | zero _ => simp [Piece.index] at hq
    | three _ => simp [Piece.index] at hq
    | one b hy =>
      cases q' <;> simp [Piece.index] at hj
      exact (exchange_one_two S hsq _ _ _ _ heq.symm c₄ c₂ a₂).symm
    | two b hy => exact absurd ⟨rfl, rfl⟩ h22

include hsq heq hi hj c₁ c₂ c₃ c₄ a₁ a₂ a₃ a₄ in
/-- **Exchange of any two pieces.** -/
theorem StandardPieces.exchange_of_squares (hb : S.HasBirthSquares) (hb' : S.op.HasBirthSquares)
    (hcan : CancelsBirths) : S.el p ≫ S.el q = S.el q' ≫ S.el p' := by
  by_cases h : p.index = 0 ∨ p.index = 3 ∨ q.index = 0 ∨ q.index = 3
  · exact StandardPieces.exchange_of_index_zero_or_three hb hb' hcan p q q' p' heq hi hj c₁ c₂
      c₃ c₄ h
  have hp := p.index_le_three
  have hq := q.index_le_three
  exact exchange_of_index_one_or_two hsq p q q' p' heq hi hj c₁ c₂ c₃ c₄ a₁ a₂ a₃ a₄
    (by omega) (by omega)

end BordismPresentation.Surgery
