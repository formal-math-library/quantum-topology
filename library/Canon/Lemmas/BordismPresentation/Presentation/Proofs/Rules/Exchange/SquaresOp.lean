/-
Squares over pairs for standard pieces read backwards.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquaresOver

/-!
# Squares read backwards

The values of a handle of index one in the standard pieces read backwards are those of the handle
read backwards.  So squares over all pairs of components for standard pieces are squares for
them read backwards.

## Main results

* `BordismPresentation.Surgery.HasSquareOver.op`: squares read backwards.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB Opposite

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  (S : StandardPieces D Z) {K L M : ClosedOrientedManifold 2}

namespace StandardPieces

/-- Handles of equal classes with one belt have one value. -/
theorem el_one_congr {x x' : L ⟶ M} (e : x = x') {γ : C(Circle, M.carrier)} (h : IsBelt x γ)
    (h' : IsBelt x' γ) : S.el (.one γ h) = S.el (.one γ h') := by
  subst e
  rfl

/-- A handle of index one in the standard pieces read backwards. -/
theorem el_op_one {x : L ⟶ M} {γ : C(Circle, M.carrier)} (h : IsBelt x γ) :
    S.op.el (.one γ h) = (S.el (Piece.one γ h).reverse).op :=
  (S.op.el_one_congr (Hom.reverse_reverse x).symm h ((Hom.reverse_reverse x).symm ▸ h)).trans
    (S.el_op_reverse (Piece.one γ h).reverse)

/-- A handle of index one in the standard pieces read backwards twice. -/
theorem el_op_op_one {x : L ⟶ M} {γ : C(Circle, M.carrier)} (h : IsBelt x γ) :
    S.op.op.el (.one γ h) = (S.el (.one γ h)).op.op :=
  (S.op.el_op_one h).trans (congrArg Quiver.Hom.op (S.el_op_reverse (Piece.one γ h)))

end StandardPieces

variable {S} {X : K ⟶ M} {a b : C(Circle, M.carrier)}

/-- Passing read backwards. -/
theorem Side.IsMixed.op {A : Side X a b} {Y : K ⟶ M} {B : Side Y b a} (h : Side.IsMixed S B A) :
    Side.IsMixed S.op A B := by
  refine ⟨?_, ?_⟩
  · have e := congrArg (fun z : B.middle ⟶ A.middle => (Hom.reverse z : A.middle ⟶ B.middle)) h.1
    simp only [Hom.reverse_comp_eq, Hom.reverse_reverse] at e
    exact e
  · rw [S.el_op_one, S.el_op_reverse, S.el_op_reverse, S.el_op_one]
    exact congrArg Quiver.Hom.op h.2

/-- **Squares read backwards.** -/
theorem HasSquareOver.op {p q : Bool → K.carrier} (h : HasSquareOver S p q) :
    HasSquareOver S.op p q := by
  obtain ⟨M, X, a, b, A, B, hab, hV, hV', hm, hm', hp, hq⟩ := h
  refine ⟨M, X, a, b, A, B, hab, hV', ?_, hm'.op, hm.op, hp, hq⟩
  simp only [Side.value, StandardPieces.el_op_op_one] at hV ⊢
  exact congrArg (fun z => z.op.op) hV

end BordismPresentation.Surgery
