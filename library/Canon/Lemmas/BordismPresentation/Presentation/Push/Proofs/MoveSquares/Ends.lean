/-
The equations of squares between given pairs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares

/-!
# Squares between given pairs

The equations between the pushes and pulls of a square of moves hold between any pairs equal to
those of its moves.

## Main results

* `Push.MoveSquare.IsPull.pullAt_eq`, `Push.MoveSquare.IsMate.pullAt_pushAt_eq`,
  `Push.MoveSquare.IsPush.pushAt_eq`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r p k : ℕ}
  {T : TailMove D q r} {U : TailMove D q p} {V : TailMove D r k} {W : TailMove D p k}
  {S : MoveSquare T U V W} {a : List (Fin q × Fin q)} {b : List (Fin r × Fin r)}
  {c : List (Fin p × Fin p)} {d : List (Fin k × Fin k)}

/-- The pushes of a square agree between given pairs. -/
theorem MoveSquare.IsPush.pushAt_eq (h : S.IsPush) (hT : T.source = a) (hT' : T.target = b)
    (hU : U.source = a) (hU' : U.target = c) (hV : V.source = b) (hV' : V.target = d)
    (hW : W.source = c) (hW' : W.target = d) :
    T.pushAt.{w, v, u₁, u} hT hT' ≫ V.pushAt hV hV' = U.pushAt hU hU' ≫ W.pushAt hW hW' := by
  subst hT hT' hU' hV'
  exact h.push_eq

/-- The pulls of a square agree between given pairs. -/
theorem MoveSquare.IsPull.pullAt_eq (h : S.IsPull) (hT : T.source = a) (hT' : T.target = b)
    (hU : U.source = a) (hU' : U.target = c) (hV : V.source = b) (hV' : V.target = d)
    (hW : W.source = c) (hW' : W.target = d) :
    V.pullAt.{w, v, u₁, u} hV hV' ≫ T.pullAt hT hT' = W.pullAt hW hW' ≫ U.pullAt hU hU' := by
  subst hT hT' hU' hV'
  exact h.pull_eq

/-- A pull and a push of a square agree with the push and the pull between given pairs. -/
theorem MoveSquare.IsMate.pullAt_pushAt_eq (h : S.IsMate) (hT : T.source = a) (hT' : T.target = b)
    (hU : U.source = a) (hU' : U.target = c) (hV : V.source = b) (hV' : V.target = d)
    (hW : W.source = c) (hW' : W.target = d) :
    T.pullAt.{w, v, u₁, u} hT hT' ≫ U.pushAt hU hU' = V.pushAt hV hV' ≫ W.pullAt hW hW' := by
  subst hT hT' hU' hV'
  exact h.pull_push_eq

end BordismPresentation.Push
