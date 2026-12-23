/-
The values of the identity field theory of the framed bordisms.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.HigherCat.MonoidalFunAction

/-!
# A lemma on the identity field theory of the framed bordisms

The identity field theory of the framed bordisms takes at an object the value that object.
-/

open CategoryTheory Simplicial Opposite

namespace HigherBord

open HigherCat

/-- The identity field theory of the framed bordisms evaluates at an object to that object. -/
theorem PBordFrGamma.evalObj_ofNatTrans_id (n : ℕ)
    (p : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ))) :
    (symmMonoidalFun.evalObj (PBordFrGamma n n) p).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n))) = p := by
  rw [symmMonoidalFun.evalObj_eq]
  exact coherentNat.evalAt_ofNatTrans _ _ _

end HigherBord
