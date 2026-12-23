import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.HomSpace
import Canon.CobordismLurie.Completion
import Canon.CobordismLurie.FibrewiseBounded

/-!
# The framed cobordism hypothesis: evaluation on a completed bordism category

A field theory on the framed bordism category `B`, given by a completion `k` of the fibrewise
bounded framed bordisms, is evaluated at the framed point through `k`.

## Main definitions

* `CobordismLurie.evalFramedPointAlong k hk C hC`: evaluation at the image of the framed point.
-/

open CategoryTheory Opposite

namespace CobordismLurie

open HigherCat HigherCat.NUpleSimplicialSpace

/-- The map `φ` of Remark 2.4.7: evaluation `Z ↦ Z(∗)` of the theories on the framed bordism
category `B`, as a map into the underlying `∞`-groupoid of the target `C`. Here `k` exhibits `B` as
a completion of the fibrewise bounded framed bordisms or, before completion, as these bordisms up
to levelwise weak equivalence, and `∗` is the point with its standard framing, carried into `B` by
`k`. The map is a construction and exists for every such `C`; that the functors form an
`∞`-groupoid and that the map is an equivalence when `C` has duals are clauses of
`framed_cobordism_hypothesis`, not of this definition.

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: ayala-francis-cobordism-hypothesis p.28
Convention: only φ = ev_∗ of Remark 2.4.7 on level-(0,…,0) spaces, no equivalence asserted; C∼ is that space, C being complete; Bord^fr_n is any completion B of fibrewise bounded framed bordisms or these uncompleted, up to levelwise weak equivalence; C is small and needs no duals here. -/
noncomputable def evalFramedPointAlong {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (k : PBordFrFibGamma n n ⟶ B)
    (_hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (_hC : IsSymmetricMonoidalComplete C) :
    (symmMonoidalFun B C).core ⟶ (C.obj (1 : ℕ)).core :=
  symmMonoidalFun.evalObj C
    (objMap ((PBordFrGamma.toFib n n ≫ k).app (1 : ℕ)) (HigherBord.PBordFrGamma.point n))

end CobordismLurie
