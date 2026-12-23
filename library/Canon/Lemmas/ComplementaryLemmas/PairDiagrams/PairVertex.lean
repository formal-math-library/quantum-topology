import Canon.AlgebraicTopology.KTheory.Waldhausen.PairInfty
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness

/-!
# Constant diagrams of pairs

## Main definitions and results

* `ComplementaryLemmas.pairVertex`: a pair as an object of the infinity-category of pairs.
* `ComplementaryLemmas.functor_const_pairVertex`: the functors of a constant diagram are identities.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace ComplementaryLemmas

/-- A pair as an object of the infinity-category of pairs. -/
noncomputable def pairVertex (Q : Pair.{u}) : PairInfty.{u} _⦋0⦌ :=
  (CoherentNerve.ofNerve pairCategory.{u}.Obj).app (op ⦋0⦌)
    (nerveEquiv.symm (Q : pairCategory.{u}.Obj))

/-- The functors of a constant diagram of pairs are identities. -/
theorem functor_const_pairVertex (Q : Pair.{u}) {K : SSet.{u + 1}} {x y : K _⦋0⦌} (e : Edge x y) :
    (CatInfty.functor ((e.map (SSet.const (pairVertex Q) : K ⟶ PairInfty.{u})).map
      PairInfty.forget)).hom = 𝟙 Q.carrier := by
  refine Arrow.mk_injective (T := CatObj.{u}) _ _ ((CatTransfer.arrowOfEdge_edge _).symm.trans
    (Eq.trans (congrArg (Straightening.arrowOfEdge (C := CatObj.{u})) ?_)
      (Straightening.arrowOfEdge_σ (C := CatObj.{u}) (PairInfty.forget.app _ (pairVertex Q)))))
  change PairInfty.forget.app _ (PairInfty.map _ (pairVertex Q)) = _
  rw [NatTrans.naturality_apply]
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => CatInfty.map φ.op _) (Subsingleton.elim _ _)

end ComplementaryLemmas
