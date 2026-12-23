import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PairModel

/-!
# Maps out of the constant space on a point

A map out of the constant bisimplicial space on a point is determined by the image of the point.

## Main results

* `HigherCat.Bridge.terminalRows_hom_ext`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- Maps from the constant space on a point agree when they agree at the point. -/
theorem terminalRows_hom_ext {W : SimplicialObject (SimplicialObject SSet.{u})}
    {α β : terminalRows ⟶ W} (h : mapPoint α terminalPoint = mapPoint β terminalPoint) :
    α = β := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
  have h₀ : (α.app (op ⦋0⦌)).app (op ⦋0⦌) = (β.app (op ⦋0⦌)).app (op ⦋0⦌) :=
    SSet.yonedaEquiv.injective h
  have hb : (α.app (op ⦋0⦌)).app b = (β.app (op ⦋0⦌)).app b := by
    have e := fun γ : terminalRows ⟶ W => (Category.id_comp _).symm.trans
      ((γ.app (op ⦋0⦌)).naturality (SimplexCategory.const b.unop ⦋0⦌ 0).op)
    exact (e α).trans ((congrArg (· ≫ _) h₀).trans (e β).symm)
  have e := fun γ : terminalRows ⟶ W => (Category.id_comp _).symm.trans
    (congrArg (fun t => NatTrans.app t b)
      (γ.naturality (SimplexCategory.const a.unop ⦋0⦌ 0).op))
  exact (e α).trans ((congrArg (· ≫ _) hb).trans (e β).symm)

end HigherCat.Bridge
