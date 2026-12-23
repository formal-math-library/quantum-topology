import Canon.Lemmas.CircleCore.Geometry.SheetSpace
import Canon.Lemmas.CircleCore.States.HomotopyExtension

/-!
# Field theories that are constant on sheets

A map from the framed bordisms to an injectively fibrant target can be moved in its path component
so that it sends all plain sheets, whatever their cuts, to one object. So the identity of this
object, and the identity of that identity, are values of sheets on the nose.

## Main results

* `AdditionalLemmas.CircleCore.exists_constant_sheets`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat HigherFusion
open Published3 (IsInjectivelyFibrant)

namespace AdditionalLemmas.CircleCore

/-- **A field theory can be moved so that it is constant on sheets**: all of them go to the value of
the standard one. -/
theorem exists_constant_sheets {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (kR : ∀ m K, SSet.KanComplex ((R.obj m).obj K)) (f : PBordFrGamma 3 3 ⟶ R) :
    ∃ f' : PBordFrGamma 3 3 ⟶ R,
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans f) = SSet.π₀.mk (symmMonoidalFun.ofNatTrans f') ∧
        ∀ K, sheetsMap.app K ≫ (f'.app (1 : ℕ)).app K =
          SSet.const (((R.obj (1 : ℕ)).map (toZero K.unop).op).app _
            (((f.app (1 : ℕ)).app _).app (op ⦋0⦌) (Sheet.unit _ 0).toFamily.toTuple)) := by
  obtain ⟨f', hf, hf'⟩ := exists_moved_map hR kR f sheetsMap
    (sheetsContraction ≫ sheetsMap ≫ f.app (1 : ℕ))
    (fun K => congrArg (· ≫ sheetsMap.app K ≫ (f.app (1 : ℕ)).app K)
      (ι₀_sheetsContraction K)) fun {m} s s' {K} {L} T T' h t => by
    let c (j : Fin (L.unop.len + 1)) : ℝ := (((SSet.stdSimplex.objEquiv t).toOrderHom j : ℕ) : ℝ)
    refine (congrArg (fun g => (g.app K).app L (Sheet.contract T c).toFamily.toTuple)
      (f.naturality s)).symm.trans (Eq.trans ?_ (congrArg
        (fun g => (g.app K).app L (Sheet.contract T' c).toFamily.toTuple) (f.naturality s')))
    exact congrArg (((f.app m).app K).app L) (Sheet.gamma_contract h c)
  refine ⟨f', hf, fun K => (hf' K).trans ?_⟩
  refine (congrArg (· ≫ sheetsMap.app K ≫ (f.app (1 : ℕ)).app K)
    (ι₁_sheetsContraction K)).trans ?_
  refine (SSet.const_comp (X := sheets.obj K) _ _).trans (congrArg SSet.const ?_)
  exact congrArg (fun g => g.app (op ⦋0⦌) (Sheet.unit _ 0))
    ((sheetsMap ≫ f.app (1 : ℕ)).naturality (toZero K.unop).op)

end AdditionalLemmas.CircleCore
