import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ModuleColimitCones
import Canon.Lemmas.InfinityCat.LeftModuleColimit

/-!
# Small colimits of left modules

The left modules over an algebra in a presentably left-tensored infinity-category have all small
colimits, and forgetting the action preserves them (Lurie, *Higher algebra*, Corollary 4.2.3.5).

## Main results

* `InfinityCat.IsPresentablyLeftTensored.hasColimitsOfShape_leftModulesOver`
* `InfinityCat.IsPresentablyLeftTensored.preservesColimitsOfShape_leftModulesForget`
-/

universe w u

open CategoryTheory Simplicial

namespace InfinityCat

variable {A M L : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
  (hM : IsPresentablyLeftTensored.{w} p r) (hKs : ∀ n, Small.{w} (L.obj n))
  (a : (algebraObjects p) _⦋0⦌)

include hM hKs

/-- Small colimits of left modules over an algebra exist. -/
theorem IsPresentablyLeftTensored.hasColimitsOfShape_leftModulesOver :
    HasColimitsOfShape L (leftModulesOver p r a) :=
  (hM.1.leftModulesOver_colimits (hM.isUnderlyingColimit_of_isTransportEdge hKs)
    (hM.exists_isUnderlyingColimit hKs) a).1

/-- Forgetting the action preserves small colimits. -/
theorem IsPresentablyLeftTensored.preservesColimitsOfShape_leftModulesForget :
    PreservesColimitsOfShape L (leftModulesForget p r a) :=
  (hM.1.leftModulesOver_colimits (hM.isUnderlyingColimit_of_isTransportEdge hKs)
    (hM.exists_isUnderlyingColimit hKs) a).2

end InfinityCat
