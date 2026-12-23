import Canon.Bridge.Proofs.InfinityCat.PrLimits.LimitTransfer
import Canon.Bridge.Proofs.InfinityCat.PrLimits.Products
import Canon.Bridge.Proofs.InfinityCat.PrLimits.PullbackR

/-!
# Limits in `PrR`

`PrR` has all small limits and its inclusion in large infinity-categories preserves them: products
and pullbacks do (Lurie, *Higher topos theory*, Theorem 5.5.3.18).

## Main results

* `InfinityCat.nonempty_diagramLimit_prR`, `InfinityCat.preservesSmallLimits_prR_inclusion`.
-/

universe w

open CategoryTheory SSet Simplicial SimplicialCategory Opposite Limits

namespace InfinityCat

/-- **The inclusion of `PrR` in infinity-categories preserves pullbacks.** -/
theorem hasPreservedColimit_prR_inclusion_op_span
    (σ : pushout intervalZero.{w + 2} intervalZero.{w + 2} ⟶ PrR.{w, w + 1}.op) :
    HasPreservedColimit (opFunctor.map PrR.inclusion) σ :=
  hasPreservedColimit_op_mapOfEnriched PresentableObjR.forget.{w, w + 1}
    (PresentableObjR.hasPreservedColimit_span_op _)

/-- **`PrR` has all small limits.** -/
theorem nonempty_diagramLimit_prR (K : SSet.{w + 2}) (hK : ∀ n, Small.{w} (K.obj n))
    (p : K ⟶ PrR.{w, w + 1}) : Nonempty (DiagramLimit p) := by
  have : Quasicategory PrR.{w, w + 1} := quasicategory_prR
  exact nonempty_diagramLimit_of_hasPreservedColimit_op
    hasPreservedColimit_prR_inclusion_op_coproduct hasPreservedColimit_prR_inclusion_op_span K hK p

/-- **The inclusion of `PrR` in large infinity-categories preserves small limits.** -/
theorem preservesSmallLimits_prR_inclusion :
    InfinityCat.PreservesSmallLimits.{w} PrR.inclusion.{w, w + 1} := by
  have : Quasicategory PrR.{w, w + 1} := quasicategory_prR
  have : Quasicategory CatInfty.{w + 1} := quasicategory_catInfty
  exact preservesSmallLimits_of_hasPreservedColimit_op
    hasPreservedColimit_prR_inclusion_op_coproduct hasPreservedColimit_prR_inclusion_op_span

end InfinityCat
