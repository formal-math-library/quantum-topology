/-
The smooth forms of log pairs are fine.
-/
import Canon.Lemmas.DeligneWeight.Comparison.FineAlong
import Canon.Lemmas.DeligneWeight.Forms.Fine
import Canon.Lemmas.DeligneWeight.Forms.Functor
import Canon.Lemmas.DeligneWeight.Total.OpenImage

/-!
# The smooth forms of log pairs are fine

The smooth forms off the divisor of a log pair are fine along the inclusion of the complement of the
divisor, so they compute the derived direct image of their restriction to it.

## Main results

* `FurtherNotions.DeligneWeight.isFineAlong_formsFunctor`
* `FurtherNotions.DeligneWeight.isLocalQuasiIso_toOpenImage_formsFunctor`
-/

open FurtherNotions.WeightFiltration

namespace FurtherNotions.DeligneWeight

attribute [local instance] Module.Grassmannian.classicalTopology

/-- **The smooth forms off the divisor of a log pair are fine** along the inclusion of the
complement of the divisor. -/
theorem isFineAlong_formsFunctor (P : LogPair) :
    ((formsFunctor.product.obj P).restrict P.divisorᶜ).IsFineAlong
      (Subtype.val : ↥P.divisorᶜ → P.variety.points) := by
  refine LocalComplex.isFineAlong_product (isOpenEmbedding_sigma_toPoint P.variety)
    (fun x => ⟨_, ⟨x, rfl⟩, rfl⟩) fun c => ?_
  have := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin (2 * componentDim P.variety c))) (Component P.variety c)
  exact openForms.isFineAlong_restrict

/-- The smooth forms off the divisor of a log pair **compute the derived direct image** of their
restriction to the complement of the divisor. -/
theorem isLocalQuasiIso_toOpenImage_formsFunctor (P : LogPair) (m : ℤ) :
    (formsFunctor.toOpenImage.app P).IsLocalQuasiIso m := by
  obtain ⟨k, hk⟩ := LocalComplex.isBoundedBelow_product (fun _ => Component.toPoint)
    (F := formsFunctor.obj P) (fun _ => openForms.isBoundedBelow_localComplex) 0
  refine ComponentPairFunctor.isLocalQuasiIso_toOpenImage (fun V hV n m a h c => ?_)
    (isFineAlong_formsFunctor P) hk m
  refine openForms.mem_localComplex.2 ⟨(openForms.mem_localComplex.1 (h c)).1, fun hm k x hx => ?_⟩
  filter_upwards [(hV.preimage Component.isOpenEmbedding_toPoint.continuous).mem_nhds hx] with y hy
  by_cases hyP : y.toPoint ∈ P.divisor
  · exact ((a c).2 k y).2 (not_not.2 hyP)
  · exact ((openForms.mem_localComplex.1 (h c)).2 hm k y ⟨hy, hyP⟩).self_of_nhds

end FurtherNotions.DeligneWeight
