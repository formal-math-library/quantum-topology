import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.LinearAdjoint.Underlying
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# The counit of an adjunction of linear functors at an object

An adjunction of linear functors is one over the monoidal infinity-category, so on the underlying
infinity-categories the component of its counit at an object is universal in homotopy categories
(Lurie, *Higher algebra*, Proposition 7.3.2.5).

## Main results

* `InfinityCat.IsLinearAdjunction.bijective_counit`: the universality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

/-- **The counit of an adjunction of linear functors is universal at every object.** -/
theorem IsLinearAdjunction.bijective_counit {A : SSet.{u}} {M N : SSet.QCat.{u}}
    {p : A ⟶ NDelta.{u} 1} {r : M.obj ⟶ A} {r' : N.obj ⟶ A} {F : M ⟶ N} {G : N ⟶ M}
    {adj : Adjunction F G} (h : IsLinearAdjunction p r r' adj)
    [hM : Quasicategory (tensoredUnderlying p r : SSet.{u})]
    [hN : Quasicategory (tensoredUnderlying p r' : SSet.{u})]
    {t : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌}
    (k : Edge (h.1.underlying.app _ (h.2.1.underlying.app _ t)) t)
    (hk : k.edge.1 = SSet.yonedaEquiv (lift (SSet.const t.1) (𝟙 Δ[1]) ≫ adj.counit))
    (V : ((truncation 2).obj (tensoredUnderlying p r : SSet.{u})).HomotopyCategory) :
    Function.Bijective fun z : V ⟶ HomotopyCategory.mk (h.2.1.underlying.app _ t) =>
      (mapHomotopyCategory ((truncation 2).map h.1.underlying)).map z ≫
        HomotopyCategory.homMk k.toTruncated := by
  obtain ⟨F', G', adj', -, hF, hG, hc⟩ := h.isOver.exists_of_isPullback
    (C' := ⟨tensoredUnderlying p r, hM⟩) (D' := ⟨tensoredUnderlying p r', hN⟩)
    (isPullback_fibreMap_ι r rfl (NDelta.pt fun _ => ⦋0⦌))
    (isPullback_fibreMap_ι r' rfl (NDelta.pt fun _ => ⦋0⦌))
  obtain rfl : F' = ObjectProperty.homMk h.1.underlying := ObjectProperty.hom_ext _ (by
    rw [← cancel_mono (tensoredUnderlying p r').ι, ObjectProperty.homMk_hom,
      IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
    exact hF)
  obtain rfl : G' = ObjectProperty.homMk h.2.1.underlying := ObjectProperty.hom_ext _ (by
    rw [← cancel_mono (tensoredUnderlying p r).ι, ObjectProperty.homMk_hom,
      IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
    exact hG)
  let a := adj'.homotopyCategoryAdjunction
  have hcomp : a.counit.app (HomotopyCategory.mk t) = HomotopyCategory.homMk k.toTruncated := by
    refine congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext (Subtype.ext ?_))
    change (tensoredUnderlying p r').ι.app _
      (SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ adj'.counit)) = k.edge.1
    rw [← SSet.yonedaEquiv_comp, hk, Category.assoc, hc, lift_whiskerRight_assoc, const_comp]
    rfl
  exact (congrArg Function.Bijective (funext fun z =>
    (a.homEquiv_counit V (HomotopyCategory.mk t) z).trans (congrArg (_ ≫ ·) hcomp))).mp
      (a.homEquiv V (HomotopyCategory.mk t)).symm.bijective

end InfinityCat
