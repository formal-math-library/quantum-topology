import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CollageUnit
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ExtensionCocontinuous
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictionInputs

/-!
# The cocontinuous extension along a lifted Yoneda embedding

Let `j : C ⟶ P(C)` be a Yoneda embedding of a small infinity-category, lifted to a larger
universe.  A pointwise left extension along it preserves small colimits and, the embedding being
fully faithful, restricts to the map it extends.  So every map from `C` to an infinity-category with small colimits is, up to equivalence,
the restriction of one that preserves small colimits.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.5 and Theorem 5.1.5.6.

## Main results

* `InfinityFoundations.exists_cocontinuous_extension`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open SSet.mapCollage (IsSource inclSource inclBase toBase)
open InfinityCat.KanExtensions (IsExtendedAt)

universe w v

noncomputable section

namespace InfinityFoundations

open InfinityCat

variable {C : SSet.{w + 1}} [SSet.Quasicategory C] [∀ n, Small.{w} (C.obj n)]
  [SSet.Quasicategory (SSet.presheaves.{w} C)] {j : C ⟶ SSet.presheaves.{w} C}
  {E : SSet.{max (w + 1) v}} [SSet.Quasicategory E]

/-- **Cocontinuous extensions exist.**  Into an infinity-category with small colimits every map
from `C` is equivalent to the restriction along the lifted Yoneda embedding of a map out of the
presheaves that preserves small colimits. -/
theorem exists_cocontinuous_extension (hj : IsYonedaEmbedding j)
    (hE : InfinityCat.HasSmallColimits.{w} E) (i : SSet.uliftFunctor.{v, w + 1}.obj C ⟶ E) :
    ∃ L : SSet.uliftFunctor.{v, w + 1}.obj (SSet.presheaves.{w} C) ⟶ E,
      (∀ S : SSet.{max (w + 1) v}, (∀ n, Small.{w} (S.obj n)) → PreservesColimitsOfShape S L) ∧
        AreNaturallyEquivalent i (SSet.uliftFunctor.{v, w + 1}.map j ≫ L) := by
  let f := SSet.uliftFunctor.{v, w + 1}.map j
  have := SSet.mapCollage.quasicategory f
  have hcol := hasColimitsAlong_ulift_of_hasSmallColimits.{w, v} (j := j) hE i
  obtain ⟨G, hG, hGcol⟩ := KanExtensions.exists_extension (P := IsSource f)
    ((SSet.mapCollage.sourceIso f).inv ≫ i) (fun x hx ↦ by
      rw [← KanExtensions.exists_eq_inclBase f x hx]
      exact hcol.exists_colimit x.base)
  have hGs : inclSource f ≫ G = i := by
    rw [← SSet.mapCollage.sourceIso_hom_ι, Category.assoc, hG, Iso.hom_inv_id_assoc]
  have hK : ∀ d, IsExtendedAt (IsSource f) G ((inclBase f).app _ d) := fun d ↦
    hGcol _ (KanExtensions.not_isSource_inclBase f d)
  refine ⟨inclBase f ≫ G, fun S hS ↦ preservesColimitsOfShape_inclBase_comp hj G hK hS,
    inclSource f ▷ Δ[1] ≫ toBase f ≫ G, ?_, ?_,
    KanExtensions.isInvertibleTransformation_toBase
      (isFullyFaithful_ulift_of_isYonedaEmbedding.{w, v} hj) G hK⟩
  · rw [SSet.ι₀_comp_assoc, reassoc_of% SSet.mapCollage.ι₀_toBase, hGs]
  · rw [SSet.ι₁_comp_assoc, reassoc_of% SSet.mapCollage.ι₁_toBase,
      SSet.mapCollage.inclSource_proj_assoc]

end InfinityFoundations
