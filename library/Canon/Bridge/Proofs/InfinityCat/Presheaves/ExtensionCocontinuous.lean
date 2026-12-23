import Canon.Bridge.Proofs.InfinityCat.Presheaves.ArrowTotals
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictionInputs

/-!
# Extensions along a lifted Yoneda embedding preserve small colimits

A map out of the collage of a lifted Yoneda embedding that is given by colimit cocones at every
presheaf is a pointwise left extension on the presheaves.  Over each object the arrows from the
representables into a small colimit diagram are, up to weak equivalence, those into the cocone, so
the extension carries small colimits to colimits.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.5.

## Main result

* `InfinityFoundations.diagramVertex_inclBase_comp_mem_cocontinuousFunctors`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage diagramVertex)
open SSet.mapCollage (IsSource inclBase)
open InfinityCat.KanExtensions (IsExtendedAt)

universe v w

noncomputable section

namespace InfinityFoundations

open InfinityCat

variable {C : SSet.{w + 1}} [SSet.Quasicategory C] [∀ n, Small.{w} (C.obj n)]
  [SSet.Quasicategory (SSet.presheaves.{w} C)]
  [SSet.Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj C)]
  [SSet.Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj (SSet.presheaves.{w} C))]
  {j : C ⟶ SSet.presheaves.{w} C} {E : SSet.{max (w + 1) v}} [SSet.Quasicategory E]

/-- The restriction to lifted presheaves of a map out of the collage of a lifted Yoneda embedding
given by colimit cocones at every presheaf preserves the colimits of small shapes. -/
theorem preservesColimitsOfShape_inclBase_comp (hj : IsYonedaEmbedding j)
    (F : mapCollage (SSet.uliftFunctor.{v, w + 1}.map j) ⟶ E)
    (hF : ∀ d, IsExtendedAt (IsSource (SSet.uliftFunctor.{v, w + 1}.map j)) F
      ((inclBase (SSet.uliftFunctor.{v, w + 1}.map j)).app _ d))
    {K : SSet.{max (w + 1) v}} (hK : ∀ n, Small.{w} (K.obj n)) :
    PreservesColimitsOfShape K (inclBase (SSet.uliftFunctor.{v, w + 1}.map j) ≫ F) := by
  intro k x hk
  have hf : InfinityCat.IsFullyFaithful (SSet.uliftFunctor.{v, w + 1}.map j) :=
    isFullyFaithful_ulift_of_isYonedaEmbedding hj
  exact isColimitCocone_iff_isColimitCylinder.2 (SSet.isColimitCylinder_comp_of_pointwise _ _
    hk.choose (KanExtensions.isColimitCylinder_cyl_comp_inclBase hf F hF x)
    (fun v ↦ KanExtensions.isColimitCylinder_cyl_comp_inclBase hf F hF _)
    (isWeakEquivalence_vertexFibreMap_of_isYonedaEmbedding hj hK hk))

/-- The restriction to lifted presheaves of such a map is a vertex of the maps preserving small
colimits. -/
theorem diagramVertex_inclBase_comp_mem_cocontinuousFunctors (hj : IsYonedaEmbedding j)
    (F : mapCollage (SSet.uliftFunctor.{v, w + 1}.map j) ⟶ E)
    (hF : ∀ d, IsExtendedAt (IsSource (SSet.uliftFunctor.{v, w + 1}.map j)) F
      ((inclBase (SSet.uliftFunctor.{v, w + 1}.map j)).app _ d)) :
    diagramVertex (inclBase (SSet.uliftFunctor.{v, w + 1}.map j) ≫ F) ∈
      {g | SSet.PreservesSmallColimits.{w}
        (lift (𝟙 (SSet.uliftFunctor.{v, w + 1}.obj (SSet.presheaves.{w} C)))
            (SSet.stdSimplex.isTerminalObj₀.from _) ≫ uncurry (SSet.yonedaEquiv.symm g))} :=
  (diagramVertex_mem_cocontinuousFunctors_iff _).2 fun _ hK ↦
    preservesColimitsOfShape_inclBase_comp hj F hF hK

end InfinityFoundations
