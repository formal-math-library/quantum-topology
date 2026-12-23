import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulTransport
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.YonedaInputs
import Canon.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Restriction along a lifted Yoneda embedding: the hypotheses

A Yoneda embedding `j` of a small infinity-category, lifted to a larger universe, is fully
faithful.  Into an infinity-category with small colimits all diagrams have colimits along it, and
every map that preserves small colimits is the pointwise left extension of its restriction along
it, because `j` is dense.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1 and Lemma 5.1.5.5.

## Main results

* `InfinityFoundations.isFullyFaithful_of_isYonedaEmbedding_small`,
  `InfinityFoundations.isFullyFaithful_ulift_of_isYonedaEmbedding`
* `InfinityFoundations.hasColimitsAlong_ulift_of_hasSmallColimits`
* `InfinityFoundations.isExtendedAt_of_mem_cocontinuousFunctors`
* `InfinityCat.diagramVertex_mem_cocontinuousFunctors_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage homOfVertex diagramVertex)
open SSet.mapCollage (IsSource inclBase proj)
open InfinityCat.KanExtensions (HasColimitsAlong IsExtendedAt)

universe w v u

noncomputable section

namespace InfinityCat

variable {D E : SSet.{u}} [SSet.Quasicategory D] [SSet.Quasicategory E]

/-- A vertex of the maps preserving small colimits is a map that carries colimit cylinders of
small shapes to colimit cylinders. -/
theorem mem_cocontinuousFunctors_iff_forall_shape (g : ((ihom D).obj E) _⦋0⦌) :
    g ∈ {g | SSet.PreservesSmallColimits.{w} (lift (𝟙 D) (SSet.stdSimplex.isTerminalObj₀.from D) ≫
        uncurry (SSet.yonedaEquiv.symm g))} ↔
      ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
        PreservesColimitsOfShape K (homOfVertex g) :=
  preservesSmallColimits_iff _

/-- A map carrying colimit cylinders of small shapes to colimit cylinders is a vertex of the maps
preserving small colimits. -/
theorem diagramVertex_mem_cocontinuousFunctors_iff (F : D ⟶ E) :
    diagramVertex F ∈ {g | SSet.PreservesSmallColimits.{w}
        (lift (𝟙 D) (SSet.stdSimplex.isTerminalObj₀.from D) ≫
          uncurry (SSet.yonedaEquiv.symm g))} ↔
      ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), PreservesColimitsOfShape K F := by
  rw [mem_cocontinuousFunctors_iff_forall_shape, SSet.homOfVertex_diagramVertex_eq]

end InfinityCat

namespace InfinityFoundations

open InfinityCat

variable {C : SSet.{w + 1}} [SSet.Quasicategory C] [∀ n, Small.{w} (C.obj n)]
  {j : C ⟶ SSet.presheaves.{w} C}

/-- A Yoneda embedding of a small infinity-category is fully faithful. -/
theorem isFullyFaithful_of_isYonedaEmbedding_small (hj : IsYonedaEmbedding j) :
    InfinityCat.IsFullyFaithful j :=
  isFullyFaithful_of_isYonedaEmbedding hj hasColimitsAlong_vertex
    fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ

/-- The lift of a Yoneda embedding to a larger universe is fully faithful. -/
theorem isFullyFaithful_ulift_of_isYonedaEmbedding
    [SSet.Quasicategory (SSet.presheaves.{w} C)]
    [SSet.Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj C)]
    [SSet.Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj (SSet.presheaves.{w} C))]
    (hj : IsYonedaEmbedding j) :
    InfinityCat.IsFullyFaithful (SSet.uliftFunctor.{v, w + 1}.map j) :=
  isFullyFaithful_ulift (isFullyFaithful_of_isYonedaEmbedding_small hj)

omit [SSet.Quasicategory C] in
/-- Into an infinity-category with small colimits every diagram on the lift of a small
infinity-category has colimits along the lift of a map to its presheaves. -/
theorem hasColimitsAlong_ulift_of_hasSmallColimits {E : SSet.{max (w + 1) v}}
    [SSet.Quasicategory E] (hE : InfinityCat.HasSmallColimits.{w} E)
    (F : SSet.uliftFunctor.{v, w + 1}.obj C ⟶ E) :
    HasColimitsAlong (SSet.uliftFunctor.{v, w + 1}.map j) F :=
  hasColimitsAlong_ulift j hE F

/-- A map out of lifted presheaves that preserves small colimits is the pointwise left extension
of its restriction along a lifted Yoneda embedding. -/
theorem isExtendedAt_of_mem_cocontinuousFunctors [SSet.Quasicategory (SSet.presheaves.{w} C)]
    [SSet.Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj (SSet.presheaves.{w} C))]
    (hj : IsYonedaEmbedding j) {E : SSet.{max (w + 1) v}} [SSet.Quasicategory E]
    (g : ((ihom (SSet.uliftFunctor.{v, w + 1}.obj (SSet.presheaves.{w} C))).obj E) _⦋0⦌)
    (hg : g ∈ {g | SSet.PreservesSmallColimits.{w}
        (lift (𝟙 (SSet.uliftFunctor.{v, w + 1}.obj (SSet.presheaves.{w} C)))
            (SSet.stdSimplex.isTerminalObj₀.from _) ≫ uncurry (SSet.yonedaEquiv.symm g))})
    (d : (SSet.uliftFunctor.{v, w + 1}.obj (SSet.presheaves.{w} C)) _⦋0⦌) :
    IsExtendedAt (IsSource (SSet.uliftFunctor.{v, w + 1}.map j))
      (proj (SSet.uliftFunctor.{v, w + 1}.map j) ≫ homOfVertex g)
      ((inclBase (SSet.uliftFunctor.{v, w + 1}.map j)).app _ d) := by
  have : ∀ n, Small.{w} ((SSet.uliftFunctor.{v, w + 1}.obj C).obj n) := fun n ↦
    (SSet.Ulift.small_obj_iff C n).2 inferInstance
  exact isExtendedAt_comp_of_preserves _ (hasSmallSimplices_presheaves C).ulift _
    (fun K hK h x hh ↦ (mem_cocontinuousFunctors_iff_forall_shape g).1 hg K hK h x hh)
    (isExtendedAt_proj_ulift j (isExtendedAt_proj_of_isYonedaEmbedding hj d.down))

end InfinityFoundations
