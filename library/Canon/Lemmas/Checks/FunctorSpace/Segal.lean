import Canon.Lemmas.Checks.FunctorSpace.Directions
import Canon.Lemmas.Checks.FunctorSpace.PowerComplete
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Coherent transformations into Segal spaces

If the slices of a diagram of Kan complexes in one direction are Segal spaces, the coherent
transformations into it form a Segal space in that direction, whatever the source.  The slices need
not be complete: restriction of the maps into a power is a trivial fibration along inner anodyne
maps, and the inclusions of the faces before and after a vertex are inner anodyne.

## Main result

* `Checks.FunctorSpace.isSegalSpace_directionSpace`
-/

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherFusion

universe u

namespace Checks.FunctorSpace

/-- Restriction of the maps into a power of a Segal space is a trivial fibration along inner anodyne
maps. -/
theorem rlp_res_powerAt_of_innerAnodyne {Y : SimplicialObject SSet.{u}}
    (hY : HasFibrantRestrictions Y) (hS : IsSegalSpace Y) (c : SimplexCategoryᵒᵖ) {S T : SSet.{u}}
    (α : S ⟶ T) (hα : SSet.innerAnodyneExtensions α) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res α (powerAt c Y)) := by
  let e : Arrow.mk (Δ[c.unop.len] ◁ α) ≅ Arrow.mk (pairShape.map c α) :=
    Arrow.isoMk (pairShapeIso c S).symm (pairShapeIso c T).symm
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff (resPowerIso c Y α)).1
    (rlp_res_of_innerAnodyne hY hS _
      ((SSet.innerAnodyneExtensions.arrow_mk_iso_iff e).1 (hα.whiskerLeft _)))

variable {E : Type} [SmallCategory E] {n : ℕ} {G : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  (hG : ∀ d, SSet.KanComplex (G.obj d)) {i : Fin n}

include hG

/-- The simplicial space of a direction is a Segal space when the slice is one. -/
theorem isSegalSpace_sliceSpace {e : E} {l : Fin n → SimplexCategory}
    (h : IsSegalSpace (sliceInclusion i e l ⋙ G)) : IsSegalSpace (sliceSpace i e l G) :=
  IsSegalSpace.of_iso (sliceSpaceIso i e l G).symm
    ((isSegalSpace_iff_of_isWeakEquivalence (Functor.whiskerLeft _ (cobar.unit G))
      (fun _ => cobar.isWeakEquivalence_unit_app G _) (fun _ => hG _)
        fun _ => HigherCat.coherentNat.kanComplex_of_kanComplex hG).1 h)

/-- **Coherent transformations into Segal spaces.**  If the slices of the target in the direction
`i` are Segal spaces, the coherent transformations form a Segal space in that direction. -/
theorem isSegalSpace_directionSpace (h : ∀ e l, IsSegalSpace (sliceInclusion i e l ⋙ G))
    (F : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    IsSegalSpace (directionSpace (direction E i) F G) := by
  have hN {F : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} :
      HasFibrantRestrictions (directionSpace (direction E i) F G) :=
    hasFibrantRestrictions_directionSpace hG
  exact isSegalSpace_of_rlp hN (fun d => hN.kanComplex d) fun p => rlp_directionSpace hG _
    (fun d => rlp_res_pairShape _ ((MorphismProperty.arrow_mk_iso_iff _ (resPowerIso _ _ _)).2
      (rlp_res_powerAt_of_innerAnodyne hN (isSegalSpace_sliceSpace hG (h _ _)) _ _
        (innerAnodyne_splitShape p)))) F

end Checks.FunctorSpace
