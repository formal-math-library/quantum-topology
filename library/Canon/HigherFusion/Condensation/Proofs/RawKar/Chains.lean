import Canon.HigherFusion.Condensation.Proofs.FullSub.EssentialImage
import Canon.HigherFusion.Condensation.Proofs.Locality.MonadStep
import Canon.HigherFusion.Condensation.Proofs.Calculus.Calculus
import Canon.Lemmas.HigherFusion.Condensation.EnvelopeObjects
import Canon.HigherFusion.Condensation.Proofs.RawKar.Objects
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The walking chains and strings

The walking chain of bimodules has, up to paths, only the objects `X_j` and `Y_j` of its
presentation.  So all its objects are condensates of the `X_j`, and the walking string is the
full subcategory on these.

## Main results

* `HigherFusion.Condensation.condensatesExhaust_stringsι`: the chains consist of condensates.
* `HigherFusion.Condensation.exists_π₀_stringsObj_eq`: the objects of the strings.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

variable (k : Fin (n + 1) → SimplexCategory)

/-- **The chains consist of condensates** of the objects of the strings. -/
theorem condensatesExhaust_stringsι : CondensatesExhaust ((walkingBimoduleStringsι.{u} n).app k) :=
    by
  intro z
  have hR := (isFreeOn_walkingChainsUnit k).1
  have kR : ∀ K, SSet.KanComplex (((walkingChains.{u} n).obj k).obj K) := fun K => hR.2.1 K.unop
  obtain ⟨p, hp⟩ := exists_objMap_of_isFreeOn (isFreeOn_walkingChainsUnit k) z
  obtain ⟨j, rfl | rfl⟩ := bimoduleShape_obj_eq k p
  · exact ⟨stringsObj k j, condenses_of_π₀_mk_eq hR.1 kR hp⟩
  · -- the copy at `j` of the presentation of the walking condensation
    let c : condensationPresentation.{u} (n + 1) ⟶ (walkingChains.{u} n).obj k :=
      lift (𝟙 _) (constantAt (P := (vertexPoints.{u} n).obj k) j _) ≫
        (pushout.inr (vertexFacesι.{u} n)
          (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k ≫
          (walkingChainsUnit.{u} n).app k
    have hc : ∀ q, objMap c q = objMap ((walkingChainsUnit.{u} n).app k) (objMap ((pointsAt n q ≫
        pushout.inr (vertexFacesι.{u} n)
          (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k) j) := fun
              q =>
      congrArg (objMap ((walkingChainsUnit.{u} n).app k)) (objMap_copies k j q)
    have h := condenses_map c (condenses_condensationShape.{u} (n + 1))
    rw [hc, hc] at h
    exact ⟨stringsObj k j, condenses_congr hR.1 kR rfl hp h⟩

/-- The points `X_j` in the strings. -/
noncomputable def stringsPoints : vertexPoints.{u} n ⟶ (walkingBimoduleStrings.{u} n) where
  app k := (exists_comp_fullSubι ((walkingChains.{u} n).obj k) (walkingChainsComponents k)
    ((bimoduleShapeX n ≫ walkingChainsUnit.{u} n).app k) fun d => ⟨d, rfl⟩).choose
  naturality k k' φ := by
    have hk := fun k => (exists_comp_fullSubι ((walkingChains.{u} n).obj k)
        (walkingChainsComponents k)
      ((bimoduleShapeX n ≫ walkingChainsUnit.{u} n).app k) fun d => ⟨d, rfl⟩).choose_spec
    ext K L x
    refine Subtype.ext ?_
    refine (congrArg (fun t => (t.app K).app L ((((vertexPoints n).map φ).app K).app L x))
      (hk k')).trans ?_
    refine (congrArg (fun t => (t.app K).app L x)
      ((bimoduleShapeX n ≫ walkingChainsUnit.{u} n).naturality φ)).trans ?_
    exact congrArg ((((walkingChains.{u} n).map φ).app K).app L)
      (congrArg (fun t => (t.app K).app L x) (hk k)).symm

/-- The points `X_j` of the strings are those of the chains. -/
theorem stringsPoints_ι : stringsPoints ≫ (walkingBimoduleStringsι.{u} n) = bimoduleShapeX n ≫
    walkingChainsUnit.{u} n := by
  ext k : 2
  exact (exists_comp_fullSubι ((walkingChains.{u} n).obj k) (walkingChainsComponents k)
    ((bimoduleShapeX n ≫ walkingChainsUnit.{u} n).app k) fun d => ⟨d, rfl⟩).choose_spec

/-- The points are the objects `X_j`. -/
theorem objMap_stringsPoints (j : ((vertexPoints.{u} n).obj k).Obj) :
    objMap ((stringsPoints).app k) j = stringsObj k j :=
  Subtype.ext (congrArg (fun t => objMap (t.app k) j) (stringsPoints_ι))

/-- **The objects of the strings** are, up to paths, the objects `X_j`. -/
theorem exists_π₀_stringsObj_eq (p : ((walkingBimoduleStrings.{u} n).obj k).Obj) :
    ∃ j, SSet.π₀.mk (stringsObj k j) = SSet.π₀.mk p := by
  have h := p.2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id] at h
  obtain ⟨j, hj⟩ := mem_componentsSubcomplex_zero.1 h
  exact ⟨j, π₀_mk_fullSub_eq _ _ hj⟩

end HigherFusion.Condensation
