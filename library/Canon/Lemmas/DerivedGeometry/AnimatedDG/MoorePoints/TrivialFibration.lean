import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.SphereLifting
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.BoundaryExtension
import Canon.Lemmas.HigherCat.CoherentExhaust
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Surjective Moore equivalences are trivial fibrations

The faces of a map from the boundary of a simplex to a simplicial abelian group form a sphere, so
the map of simplicial sets underlying a surjective Moore equivalence lifts against the boundary
inclusions.

## Main results

* `DerivedGeometry.IsMooreEquivalence.hasLiftingProperty_boundary`
* `DerivedGeometry.IsMooreEquivalence.isWeakEquivalence_of_surjective`
-/

universe u

open CategoryTheory Simplicial Opposite MorphismProperty SSet

namespace DerivedGeometry

variable {E B : SimplicialObject AddCommGrpCat.{u}}

/-- The underlying map of simplicial sets. -/
abbrev underlyingSetMap (g : E ⟶ B) :
    (E ⋙ forget AddCommGrpCat : SSet.{u}) ⟶ B ⋙ forget AddCommGrpCat :=
  Functor.whiskerRight g (forget AddCommGrpCat)

/-- The faces of the faces of a boundary agree where they meet. -/
theorem map_boundaryFace_eq {m : ℕ} (i j : Fin (m + 2)) (h : i ≤ j) :
    ((∂Δ[m + 2] : (Δ[m + 2] : SSet.{u}).Subcomplex) : SSet.{u}).map (SimplexCategory.δ i).op
        (boundaryFace (m + 1) j.succ) =
      ((∂Δ[m + 2] : (Δ[m + 2] : SSet.{u}).Subcomplex) : SSet.{u}).map (SimplexCategory.δ j).op
        (boundaryFace (m + 1) i.castSucc) :=
  Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.δ_comp_δ h))

/-- The faces of a map from a boundary form a sphere. -/
theorem isSphere_boundaryFace {n : ℕ}
    (φ : ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
      (E ⋙ forget AddCommGrpCat : SSet.{u})) :
    IsSphere (A := E) fun j => φ.app _ (boundaryFace n j) := by
  cases n with
  | zero => trivial
  | succ m =>
    exact fun i j h => (NatTrans.naturality_apply φ (SimplexCategory.δ i).op _).symm.trans
      ((congrArg (φ.app (op ⦋m⦌)) (map_boundaryFace_eq i j h)).trans
        (NatTrans.naturality_apply φ (SimplexCategory.δ j).op _))

/-- A map out of a standard simplex at the face `j` is the face of its simplex. -/
theorem app_boundaryFace_ι {X : SSet.{u}} {n : ℕ} (τ : Δ[n + 1] ⟶ X) (j : Fin (n + 2)) :
    τ.app _ (boundaryFace n j).1 = X.δ j (yonedaEquiv τ) := by
  refine Eq.trans (congrArg (τ.app _) ?_)
    (NatTrans.naturality_apply τ (SimplexCategory.δ j).op (stdSimplex.objEquiv.symm (𝟙 _)))
  exact stdSimplex.objEquiv.injective (Category.comp_id (SimplexCategory.δ j)).symm

/-- A surjective Moore equivalence lifts against the boundary inclusions. -/
theorem IsMooreEquivalence.hasLiftingProperty_boundary {g : E ⟶ B} (hg : IsMooreEquivalence g)
    (hs : ∀ d, Function.Surjective (g.app d)) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (underlyingSetMap g) := by
  refine ⟨fun {φ τ} sq => ?_⟩
  cases n with
  | zero =>
    obtain ⟨v, hv⟩ := hs _ (SSet.yonedaEquiv τ)
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv (X := (E ⋙ forget AddCommGrpCat : SSet.{u})).symm v,
      ?_, SSet.yonedaEquiv.injective ?_⟩
    · ext
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hv
  | succ n =>
    have hsq : ∀ j, g.app _ (φ.app _ (boundaryFace n j)) =
        B.δ j (yonedaEquiv τ : B _⦋n + 1⦌) := fun j =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) (boundaryFace n j)).trans
        (app_boundaryFace_ι τ j)
    obtain ⟨v, hv, hv'⟩ := hg.exists_lift_faces hs (isSphere_boundaryFace φ) hsq
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv (X := (E ⋙ forget AddCommGrpCat : SSet.{u})).symm v,
      boundary_hom_ext fun j => ?_, SSet.yonedaEquiv.injective ?_⟩
    · refine (app_boundaryFace_ι
        (SSet.yonedaEquiv (X := (E ⋙ forget AddCommGrpCat : SSet.{u})).symm v) j).trans ?_
      rw [Equiv.apply_symm_apply]
      exact hv' j
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hv

/-- A surjective Moore equivalence is a weak homotopy equivalence. -/
theorem IsMooreEquivalence.isWeakEquivalence_of_surjective {g : E ⟶ B}
    (hg : IsMooreEquivalence g) (hs : ∀ d, Function.Surjective (g.app d)) :
    HigherCat.IsWeakEquivalence (underlyingSetMap g) := by
  refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms ?_
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact hg.hasLiftingProperty_boundary hs n

end DerivedGeometry
