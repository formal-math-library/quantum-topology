/-
Tori detect invertibility of once-extended field theories with small targets.
-/
import Canon.Bordism.Higher.TangentialType
import Canon.Lemmas.Bordism.Torus.BaseHyperbolicSaddle
import Canon.Lemmas.Bordism.Torus.InvertibleTorus

/-!
# Tori and invertibility of once-extended field theories with small targets

A once-extended field theory whose target lies in the lowest universe, like the structured bordisms,
and which has invertible values at the structured tori has invertible values at the handles, hence
at all 2-morphisms, and so at all 1-morphisms and objects.  For `d ≥ 3` the handles come from the
closed products of spheres, for `d = 2` from the circles and, the structure being spherophilic, the
saddles.

## Main results

* `HigherBord.isInvertibleTheory_of_hasInvertibleTorusValues_small`
-/

open CategoryTheory Bundle HigherCat

namespace HigherBord

/-- An invertible torus value implies invertibility for theories with small targets, for
`d = 1 + k ≥ 3` and, with a spherophilic structure, for `d = 2`. -/
theorem isInvertibleTheory_of_hasInvertibleTorusValues_small {k : ℕ} (hk : 1 ≤ k)
    (ξ : TangentialType (1 + k))
    (hd : 2 ≤ k ∨ IsSpherophilic (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E (1 + k)
      (1 + 1)) C).Obj)
    (hZ : PBordStrGamma.HasInvertibleTorusValues Z) :
    symmMonoidalFun.IsInvertibleTheory Z := by
  classical
  refine isInvertibleTheory_of_hasInvertibleHandles hC ?_
  by_cases h : 2 ≤ k
  · exact hasInvertibleHandles_of_hasInvertibleTorusValues h hC hZ fun _ hn ha hP =>
      Torus.objectInvertible_of_closedInvertible hC hn ha hP
  · exact hasInvertibleHandles_of_isSpherophilic (by omega) (hd.resolve_left h) hC hZ

end HigherBord
