import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts

/-!
# Evaluation of D-modules on the point at the ground algebra

The dg point of the de Rham prestack of the point over the ground algebra exists, and evaluation
at it is an equivalence from the D-modules on the point to the modules over the ground algebra.

## Main results

* `DerivedGeometry.Prestack.isIso_proj_deRham_point`
* `DerivedGeometry.Prestack.exists_isEquivalence_underlyingEvaluation_point`
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace DerivedGeometry.Prestack

variable (k : Type u) [CommRing k]

/-- The de Rham prestack of the point is a point. -/
theorem isIso_proj_deRham_point : IsIso (deRham (point k)).proj := by
  have : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 (animatedAlgebras k)))
  exact (isPullback_fibreProduct (point k).proj
    (animatedAlgebras.reducedPoints k)).isIso_snd_of_isIso

variable [Algebra ℚ k]

/-- **D-modules on the point are the modules over the ground algebra**, by evaluation at the dg
point over it. -/
theorem exists_isEquivalence_underlyingEvaluation_point :
    ∃ y : (dgPoints (deRham (point k)) : SSet.{u + 1}) _⦋0⦌,
      (dgPoints.algebra (deRham (point k))).app _ y = groundVertex k ∧
        InfinityCat.IsEquivalence (underlyingEvaluation (deRham (point k)) y) := by
  obtain ⟨y, hy, e, he, hc⟩ :=
    exists_isEquivalence_dmod_point (isCoCartesianFibration_moduleFamilyProj k)
  refine ⟨y, hy, ?_⟩
  suffices ∀ a, (dgPoints.algebra (deRham (point k))).app _ y = a →
      ∀ e : (QCoh (deRham (point k)) : SSet.{u + 1}) ⟶ InfinityCat.underlying (modProj a),
        InfinityCat.IsEquivalence e →
        e ≫ (InfinityCat.underlying (modProj a)).ι ≫ (Mod a).ι =
          (QCoh (deRham (point k))).ι ≫ evaluation (deRham (point k)) y ≫ (Mod _).ι →
        InfinityCat.IsEquivalence (underlyingEvaluation (deRham (point k)) y) from
    this _ hy e he hc
  rintro a rfl e he hc
  suffices h : underlyingEvaluation (deRham (point k)) y = e by rwa [h]
  refine (cancel_mono (InfinityCat.underlying (modProj _)).ι).1 ((cancel_mono (Mod _).ι).1 ?_)
  rw [Category.assoc e, hc, underlyingEvaluation]
  exact (congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _)

end DerivedGeometry.Prestack
