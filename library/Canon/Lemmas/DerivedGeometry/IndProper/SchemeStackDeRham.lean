import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.DerivedGeometry.DeRhamPointEvaluation
import Canon.Lemmas.DerivedGeometry.IndProper.LineProjection
import Canon.Lemmas.DerivedGeometry.IndProper.UnderlyingDeRham

/-!
# De Rham prestacks of derived stacks of schemes

The de Rham prestack of a prestack with underlying scheme is pointwise equivalent to that of the
derived stack of the scheme, and the de Rham prestack of the derived stack of `Spec k` to that of
the point, to which there is one map from every prestack.

## Main results

* `DerivedGeometry.Prestack.hom_ext_deRham_point`;
* `DerivedGeometry.Prestack.exists_isPointwiseEquivalence_deRham_schemeStack`;
* `DerivedGeometry.Prestack.isPointwiseEquivalence_deRhamMap_toPoint_of_final`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- There is one map to the de Rham prestack of the point. -/
theorem hom_ext_deRham_point {Z : Prestack k} (a b : Z ⟶ deRham (point k)) : a = b := by
  have := isIso_proj_deRham_point k
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact (cancel_mono (deRham (point k)).proj).1
    ((Hom.points_proj a).trans (Hom.points_proj b).symm)

variable [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
include hT

/-- The de Rham prestack of a prestack with underlying scheme `Y₀` is pointwise equivalent to
that of the derived stack of `Y₀`. -/
theorem exists_isPointwiseEquivalence_deRham_schemeStack {Y W : Prestack k}
    {Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {e : (classicalPoints Y.obj).left ⟶ schemePointsNerve Y₀}
    (he : IsUnderlyingScheme Y.obj Y₀ e) (η : (schemeOrdinaryPoints k).obj Y₀ ⟶ W.obj)
    (hη : IsUniversalMapTo IsDerivedStack η) :
    ∃ c : deRham Y ⟶ deRham W, IsPointwiseEquivalence c := by
  obtain ⟨φ, hφ⟩ := exists_isPointwiseEquivalence_deRham_functorDeRham he
  obtain ⟨ψ, hψ⟩ := exists_isPointwiseEquivalence_functorDeRham_deRham η
    (isEquivalence_schemeOnClassicalPoints hT η hη)
  exact ⟨φ ≫ ψ, hφ.comp hψ⟩

/-- The de Rham prestack of the derived stack of `Spec k` is that of the point. -/
theorem isPointwiseEquivalence_deRhamMap_toPoint_of_final {W : Prestack k}
    (η : (schemeOrdinaryPoints k).obj
      (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))) ⟶ W.obj)
    (hη : IsUniversalMapTo IsDerivedStack η) :
    IsPointwiseEquivalence (deRhamMap (toPoint W)) := by
  obtain ⟨ψ, hψ⟩ := exists_isPointwiseEquivalence_functorDeRham_deRham η
    (isEquivalence_schemeOnClassicalPoints hT η hη)
  have := isIso_proj_deRham_point k
  have hr : IsPointwiseEquivalence (toPoint (deRham (point k))) :=
    isPointwiseEquivalence_of_rlp
      (have : IsIso (Hom.points (toPoint (deRham (point k)))) :=
        inferInstanceAs (IsIso (deRham (point k)).proj)
      MorphismProperty.rlp_of_isIso _ _)
  refine hψ.of_comp_left (hr.of_comp_right ?_)
  have key : (ψ ≫ deRhamMap (toPoint W)) ≫ toPoint (deRham (point k)) =
      toPoint ((schemeDeRham k).obj (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (Hom.points_proj (ψ ≫ deRhamMap (toPoint W))))
  rw [key]
  exact isPointwiseEquivalence_toPoint_schemeDeRham_final

end DerivedGeometry.Prestack
