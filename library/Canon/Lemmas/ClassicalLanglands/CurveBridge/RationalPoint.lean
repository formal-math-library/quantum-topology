import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Rational points of a curve

Let `X` be an integral scheme, smooth of relative dimension one over an algebraically closed field
`k`, not necessarily quasi-compact. A point of `X` is the generic point or the point of a map
`Spec k ⟶ X` over `k`, never both, and different maps have different points.

## Main results

* `rationalPoint_injective`: a rational point is determined by its underlying point.
* `eq_genericPoint_or_exists_rationalPoint`: every other point than the generic one is rational.
* `rationalPoint_ne_genericPoint`: the generic point is not rational.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}

/-- A rational point of a scheme locally of finite type over an algebraically closed field is
determined by its underlying point. -/
theorem rationalPoint_injective [LocallyOfFiniteType X.hom] :
    Function.Injective fun p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X ↦
      p.left (IsLocalRing.closedPoint k) := fun p q h ↦
  Over.OverMorphism.ext (ext_of_apply_closedPoint_eq X.hom (Over.w p) (Over.w q) h)

variable [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left]

/-- A point of an integral curve, smooth over an algebraically closed field, is the generic point
or a rational point. -/
theorem eq_genericPoint_or_exists_rationalPoint (x : X.left) : x = genericPoint X.left ∨
    ∃ p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, p.left (IsLocalRing.closedPoint k) = x := by
  obtain ⟨V, hV, hx, -⟩ := exists_standardSmooth_chart X.hom x
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have : IsAffine V := hV
  have : SmoothOfRelativeDimension (0 + 1) (V.ι ≫ X.hom) := inferInstance
  have := SmoothOfRelativeDimension.smooth (n := 1) (V.ι ≫ X.hom)
  refine (eq_genericPoint_or_isClosed (V.ι ≫ X.hom) ⟨x, hx⟩).imp (fun h ↦ ?_) fun h ↦ ?_
  · have := congrArg V.ι h
    rwa [genericPoint_eq_of_isOpenImmersion] at this
  · let p := pointOfClosedPoint (V.ι ≫ X.hom) ⟨x, hx⟩ h
    exact ⟨Over.homMk (p ≫ V.ι)
      ((Category.assoc _ _ _).trans (pointOfClosedPoint_comp (V.ι ≫ X.hom) _ h)),
      congrArg V.ι (pointOfClosedPoint_apply (V.ι ≫ X.hom) _ h _)⟩

/-- The generic point of a smooth integral curve is not rational. -/
theorem rationalPoint_ne_genericPoint (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    p.left (IsLocalRing.closedPoint k) ≠ genericPoint X.left := fun h ↦ by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := isDiscreteValuationRing_stalk X.hom
    (h ▸ (pointEquivClosedPoint X.hom ⟨p.left, Over.w p⟩).2 : IsClosed {genericPoint X.left})
  exact IsDiscreteValuationRing.not_isField _ (Field.toIsField X.left.functionField)

end ClassicalLanglands.CurveBridge
