/-
The functor from pointed braided fusion categories to pre-metric groups: statement.
-/
import Canon.FurtherTheorems.PointedBraided

/-!
# Pointed braided fusion categories are pre-metric groups

The functor that takes a pointed braided fusion category over an algebraically closed field to its
pre-metric group is an equivalence of categories.
-/

universe w v u

namespace FurtherTheorems.PointedBraided

open CategoryTheory PointedBraidedFusionCat

/-- Let `k` be an algebraically closed field.  Every orthogonal homomorphism between the pre-metric
groups of two pointed braided fusion categories over `k` is induced by a braided tensor functor,
and two braided tensor functors that induce the same homomorphism are isomorphic as tensor
functors.  The functor from pointed braided fusion categories to pre-metric groups is an
equivalence of categories.

Catalogue: qt-thm-w-part-pointed-braided-quadratic-forms-1 -/
theorem toPreMetricGroup_isEquivalence (k : Type w) [Field k] [IsAlgClosed k] :
    (∀ (C₁ C₂ : PointedBraidedFusionCat.{w, v, u} k)
      (f : C₁.preMetricGroup ⟶ C₂.preMetricGroup),
      ∃ F : BraidedTensorFunctor k C₁.carrier C₂.carrier, inducedHom F = f) ∧
    (∀ (C₁ C₂ : PointedBraidedFusionCat.{w, v, u} k)
      (F F' : BraidedTensorFunctor k C₁.carrier C₂.carrier),
      inducedHom F = inducedHom F' → Nonempty (F ≅ F')) ∧
    (toPreMetricGroup.{w, w, u} k).IsEquivalence := sorry

end FurtherTheorems.PointedBraided
