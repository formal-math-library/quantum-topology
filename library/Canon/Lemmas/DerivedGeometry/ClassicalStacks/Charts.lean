import Canon.Lemmas.DerivedGeometry.ClassicalStacks.AffineOpens
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.DiscreteOpens

/-!
# Classical schemes and the algebras of their affine opens

A derived stack with a cover by affine opens is classical exactly when the algebras of its affine
opens are discrete.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, chapter 2, 3.3.8.

## Main results

* `DerivedGeometry.Prestack.IsClassical.isTruncated`;
* `DerivedGeometry.Prestack.isClassical_iff_charts`.
-/

universe u

open Simplicial

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}

/-- The algebras of the affine opens of a classical scheme are discrete. -/
theorem IsClassical.isTruncated (h : IsClassical Z) (y : Z.points _⦋0⦌)
    (hy : IsAffineOpenPoint Z y) : animatedAlgebras.IsTruncated 0 (Z.proj.app _ y) :=
  isTruncated_of_isClassicalAmong h hy

/-- A derived scheme is classical exactly when the algebras of its charts have homology in degree
zero only. -/
theorem isClassical_iff_charts (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hstack : IsDerivedStack Z.obj) (hcover : HasAffineOpenCover Z) :
    IsClassical Z ↔ ∀ y : AffineChart Z, ∀ n : ℤ, n ≠ 0 →
      (DGModule.self y.algebra.1.obj).HomologyVanishes n := by
  refine ⟨fun h y => y.isTruncated_zero_iff.1 (h.isTruncated _ y.2), fun h =>
    isUniversalMapTo_classicalPointsInclusion_of_cover (ι := {y // IsAffineOpenPoint Z y}) hstack
      (fun y => y.2) (fun x hx => ?_) fun x => ?_⟩
  · obtain ⟨y, hy, e⟩ := hcover x hx
    exact ⟨⟨y, hy⟩, e⟩
  · obtain ⟨y, e, he⟩ := exists_chart_of_isAffineOpenPoint hT x.2
    exact (animatedAlgebras.isTruncated_iff_of_isInvertibleEdge (e.map Z.proj) (he.map _)).2
      (y.isTruncated_zero_iff.2 (h y))

end DerivedGeometry.Prestack
