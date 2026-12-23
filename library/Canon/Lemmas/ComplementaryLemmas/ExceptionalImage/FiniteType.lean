import Canon.AlgebraicGeometry.Analytic.Comparison
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.CoordinateCover
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.VectorSpace
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints

/-!
# Exceptional inverse images on complex points

The complex points of a separated scheme of finite type over the complex numbers form a closed
subspace of a vector space. So the exceptional inverse image from the point exists.

## Main results

* `ComplementaryLemmas.exists_isClosedEmbedding_complexPoints`
* `ComplementaryLemmas.nonempty_exceptionalInverseImage_complexPoints`
-/

universe w

open AlgebraicGeometry CategoryTheory StatementNotions.SchemePoints Topology
open AlgebraicGeometry.Scheme (ComplexPoints)

noncomputable section

namespace ComplementaryLemmas

/-- The complex points of a separated scheme of finite type form a closed subspace of a vector
space. -/
theorem exists_isClosedEmbedding_complexPoints {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] : ∃ (k : ℕ) (n : Fin k → ℕ)
      (f : ComplexPoints X s → (∀ i, Fin (n i) → ℂ) × (Fin k → ℂ) × ℝ), IsClosedEmbedding f := by
  let Y : Over (Spec (.of ℂ)) := Over.mk s
  have : LocallyOfFiniteType Y.hom := ‹_›
  have : QuasiCompact Y.hom := ‹_›
  have : IsSeparated Y.hom := ‹_›
  have : T2Space (ComplexPoints X s) := t2Space_analyticPoints (X := Y)
  obtain ⟨k, U, hU, h⟩ := exists_finite_affine_cover (X := Y)
  choose n π hπ hC using fun i ↦ exists_presentation (hU i)
  have hc i : IsClosedEmbedding fun p ↦ (chart (hU i) (hπ i) (hC i) p).1 := by
    refine (IsClosed.isClosedEmbedding_subtypeVal ?_).comp
      (chart (hU i) (hπ i) (hC i)).isClosedEmbedding
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun q _ ↦ isClosed_eq (MvPolynomial.continuous_eval q) continuous_const
  exact ⟨k, n, exists_isClosedEmbedding_of_cover (fun i ↦ isOpen_pointsIn (U i))
    (iUnion_pointsIn h) hc⟩

variable (k : Type) [Field k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{0} k))]

/-- The exceptional inverse image from the point to the complex points of a separated scheme of
finite type exists. -/
theorem nonempty_exceptionalInverseImage_complexPoints {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] :
    Nonempty (TopCat.Sheaf.ExceptionalInverseImage k (TopCat.isTerminalPUnit.from
      (TopCat.of (ComplexPoints X s)))) := by
  obtain ⟨m, n, f, hf⟩ := exists_isClosedEmbedding_complexPoints s
  exact nonempty_exceptionalInverseImage_from (i := TopCat.ofHom ⟨f, hf.continuous⟩) hf

end ComplementaryLemmas
