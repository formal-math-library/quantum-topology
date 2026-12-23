import Canon.Bordism.Higher.CobordismCategory
import Canon.CobordismProgram.CalabiYau
import Canon.CobordismLow.DimensionOne
import Canon.HigherCat.WeakEquivalence
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The noncompact cobordism hypothesis

The theories on the noncompact part of the oriented surfaces are the Calabi–Yau objects.
-/

namespace CobordismProgram

open CategoryTheory HigherCat HigherBord Bundle

/-- **The noncompact cobordism hypothesis.** Let `C` be a symmetric monoidal `(∞,2)`-category.
Sending a functor `Z` to its value at the point, with `η` its value on the disc from the circle
to the empty 1-manifold and the fixed point given by its values on the rotated discs, is a weak
homotopy equivalence from the space of symmetric monoidal functors from the noncompact part of
the oriented surfaces to `C` onto the space of Calabi–Yau objects of `C`.  The first datum of
such an object is a dualizable object: the value at a point, of either orientation, is a weak
homotopy equivalence from the oriented one-dimensional theories, those on the truncation of the
noncompact part to objects and 1-morphisms, to the dualizable objects.

Catalogue: qt-thm-w-noncompact-cobordism-hypothesis

See more: lurie-classification-tft-cobordism-hypothesis p.94
Convention: C is a small symmetric monoidal complete 2-fold Segal space; oriented: structured for any universal orientation bundle over a CW complex; bordisms as in Calaque–Scheimbauer, not completed; a dualizable object is given by the oriented theory it determines (p.92), fixed points by families on BSO(2). -/
theorem noncompact_cobordism_hypothesis {X : Type} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] (hE : IsOrientationBundle 2 E)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C) :
    ∃ φ : (symmMonoidalFun (PBordStrNcGamma (EuclideanSpace ℝ (Fin 2)) E) C).core ⟶
        (calabiYauSpace E C hC : SSet.{0}),
      φ ≫ (calabiYauSpace E C hC).ι =
          evalDiscs E C hC ∧
        IsWeakEquivalence φ ∧
      ∀ (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)),
        ∃ ψ : (symmMonoidalFun
            (PBordStrNcGamma (EuclideanSpace ℝ (Fin 2)) E ⋙ NUpleSimplicialSpace.truncation 1 1)
            (C ⋙ NUpleSimplicialSpace.truncation 1 1)).core ⟶
            (CobordismLow.dualizableCore (isSymmetricMonoidalComplete_truncationOne hC) :
              SSet.{0}),
          ψ ≫ (CobordismLow.dualizableCore (isSymmetricMonoidalComplete_truncationOne hC)).ι =
              oneDimensional.evalPoint E C x b ∧
            IsWeakEquivalence ψ :=
  sorry

end CobordismProgram
