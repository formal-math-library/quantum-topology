import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Enveloping
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PathReplacementPullback

/-!
# The trace of sheaves on a perfect stack is sheaves on its loop space

The trace is read off from two instances of the theorem on fibre products: over the point it
gives the enveloping algebra, over the square of the stack the tensor product over that algebra
(Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Corollary 5.2).

## Main results

* `DerivedGeometry.Prestack.qc_trace_eq_loops_of_relativeTensor`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The trace is sheaves on the loop stack, given the relative tensor products at the square over
the point and at the self-intersection of the diagonal. -/
theorem qc_trace_eq_loops_of_relativeTensor
    (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k)) {X : Prestack k}
    (h₀ : ∃ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
        (associativeMonoidal (qcProj (pathReplacement (toPoint X))))
        (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
        (qcMonoidalPullback (toPoint X)) (qcMonoidalPullback (pathReplacement.proj (toPoint X)))
        (qcMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X)))
        (qcMonoidalPullback (fibreProduct.toPathReplacement (toPoint X) (toPoint X)))
        (associativeMonoidal (qcProj (point k))) P ∧
      IsStableRelativeTensor.{u} (associativeMonoidal (qcProj (point k)))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
          (qcMonoidalPullback (toPoint X)))
        (leftModuleOfFunctor.toAlgebra
          (associativeMonoidal (qcProj (pathReplacement (toPoint X))))
          (qcMonoidalPullback (pathReplacement.proj (toPoint X)))) P)
    (h₁ : ∃ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
        (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
        (associativeMonoidal (qcProj (loopStack X)))
        (qcMonoidalPullback (diagonalOverGround X))
        (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X)))
        (qcMonoidalPullback (fibreProduct.fst (diagonalOverGround X) (diagonalOverGround X)))
        (qcMonoidalPullback
          (fibreProduct.toPathReplacement (diagonalOverGround X) (diagonalOverGround X)))
        (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X)))) P ∧
      IsStableRelativeTensor.{u}
        (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
          (qcMonoidalPullback (diagonalOverGround X)))
        (leftModuleOfFunctor.toAlgebra
          (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
          (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X)))) P) :
    InfinityCat.IsEnvelopingAlgebra.{u} (associativeMonoidal (qcProj (point k)))
        (associativeMonoidal (qcProj X))
            (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
        (qcMonoidalPullback (toPoint X))
        (qcMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X)))
        (qcMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X)))
        (qcMonoidalPullback (diagonalOverGround X)) ∧
      InfinityCat.IsEquivalence
        (qcMonoidalPullback (pathReplacement.incl (diagonalOverGround X))) ∧
      ∃ (P : functorBar (associativeMonoidal (qcProj X)) (associativeMonoidal (qcProj X))
            (qcMonoidalPullback (diagonalOverGround X)) (qcMonoidalPullback (diagonalOverGround X))
                ⟶
          (deltaUnderlying 1 (associativeMonoidal (qcProj (loopStack X))) : SSet.{u + 1}))
        (J : functorBar (associativeMonoidal (qcProj X))
            (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
            (qcMonoidalPullback (diagonalOverGround X))
            (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X))) ⟶
          functorBar (associativeMonoidal (qcProj X)) (associativeMonoidal (qcProj X))
            (qcMonoidalPullback (diagonalOverGround X)) (qcMonoidalPullback (diagonalOverGround X)))
        (S : leftModuleOfFunctor
            (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
            (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X))) ⟶
          leftModuleOfFunctor (associativeMonoidal (qcProj X))
            (qcMonoidalPullback (diagonalOverGround X))),
        IsStableRelativeTensor.{u}
            (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
            (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
              (qcMonoidalPullback (diagonalOverGround X)))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
              (qcMonoidalPullback (diagonalOverGround X))) P ∧
          IsInducedModuleMap _ _ _ _
            (qcMonoidalPullback (pathReplacement.incl (diagonalOverGround X))) S ∧
          J ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ ∧
          J ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ ≫ S ∧
          InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
            (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
            (associativeMonoidal (qcProj (loopStack X)))
            (qcMonoidalPullback (diagonalOverGround X))
            (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X)))
            (qcMonoidalPullback (fibreProduct.fst (diagonalOverGround X) (diagonalOverGround X)))
            (qcMonoidalPullback
              (fibreProduct.toPathReplacement (diagonalOverGround X) (diagonalOverGround X)))
            (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X)))) (J ≫ P) := by
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  obtain ⟨_, hP, hR⟩ := h₀
  obtain ⟨_, hP', hR'⟩ := h₁
  exact ⟨isEnvelopingAlgebra_of_stableRelativeTensor hq X
      (isEquivalence_qcMonoidalPullback_incl _) hP hR,
    isEquivalence_qcMonoidalPullback_incl _,
    exists_stableRelativeTensor_of_pathReplacement hq _ _
      (isEquivalence_qcMonoidalPullback_incl _) hP' hR'⟩

end DerivedGeometry.Prestack
