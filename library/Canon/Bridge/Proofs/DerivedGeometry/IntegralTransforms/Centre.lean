import Canon.Bridge.Proofs.InfinityCat.LinearTransform.InducedPostcomposition
import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.IntegralTransform
import Canon.DerivedGeometry.MappingStack
import Canon.InfinityCat.EnvelopingAlgebra
import Canon.InfinityCat.IntegralTransform
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback

/-!
# The centre of sheaves on a stack from integral transforms at the diagonal

If the integral transform at the diagonal `X ⟶ X × X` is an equivalence and so is pullback along
the constant paths of the diagonal, then the transform followed by that pullback identifies
sheaves on the loop stack with the linear endofunctors of sheaves on `X` over sheaves on `X × X`.

## Main results

* `DerivedGeometry.Prestack.exists_equivalence_relativeCentre`
* `DerivedGeometry.Prestack.qc_centre_eq_loops_of_linearFunctors`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))

include hq

/-- The transform at the diagonal, followed by restriction to constant paths, is an equivalence of
sheaves on the loop stack with the centre. -/
theorem exists_equivalence_relativeCentre {X : Prestack k}
    (hproj : pathReplacement.incl (diagonalOverGround X) ≫
      pathReplacement.proj (diagonalOverGround X) = diagonalOverGround X)
    (hincl : InfinityCat.IsEquivalence
      (qcMonoidalPullback (pathReplacement.incl (diagonalOverGround X))))
    {Φ : (deltaUnderlying 1 (associativeMonoidal (qcProj (loopStack X))) : SSet.{u + 1}) ⟶
      (cocontinuousLinearFunctors.{u}
          (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
          (qcMonoidalPullback (diagonalOverGround X)))
        (leftModuleOfFunctor.toAlgebra
            (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
          (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X)))) : SSet.{u + 1})}
    (hΦ : IsIntegralTransform (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
      (associativeMonoidal (qcProj X)) (qcMonoidalPullback (diagonalOverGround X))
      (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X)))
      (qcMonoidalPullback (fibreProduct.fst (diagonalOverGround X) (diagonalOverGround X)))
      (qcMonoidalPullback
        (fibreProduct.toPathReplacement (diagonalOverGround X) (diagonalOverGround X)))
      (qcMonoidalPullback_proj _) Φ)
    (hΦe : InfinityCat.IsEquivalence Φ) :
    ∃ (e : (deltaUnderlying 1 (associativeMonoidal (qcProj (loopStack X))) : SSet.{u + 1}) ⟶
        (relativeCentre.{u} (associativeMonoidal (qcProj X))
            (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
          (qcMonoidalPullback (diagonalOverGround X)) : SSet.{u + 1}))
      (S : leftModuleOfFunctor
          (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
          (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X))) ⟶
        leftModuleOfFunctor (associativeMonoidal (qcProj X))
          (qcMonoidalPullback (diagonalOverGround X))),
      InfinityCat.IsEquivalence e ∧
        IsInducedModuleMap _ _ _ _
          (qcMonoidalPullback (pathReplacement.incl (diagonalOverGround X))) S ∧
        e ≫ Subcomplex.ι _ = Φ ≫ Subcomplex.ι _ ≫ (ihom _).map S := by
  have := isSymmetricMonoidal_qcProj hq X
  have := isSymmetricMonoidal_qcProj hq (fibreProduct (toPoint X) (toPoint X))
  have := isSymmetricMonoidal_qcProj hq (pathReplacement (diagonalOverGround X))
  have hp := isDeltaMonoidal_associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X)))
  have hX := isDeltaMonoidal_associativeMonoidal (qcProj X)
  obtain ⟨S, c, hS, hc, hcS⟩ :=
    IsMonoidalFunctor.exists_isInducedModuleMap_isEquivalence.{u} hp
      (isDeltaMonoidal_associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X)))) hX
      hΦ.2.1 (isMonoidalFunctor_qcMonoidalPullback hq _) hincl
      (g' := qcMonoidalPullback (diagonalOverGround X))
      (by rw [← qcMonoidalPullback_comp, hproj])
      (hΦ.1.isCoCartesianFibration_module hp.isCoCartesianFibration hX.isCoCartesianFibration)
  exact ⟨Φ ≫ c, S, hΦe.comp hc, hS, (Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) hcS)⟩

/-- The centre is sheaves on the loop stack, given the enveloping algebra and that the integral
transform at the diagonal exists and is an equivalence. -/
theorem qc_centre_eq_loops_of_linearFunctors {X : Prestack k}
    (hEnv :
    InfinityCat.IsEnvelopingAlgebra.{u} (associativeMonoidal (qcProj (point k)))
        (associativeMonoidal (qcProj X))
            (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
        (qcMonoidalPullback (toPoint X))
        (qcMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X)))
        (qcMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X)))
        (qcMonoidalPullback (diagonalOverGround X)))
    (hproj : pathReplacement.incl (diagonalOverGround X) ≫
      pathReplacement.proj (diagonalOverGround X) = diagonalOverGround X)
    (hincl : InfinityCat.IsEquivalence
      (qcMonoidalPullback (pathReplacement.incl (diagonalOverGround X))))
    (hΦ : ∃ Φ, IsIntegralTransform.{u}
        (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
        (associativeMonoidal (qcProj X)) (qcMonoidalPullback (diagonalOverGround X))
        (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X)))
        (qcMonoidalPullback (fibreProduct.fst (diagonalOverGround X) (diagonalOverGround X)))
        (qcMonoidalPullback
          (fibreProduct.toPathReplacement (diagonalOverGround X) (diagonalOverGround X)))
        (qcMonoidalPullback_proj _) Φ ∧ InfinityCat.IsEquivalence Φ) :
    InfinityCat.IsEnvelopingAlgebra.{u} (associativeMonoidal (qcProj (point k)))
        (associativeMonoidal (qcProj X))
            (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
        (qcMonoidalPullback (toPoint X))
        (qcMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X)))
        (qcMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X)))
        (qcMonoidalPullback (diagonalOverGround X)) ∧
      InfinityCat.IsEquivalence
        (qcMonoidalPullback (pathReplacement.incl (diagonalOverGround X))) ∧
      ∃ (e : (deltaUnderlying 1 (associativeMonoidal (qcProj (loopStack X))) : SSet.{u + 1}) ⟶
          (relativeCentre.{u} (associativeMonoidal (qcProj X))
              (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
            (qcMonoidalPullback (diagonalOverGround X)) : SSet.{u + 1}))
        (Φ : (deltaUnderlying 1 (associativeMonoidal (qcProj (loopStack X))) : SSet.{u + 1}) ⟶
          (cocontinuousLinearFunctors.{u}
              (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
              (qcMonoidalPullback (diagonalOverGround X)))
            (leftModuleOfFunctor.toAlgebra
                (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
              (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X)))) : SSet.{u + 1}))
        (S : leftModuleOfFunctor
            (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
            (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X))) ⟶
          leftModuleOfFunctor (associativeMonoidal (qcProj X))
            (qcMonoidalPullback (diagonalOverGround X))),
        InfinityCat.IsEquivalence e ∧
          IsIntegralTransform (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
            (associativeMonoidal (qcProj X)) (qcMonoidalPullback (diagonalOverGround X))
            (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X)))
            (qcMonoidalPullback (fibreProduct.fst (diagonalOverGround X) (diagonalOverGround X)))
            (qcMonoidalPullback
              (fibreProduct.toPathReplacement (diagonalOverGround X) (diagonalOverGround X)))
            (qcMonoidalPullback_proj _) Φ ∧
          IsInducedModuleMap _ _ _ _
            (qcMonoidalPullback (pathReplacement.incl (diagonalOverGround X))) S ∧
          e ≫ Subcomplex.ι _ = Φ ≫ Subcomplex.ι _ ≫ (ihom _).map S := by
  obtain ⟨Φ, hΦ, hΦe⟩ := hΦ
  obtain ⟨e, S, he, hS, heS⟩ := exists_equivalence_relativeCentre hq hproj hincl hΦ hΦe
  exact ⟨hEnv, hincl, e, Φ, S, he, hΦ, hS, heS⟩

end DerivedGeometry.Prestack
