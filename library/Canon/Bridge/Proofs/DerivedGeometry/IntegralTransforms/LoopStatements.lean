import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Centre
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.TraceAssembly
import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.Lemmas.DerivedGeometry.PerfectStacks.FibreProduct.Stack
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical

/-!
# Loop stacks of perfect stacks from the theorems on fibre products

The theorem on relative tensor products of sheaves gives the trace of sheaves on a perfect stack
`X`, and with the theorem on integral kernels also the centre. Both are applied to the square of
`X` over the point and to the self-intersection of the diagonal, so they need the point and the
square `X × X` to be perfect (Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld
centers*, Corollary 5.2 and Theorem 5.3).

## Main results

* `DerivedGeometry.Prestack.qc_trace_eq_loops_of_perfect_square`
* `DerivedGeometry.Prestack.qc_centre_eq_loops_of_perfect_square`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]
  (hrt : ∀ {X Y Z : Prestack k}, IsDerivedStack X.obj ∧ IsPerfectQC X →
    IsDerivedStack Y.obj ∧ IsPerfectQC Y → IsDerivedStack Z.obj ∧ IsPerfectQC Z →
    ∀ (f : X ⟶ Y) (g : Z ⟶ Y),
      (∃ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
          (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
          (qcMonoidalPullback (pathReplacement.proj g))
          (qcMonoidalPullback (fibreProduct.fst f g))
          (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
          (associativeMonoidal (qcProj Y)) P) ∧
      ∀ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
            (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
            (qcMonoidalPullback (pathReplacement.proj g))
            (qcMonoidalPullback (fibreProduct.fst f g))
            (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
            (associativeMonoidal (qcProj Y)) P →
          IsStableRelativeTensor.{u} (associativeMonoidal (qcProj Y))
            (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
              (qcMonoidalPullback (pathReplacement.proj g))) P)
  (hpt : IsPerfectQC (point k))
  (hsq : ∀ {X : Prestack k}, IsDerivedStack X.obj ∧ IsPerfectQC X →
    IsPerfectQC (fibreProduct (toPoint X) (toPoint X)))

include hrt hpt hsq

/-- **Trace.** For a perfect stack the trace of sheaves is sheaves on the loop stack, given the
theorem on relative tensor products and perfection of the point and of squares. -/
theorem qc_trace_eq_loops_of_perfect_square {X : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) :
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
  have hP := And.intro (point.isDerivedStack k) hpt
  have hS := And.intro (isDerivedStack_fibreProduct (toPoint X) (toPoint X) hX.1 hX.1 hP.1) (hsq hX)
  obtain ⟨⟨P, hPe⟩, hPt⟩ := hrt hX hP hX (toPoint X) (toPoint X)
  obtain ⟨⟨Q, hQe⟩, hQt⟩ := hrt hX hS hX (diagonalOverGround X) (diagonalOverGround X)
  exact qc_trace_eq_loops_of_relativeTensor (isCoCartesianFamily_simplicialModuleFamilyProj k)
    ⟨P, hPe, hPt P hPe⟩ ⟨Q, hQe, hQt Q hQe⟩

variable (hlf : ∀ {X Y X' : Prestack k}, IsDerivedStack X.obj ∧ IsPerfectQC X →
    IsDerivedStack Y.obj ∧ IsPerfectQC Y → IsDerivedStack X'.obj ∧ IsPerfectQC X' →
    ∀ (f : X ⟶ Y) (g : X' ⟶ Y),
      (∃ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
          (associativeMonoidal (qcProj X))
          (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g))
          (qcMonoidalPullback (fibreProduct.fst f g))
          (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
          (qcMonoidalPullback_proj _) Φ) ∧
      ∀ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
          (associativeMonoidal (qcProj X))
          (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g))
          (qcMonoidalPullback (fibreProduct.fst f g))
          (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
          (qcMonoidalPullback_proj _) Φ →
        InfinityCat.IsEquivalence Φ)

include hlf

/-- **Centre.** For a perfect stack the centre of sheaves is sheaves on the loop stack, given also
that integral transforms exist and are equivalences. -/
theorem qc_centre_eq_loops_of_perfect_square {X : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) :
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
  obtain ⟨hEnv, hincl, -⟩ := qc_trace_eq_loops_of_perfect_square hrt hpt hsq hX
  have hS := And.intro
    (isDerivedStack_fibreProduct (toPoint X) (toPoint X) hX.1 hX.1 (point.isDerivedStack k))
    (hsq hX)
  obtain ⟨⟨Φ, hΦ⟩, he⟩ := hlf hX hS hX (diagonalOverGround X) (diagonalOverGround X)
  exact qc_centre_eq_loops_of_linearFunctors (isCoCartesianFamily_simplicialModuleFamilyProj k)
    hEnv (pathReplacement.incl_proj _) hincl ⟨Φ, hΦ, he Φ hΦ⟩

end DerivedGeometry.Prestack
