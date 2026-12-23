import Canon.Bridge.Proofs.InfinityCat.Rigid.FoldEdges

/-!
# The tensor product of presentable infinity-categories by coCartesian edges

The tensor product of presentable infinity-categories is that of the symmetric monoidal structure
`Pr^{L,⊗}`: a functor of two variables that preserves colimits in each is a tensor product exactly
when its edge over the fold map of two points is coCartesian.  If one of the factors is stable, the
same holds for the tensor product of presentable stable infinity-categories.

See more: Lurie, *Higher algebra*, Propositions 4.8.1.15 and 4.8.2.18.

## Main results

* `InfinityCat.PrLTensor.isCoCartesianEdge_bilinearEdge_iff`: the presentable case.
* `InfinityCat.PrLTensor.isCoCartesianEdge_bilinearEdge_iff_isStableTensorProduct`: the stable case.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat.PrLTensor

open PresentableFamily

variable {C D T : SSet.{u}}

/-- A vertex of the functors that preserve colimits in each variable is such a functor. -/
theorem preservesColimitsInEachVariable_of_mem {P : C ⊗ D ⟶ T}
    (hP : SimplicialCategory.homEquiv' (C ⊗ D) T P ∈
      (biCocontinuousFunctors.{w} C D T).obj (op ⦋0⦌)) : PreservesColimitsInEachVariable.{w} P := by
  have h := (vertex_mem_fullSubcomplex_iff _).1 hP
  exact (congrArg PreservesColimitsInEachVariable.{w}
    ((homVertexEquiv (C ⊗ D) T).symm_apply_apply P)).mp h

variable [C.Quasicategory] [D.Quasicategory] [T.Quasicategory]
  (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D)
  (hT : IsPresentable.{w} T) (P : C ⊗ D ⟶ T)

/-- The morphism of families of a functor of two variables. -/
abbrev bilinearHom (hP : PreservesColimitsInEachVariable.{w} P) :
    ofFn ![member hC, member hD] ⟶ single (member hT) :=
  familyHom ![member hC, member hD] (fun _ : Fin 1 => member hT) (FinPtd.fold.{u} 2)
    (bilinearOperation hC hD P) (preservesColimitsSeparately_bilinearOperation hC hD hP)

variable (hP : SimplicialCategory.homEquiv' (C ⊗ D) T P ∈
    (biCocontinuousFunctors.{w} C D T).obj (op ⦋0⦌)) (hB : HasUniversalBilinearMaps.{w, u})

include hB

/-- The edge of a functor of two variables is coCartesian exactly when the functor is universal. -/
theorem isCoCartesianEdge_bilinearEdge_iff_restrictsToEquivalence :
    IsCoCartesianEdge proj.{w, u} (bilinearEdge hC hD hT P hP) ↔
      ∀ (E : SSet.{u}) [Quasicategory E],
        (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
          RestrictsToEquivalence P (cocontinuousMaps.{w} T E)
            (separatelyCocontinuousMaps.{w} C D E) := by
  have h := preservesColimitsInEachVariable_of_mem hP
  have e : pairFunctor (bilinearHom hC hD hT P h) = P :=
    pairFunctor_familyHom (C₀ := member hC) (C₁ := member hD) (D := member hT) P h
  have k := isCoCartesianEdge_homEdge_iff hB (bilinearHom hC hD hT P h) rfl
  rw [e] at k
  exact k

/-- **The tensor product of presentable infinity-categories is given by the coCartesian edges** over
the fold map of two points. -/
theorem isCoCartesianEdge_bilinearEdge_iff :
    IsCoCartesianEdge proj.{w, u} (bilinearEdge hC hD hT P hP) ↔
      IsPresentableTensorProduct.{w} P :=
  (isCoCartesianEdge_bilinearEdge_iff_restrictsToEquivalence hC hD hT P hP hB).trans
    (isPresentableTensorProduct_iff_restrictsToEquivalence (C := member hC) (D := member hD) hB
      hT).symm

/-- **The tensor product of presentable stable infinity-categories is given by the coCartesian
edges** over the fold map of two points. -/
theorem isCoCartesianEdge_bilinearEdge_iff_isStableTensorProduct (hDs : IsStableCategory D) :
    IsCoCartesianEdge proj.{w, u} (bilinearEdge hC hD hT P hP) ↔ IsStableTensorProduct.{w} P :=
  (isCoCartesianEdge_bilinearEdge_iff_restrictsToEquivalence hC hD hT P hP hB).trans
    (isStableTensorProduct_iff_restrictsToEquivalence (C := member hC) (D := member hD) hB hDs
      hT).symm

end InfinityCat.PrLTensor
