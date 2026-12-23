/-
The scalar of a field theory at a disjoint union of closed manifolds.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Scalar.Product
import Canon.Lemmas.FusionFieldTheory.Closed.PairVertex

/-!
# The scalar at a disjoint union

A closed oriented manifold that is the disjoint union of two others is the fold of a pair of
bordisms with the faces of the empty pair, so a field theory has at it the product of its scalars
at the two parts.

## Main results

* `FusionFieldTheory.exists_isScalarValue_disjointUnion`: the product.
-/

open CategoryTheory Opposite Simplicial Bundle Set HigherBord HigherCat TensorCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle 3 E).TotalSpace}
  {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
  (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj)
  {M N S : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [BoundarylessManifold (𝓡∂ 3) N]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 3) S] [IsManifold (𝓡∂ 3) ∞ S] [BoundarylessManifold (𝓡∂ 3) S]

include hP in
/-- **The scalar at a disjoint union.** If a theory has the scalar `z` at every bordism that is
`M` and the scalar `z'` at every bordism that is `N`, it has the scalar `z * z'` at some bordism
that is their disjoint union `S`. -/
theorem exists_isScalarValue_disjointUnion
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (oM : Manifold.Orientation (𝓡∂ 3) M) (oN : Manifold.Orientation (𝓡∂ 3) N)
    (oS : Manifold.Orientation (𝓡∂ 3) S) (iM : M → S) (iN : N → S)
    (hM : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ iM) (hN : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ iN)
    (hoM : oM.Preserves oS iM) (hoN : oN.Preserves oS iN)
    (injM : Function.Injective iM) (injN : Function.Injective iN)
    (hdisj : Disjoint (range iM) (range iN)) (hcov : range iM ∪ range iN = univ) {z z' : k}
    (hz : ∀ p, PBordStrGamma.IsClosedOrientedManifold pr φ p M oM → P.IsScalarValue Z p z)
    (hz' : ∀ p, PBordStrGamma.IsClosedOrientedManifold pr φ p N oN → P.IsScalarValue Z p z') :
    ∃ p, PBordStrGamma.IsClosedOrientedManifold pr φ p S oS ∧
      P.IsScalarValue Z p (z * z') := by
  obtain ⟨c, hcM, hcN, hcS, hc⟩ :=
    exists_pairVertex hφ oM oN oS iM iN hM hN hoM hoN injM injN hdisj hcov
  let c' := (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (2 : ℕ)).map
    (eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) c
  refine ⟨_, hcS, isScalarValue_map_fold P hP Z c (StableStrTuple.empty _ E 3 0 c'.1.1)
    (fun L ψ a _ hψ => ?_) (hz _ hcM) (hz' _ hcN)⟩
  refine Eq.trans ?_ (Eq.symm ((congrArg (StableStrTuple.reindex fun i => (ψ i).toOrderHom)
    (StableStrTuple.empty_gamma 3 c'.1.1 _)).trans (StableStrTuple.empty_reindex 3 2 c'.1.1 _)))
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  have h : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (2 : ℕ)).map ψ.op).app
      (op ⦋0⦌) c' = (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (2 : ℕ)).map
        (ψ ≫ eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) c := by
    rw [op_comp, Functor.map_comp]
    rfl
  refine (congrArg (fun t => t.1.2 β) h).trans ?_
  exact hc _ (fun i => ((ψ ≫ eqToHom (loopIndex_zeroIndex 3)) i).toOrderHom)
    ⟨a, fun x y => congrArg ((eqToHom (loopIndex_zeroIndex 3)) a).toOrderHom (hψ x y)⟩ β

end FusionFieldTheory
