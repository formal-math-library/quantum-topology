/-
Field theories on coloured manifolds from families of fixed points.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FixedPoint
import Canon.FusionFieldTheory.GradedVect.Proofs.Oriented.TheoryOfFixedPoint
import Canon.Topology.RotationGroup

/-!
# Field theories on coloured manifolds

A family over the nerve of a discrete group of homotopy fixed points of the rotations on the
framed theories gives a field theory on manifolds with rotations coloured in the group, in every
symmetric monoidal complete target, namely that of the fixed point with colours of the family.

## Main results

* `FusionFieldTheory.exists_colouredTheory`: **the theory on coloured manifolds.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [DiscreteTopology G] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {X Q : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n × G) Q]
  [ContinuousSMul (Matrix.rotationGroup n × G) Q]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}

/-- **The theory on coloured manifolds.** The fixed point with colours of a family over the nerve
of a discrete group of fixed points of the rotations has a field theory. -/
theorem exists_colouredTheory (hC : IsSymmetricMonoidalComplete C)
    (hφ : Bundle.IsClassifyingReduction
      (((Matrix.rotationGroup.inclusion n).comp (ContinuousMonoidHom.fst _ G)) :
        Matrix.rotationGroup n × G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (H : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C (Matrix.rotationGroup.inclusion n)
      nerve (SingleObj G) ⟶ homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
        (symmMonoidalFun (PBordFrGamma n n) C).core) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C (Matrix.rotationGroup.inclusion n)
    ∃ T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).Obj,
      PBordStrGamma.IsTheoryOfFixedPoint
        ((Matrix.rotationGroup.inclusion n).comp (ContinuousMonoidHom.fst _ G)) E hφ T
        (colouredFixedPoint H) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n C (Matrix.rotationGroup.inclusion n)
  obtain ⟨T, hT, -⟩ := exists_isTheoryOfFixedPoint_isEquivalentObj E
    ((Matrix.rotationGroup.inclusion n).comp (ContinuousMonoidHom.fst _ G)) hC hφ
    (colouredFixedPoint H) _ (IsEquivalentObj.refl _ _)
  exact ⟨T, hT⟩

end FusionFieldTheory
