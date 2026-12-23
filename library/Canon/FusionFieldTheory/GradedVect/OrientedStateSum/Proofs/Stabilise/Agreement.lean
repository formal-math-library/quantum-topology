/-
Agreement of two field theories after maps of their targets.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Uniqueness
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.DualPart
import Canon.HigherCat.LaxArrow
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedComparison

/-!
# Field theories of fixed points after maps of targets

A map of targets takes a field theory of a homotopy fixed point to a field theory of the image
of the fixed point. So two field theories on bordisms with a structure group, in two targets
mapped to a complete one, agree there as soon as the images of their fixed points do.

## Main results

* `FusionFieldTheory.Stabilise.isTheoryOfFixedPoint_postcompObj`: **naturality in the target.**
* `FusionFieldTheory.Stabilise.π₀_mk_postcompObj_eq`: **agreement.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord
open FusionFieldTheory.TwoDim (postcompTheories isModHom_postcompTheories)

noncomputable section

namespace FusionFieldTheory.Stabilise

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (χ : Γ →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)

/-- The image of the homotopy fixed points on framed theories under a map of targets. -/
def postcompFixedPoints (ν : A ⟶ B) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B χ
    homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
        (symmMonoidalFun (PBordFrGamma n n) A).core ⟶
      homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
        (symmMonoidalFun (PBordFrGamma n n) B).core :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B χ
  haveI := isModHom_postcompTheories ν χ
  mapFixedPoints (postcompTheories n ν)

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction Γ Q] [ContinuousSMul Γ Q] {pr : Q → X}
  {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}

/-- **Naturality of the theory of a fixed point in the target.** The image of a theory of a fixed
point is a theory of the image of the fixed point. -/
theorem isTheoryOfFixedPoint_postcompObj (ν : A ⟶ B)
    (hφ : Bundle.IsClassifyingReduction (χ : Γ →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj}
    {h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌}
    (hZ : PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h) :
    PBordStrGamma.IsTheoryOfFixedPoint χ E hφ (symmMonoidalFun.postcompObj ν Z)
      ((postcompFixedPoints χ ν).app (op ⦋0⦌) h) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n B χ
  obtain ⟨u, e⟩ := hZ
  refine ⟨u, Eq.trans (congrArg SSet.π₀.mk ?_) ((SSet.mapπ₀_mk (postcompFixedPoints χ ν) _).symm.trans
    ((congrArg (SSet.mapπ₀ (postcompFixedPoints χ ν)) e).trans (SSet.mapπ₀_mk _ _)))⟩
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  refine Subtype.ext (funext fun k => funext fun σ => ?_)
  exact (Category.assoc _ _ _).symm

/-- **Agreement.** Theories of fixed points whose images in a complete target lie in one component
have images in one component. -/
theorem π₀_mk_postcompObj_eq [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    {M : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hM : IsSymmetricMonoidalComplete M)
    (Ψ : A ⟶ M) (ν : B ⟶ M)
    (hφ : Bundle.IsClassifyingReduction (χ : Γ →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj}
    {T' : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) B).Obj}
    {h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌}
    {h' : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B χ
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
        (symmMonoidalFun (PBordFrGamma n n) B).core) _⦋0⦌}
    (hT : PBordStrGamma.IsTheoryOfFixedPoint χ E hφ T h)
    (hT' : PBordStrGamma.IsTheoryOfFixedPoint χ E hφ T' h')
    (hfix : SSet.π₀.mk ((postcompFixedPoints χ Ψ).app (op ⦋0⦌) h) =
      SSet.π₀.mk ((postcompFixedPoints χ ν).app (op ⦋0⦌) h')) :
    SSet.π₀.mk (X := (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) M).core)
        (symmMonoidalFun.postcompObj Ψ T) = SSet.π₀.mk (symmMonoidalFun.postcompObj ν T') := by
  obtain ⟨u, e⟩ := isTheoryOfFixedPoint_postcompObj χ E ν hφ hT'
  exact π₀_mk_eq_of_isTheoryOfFixedPoint E χ hM hφ _
    (isTheoryOfFixedPoint_postcompObj χ E Ψ hφ hT) ⟨u, e.trans hfix.symm⟩

end FusionFieldTheory.Stabilise
