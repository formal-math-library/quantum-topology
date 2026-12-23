/-
The stabilised theory of a selected fixed point, read on bordisms with signs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.OrientedPullback
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SelectedBoundary

/-!
# The stabilised theory on bordisms with signs

Stabilised to the plane, the theory of a selected fixed point of space shares a component with its
moved oriented theory read through the signs of the frames and included in the target: both are
theories of the constant fixed point of the positive half.

## Main results

* `FusionFieldTheory.Stabilise.π₀_mk_truncationPrecomp_signPullback`: **the two theories share a
  component.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
open Canon.Bordism Bundle
open HigherCat hiding cellIndex mapSpace
open CobordismLow (Opens.fieldBord mapPoint isAdmissible_mapPoint)
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBordMap)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Extension (Signs)
open FusionFieldTheory.TwoDim (pointDiagram)

noncomputable section

namespace FusionFieldTheory.Stabilise

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A)
  {X' Q' : Type} [TopologicalSpace X'] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q'] [ContinuousSMul (Matrix.rotationGroup 3) Q']
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr' : Q' → X'} {φ' : Q' → (orthonormalFrameBundle 3 E').TotalSpace}
  {X Q : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [ContinuousSMul (Matrix.rotationGroup 2) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle 2 E).TotalSpace}

/-- **The two theories share a component.** Along every equivariant sign of the frames which is
positive at the frames of the pair, the stabilised theory of a selected fixed point shares a
component with the image of its moved oriented theory. -/
theorem π₀_mk_truncationPrecomp_signPullback
    {u : (coherentNat (forgetLast ⋙ Opens.fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    {pt : pointDiagram ⟶ model (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    {t : Opens.fieldBord (frameType 2 2) ⟶ model (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    {ht : (RotationSphere.restrictFields _).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj _)).inv.app (op ⦋0⦌) (Canon.mapSpace.ofHom t)) =
      (RotationSphere.forgetColourTheory _).app (op ⦋0⦌) u}
    {x : (A.obj (1 : ℕ)).Obj} (S : SelectedFixedPoint ι u pt t ht x)
    (hA : IsSymmetricMonoidalComplete A)
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3) A).Obj}
    (hZ : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
      PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 3) E' hφ' Z
        ((targetFixedPoints ι).app (op ⦋0⦌) S.spatial))
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
    (hΦ : IsStabilisingIso Φ) (v : C(Q, Q'))
    (hv : ∀ (g : Matrix.rotationGroup 2) q, v (g • q) = Stabilisation.rotationHom 2 g • v q)
    (hfr : ∀ q, IsStabilisedFrame Φ (φ q) (φ' (v q)))
    (c : C(OrthonormalFrameB 2 E, Signs 2))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin 2) ℝ) b, c (g • b) = g • c b)
    (hcq : ∀ q, c (φ q) = QuotientGroup.mk 1) :
    SSet.π₀.mk (X := (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2)
        (A ⋙ NUpleSimplicialSpace.truncation 2 1)).core)
      (symmMonoidalFun.postcompObj (Functor.whiskerRight ι (NUpleSimplicialSpace.truncation 2 1))
        ((coherentNat.precomp (fst _ (CategoryTheory.Prod.snd SegalGamma
            (Fin 2 → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{0} 2).obj (zeroIndex 2)) ≫
          CobordismLow.strToFieldBord E ≫
            fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)) _).app (op ⦋0⦌) S.moved)) =
      SSet.π₀.mk ((truncationPrecomp (stabiliseTruncated 2 2 Φ hΦ) A).app (op ⦋0⦌) Z) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2
    (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2
    (A ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
  let M := coherentNat.precomp (fst _ (CategoryTheory.Prod.snd SegalGamma
      (Fin 2 → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{0} 2).obj (zeroIndex 2)) ≫
    CobordismLow.strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1)) ≫
    coherentNat.postcomp _ (Functor.uncurry.map
      (Functor.whiskerRight ι (NUpleSimplicialSpace.truncation 2 1)))
  have hmoved := congrArg (SSet.mapπ₀ M) S.moved_class
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hmoved
  refine hmoved.trans ?_
  have hT := isTheoryOfFixedPoint_postcompObj (Matrix.rotationGroup.inclusion 2) E
    (Functor.whiskerRight ι (NUpleSimplicialSpace.truncation 2 1)) hφ
    (isTheoryOfFixedPoint_signPullback hφ c hc hcq S.oriented S.positive S.positive_eq)
  obtain ⟨w, hw⟩ := isTheoryOfFixedPoint_stabilise (inclusion_rotationHom 2) hφ hφ' hΦ v hv
    hfr hZ
  exact π₀_mk_eq_of_isTheoryOfFixedPoint E (Matrix.rotationGroup.inclusion 2)
    (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hA) hφ _ hT
    ⟨w, hw.trans (π₀_mk_stabFixedPoints_selected ι S)⟩

end FusionFieldTheory.Stabilise
