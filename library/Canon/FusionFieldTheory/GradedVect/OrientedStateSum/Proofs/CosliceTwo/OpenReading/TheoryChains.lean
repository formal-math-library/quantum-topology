/-
The chain of a coloured theory below a stabilised theory.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.PlanarCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceChains
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ForgetLines

/-!
# Cells of a theory below a stabilised one

A theory with colours in the two-level coslice whose theory below is that of a stabilised theory
has closed cells above those of its strictification, and the lines of its natural surfaces forget
the colours in the base.  These are the hypotheses of the chain of its surfaces.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_theoryCells`: **the cells and the forgetting.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Bundle HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Extension (modelUnit modelHom)
open FusionFieldTheory.Stabilise
open CobordismLow.Local (IsTarget model)
open CobordismLow.DualLink (IsComponentInclusion)
open CartesianMonoidalCategory (toUnit)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {B : Type} [TopologicalSpace B]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {GZ : Canon.GammaSpace.{0} 3} (hGZ : GZ.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hGZ' : Canon.IsInjectivelyFibrant GZ)
  {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)}
  (kD : ∀ (m : SegalGamma) K, SSet.KanComplex ((D.obj m).obj K))
  (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
  {ι : D ⟶ A} (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K))
  (Φ : D ⟶ ofGammaSpace GZ)
  (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
  (hB : ∀ n, IsTarget ((baseFamily (firstTwo.obj GZ)).obj n))
  {r : doubleBase (firstTwo.obj GZ) ⟶ Functor.curry.obj (model (D ⋙ truncation 2 1))}
  (hr : Functor.whiskerRight Φ (truncation 2 1) ≫ doubleUnit (firstTwo.obj GZ) ≫ r =
    modelUnit (D ⋙ truncation 2 1))
  {Ξ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ →
    TotalSpace (EuclideanSpace ℝ (Fin 3)) E'} (hΞ : IsStabilisingIso Ξ)

include hGZ hGZ' kD kA hι hΦ hB hr in
/-- **The cells of a coloured theory below a stabilised one, and forgetting.** -/
theorem exists_theoryCells (b : B)
    (T : (symmMonoidalFun (colouredPlanar E B) (familyObj (levels GZ))).Obj)
    (Z₃ : (symmMonoidalFun (oriented E') A).Obj)
    (hT : SSet.π₀.mk (X := (symmMonoidalFun (colouredPlanar E B)
          (Functor.curry.obj (model (A ⋙ truncation 2 1)))).core)
        (symmMonoidalFun.postcompObj
          ((forget GZ ≫ r) ≫ modelHom (Functor.whiskerRight ι (truncation 2 1))) T) =
      SSet.π₀.mk (symmMonoidalFun.postcompObj (modelUnit (A ⋙ truncation 2 1))
        ((truncationPrecomp (stabiliseTruncated 2 2 (colourStabilisation B Ξ)
          (isStabilisingIso_colourStabilisation B hΞ)) A).app (op ⦋0⦌) Z₃))) :
    ∃ (z₀ : ((levelsTotal GZ 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)
      (mc : (closedCells 2 (n := 0) (colouredPlanar E B)).obj (op (zeroIndex 0)) ⟶
        (closedCells 2 (n := 0) (familyObj (levels GZ))).obj (op (zeroIndex 0))),
      HomotopyClass.mk (mc ≫ (closedCellsMap 2 (n := 0)
          (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels GZ)))).app
            (op (zeroIndex 0))) =
        HomotopyClass.mk ((closedCellsMap 2 (n := 0) (symmMonoidalFun.strictify (n := 0 + 2) T)).app
          (op (zeroIndex 0))) ∧
      ∀ {g : lineDiagram (gammaUnit (colouredPlanar E B)) ⟶ surfaces GZ 1 (totalUnitPoint z₀)},
        SameClass (g ≫ surfaceLines z₀ ≫
            gammaLines (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels GZ))) ≫
              Canon.InjectiveReplacement.unit _)
          (gammaLines (symmMonoidalFun.strictify T) ≫ Canon.InjectiveReplacement.unit _) →
        SameClass (g ≫ baseLines z₀) (gammaLines (planarForget E B) ≫
          gammaLines (PBordStrGamma.oneColour b (EuclideanSpace ℝ (Fin 2)) E 2 2) ≫
            g ≫ baseLines z₀) := by
  have hF : IsTarget (firstTwo.obj GZ) :=
    CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
        (HigherCat.Bridge.isSymmetricMonoidalComplete_ofGammaSpace hGZ))
  have hT' : ∀ n, IsTarget ((levels GZ).obj n) := fun n ↦ isTarget_levels hGZ hGZ' n
  obtain ⟨z₀⟩ := nonempty_levelsTotal_zero hGZ hGZ'
  obtain ⟨mc, -, -, hmc, -⟩ := exists_planarCells b (Φ := Φ) (ι := ι)
    (d := doubleUnit (firstTwo.obj GZ)) (p := forget GZ)
    (r := r ≫ modelHom (Functor.whiskerRight ι (truncation 2 1)))
    (μ := modelUnit (A ⋙ truncation 2 1)) kD
    (fun m K ↦ hGZ'.kanComplex_obj _) kA (fun m K ↦ Codiagonal.kanComplex_obj (hT' _) _)
    (fun m K ↦ Codiagonal.kanComplex_obj (hB _) _) hΦ hι
    (fun m K ↦ isWeakEquivalence_doubleUnit hF m K)
    (fun m K ↦ Extension.isWeakEquivalence_modelUnit _ m K)
    ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun t ↦ CategoryStruct.comp t _) ((Category.assoc _ _ _).trans hr)).trans
        (Extension.modelUnit_naturality _))))
    hΞ T Z₃ ((congrArg (fun t ↦ SSet.π₀.mk (symmMonoidalFun.postcompObj t T))
      (Category.assoc _ _ _)).symm.trans hT)
  exact ⟨z₀, mc, hmc, sameClass_forget_of_truncation hB (fun m K ↦ kD m _) kA hι Φ hΦ hF hr
    (PBordStrGamma.oneColour_comp_forgetColour (b := b) ..)
    (planarForget_comp_stabiliseTruncated hΞ) T Z₃ hT⟩

end FusionFieldTheory.CosliceTwo
