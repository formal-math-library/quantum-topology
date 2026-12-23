/-
The values of the theory of a fixed point at bordisms with the structure of one frame.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.Agreement
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.Oriented.TheoryOfFixedPoint
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.FrameAction
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# Values at framed cells

A field theory of a homotopy fixed point has at a framed cell, read with the structure of the
frame of any point of the total space, the value of the underlying framed theory, up to a path in
the space of such cells.  When the fixed point comes from the constant one of the positive half of
an oriented theory through a map of targets, this is the image of the value of the oriented theory
at the cell oriented by its frame.

## Main results

* `FusionFieldTheory.π₀_mk_evalAt_frame_of_isTheoryOfFixedPoint`: **values at framed cells.**
* `FusionFieldTheory.evalAt_fromFieldModel`: the values of a theory of bordisms with a frame as
  field.
* `FusionFieldTheory.Stabilise.π₀_mk_evalAt_frame_positive`: **values at framed cells below an
  oriented theory.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow (Opens.fieldBord)
open FusionFieldTheory.Extension (Signs frameAt)

noncomputable section

namespace FusionFieldTheory

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The values of the framed theory of bordisms with a frame as field. -/
theorem evalAt_fromFieldModel (W : (coherentNat (Opens.fieldBord (frameType n n))
      (Functor.uncurry.obj A)) _⦋0⦌) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (b : (((PBordFrGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    (symmMonoidalFun.evalAt A K b).app (op ⦋0⦌) ((TwoDim.fromFieldModel A).app (op ⦋0⦌) W) =
      (coherentNat.evalAt (((1 : ℕ), K) : SegalGamma × _)
        (((TwoDim.toFrames n).app (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌) b)).app (op ⦋0⦌)
          W :=
  congrArg (fun t => t.app (op ⦋0⦌) W) (coherentNat.precomp_evalAt
    (fst (Functor.uncurry.obj (PBordFrGamma n n))
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) ≫ TwoDim.toFrames n)
    (((1 : ℕ), K) : SegalGamma × _) _)

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
  {Q : Type} [TopologicalSpace Q] [MulAction G Q] [ContinuousSMul G Q] {pr : Q → X}
  {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}

/-- **Values at framed cells.** A field theory of a homotopy fixed point has, at a framed cell
with the structure of the frame of any point of the total space, a value in the component of that
of the underlying framed theory. -/
theorem π₀_mk_evalAt_frame_of_isTheoryOfFixedPoint
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj}
    {h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌}
    (hZ : PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h) (q : Q)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (b : (((PBordFrGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    SSet.π₀.mk ((symmMonoidalFun.evalAt A K
        (StableStrTuple.frame (ContinuousMap.const (ExtSimplex 0) (φ q)) b)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt A K b).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  obtain ⟨u, e⟩ := hZ
  let F := homotopyFixedPoints.forget (ContinuousMap.yonedaPresheaf extSimplexTop G)
    (symmMonoidalFun (PBordFrGamma n n) A).core
  let V := symmMonoidalFun.evalAt A K b
  let q₀ : Q := extSing.vertexEquiv Q ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) u)
  have hu : (homotopyFixedPoints.forget (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)).app (op ⦋0⦌) u =
      ContinuousMap.const _ q₀ :=
    ((extSing.vertexEquiv Q).symm_apply_apply _).symm
  have hunder : F.app (op ⦋0⦌) ((homotopyFixedPoints.precomp u).app (op ⦋0⦌)
        ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z)) =
      (PBordStrGamma.restrictFrames Z).app (op ⦋0⦌) (ContinuousMap.const _ (φ q₀)) := by
    rw [homotopyFixedPoints.forget_precomp_app_zero, hu]
    have e₀ : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    change (PBordStrGamma.restrictFramesMap E A).app (op ⦋0⦌)
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.map (𝟙 _) Z,
          _) = (PBordStrGamma.restrictFramesMap E A).app (op ⦋0⦌)
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.map
          (⦋0⦌.const ⦋0⦌ 0).op Z, _)
    rw [e₀]
    rfl
  have hjoin : SSet.π₀.mk ((PBordStrGamma.restrictFrames Z).app (op ⦋0⦌)
        (ContinuousMap.const _ (φ q))) =
      SSet.π₀.mk ((PBordStrGamma.restrictFrames Z).app (op ⦋0⦌)
        (ContinuousMap.const _ (φ q₀))) := by
    obtain ⟨σ, hσ₀, hσ₁⟩ := (extSing.exists_edge_iff_joined (φ q) (φ q₀)).2
      ((joined_of_isClassifyingReduction E χ hφ q q₀).map hφ.2.2.1)
    have h' := congrArg (SSet.mapπ₀ (PBordStrGamma.restrictFrames Z))
      (SSet.π₀.sound (SSet.Edge.mk (X := ContinuousMap.yonedaPresheaf extSimplexTop
        (Bundle.OrthonormalFrameB n E)) σ (extSing_δ_one_edge σ) (extSing_δ_zero_edge σ)))
    rw [hσ₀, hσ₁] at h'
    exact ((SSet.mapπ₀_mk (PBordStrGamma.restrictFrames Z) _).symm.trans h').trans
      (SSet.mapπ₀_mk (PBordStrGamma.restrictFrames Z) _)
  refine (congrArg SSet.π₀.mk (PBordStrGamma.evalAt_restrictFrames Z _ K b)).symm.trans ?_
  refine (SSet.mapπ₀_mk V _).symm.trans (Eq.trans (congrArg (SSet.mapπ₀ V) ?_) (SSet.mapπ₀_mk V _))
  exact (hjoin.trans (congrArg SSet.π₀.mk hunder).symm).trans
    ((SSet.mapπ₀_mk F _).symm.trans ((congrArg (SSet.mapπ₀ F) e).trans (SSet.mapπ₀_mk F _)))

namespace Stabilise

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [ContinuousSMul (Matrix.rotationGroup 2) Q] {pr : Q → X}
  {φ : Q → (Bundle.orthonormalFrameBundle 2 E).TotalSpace}

/-- **Values at framed cells below an oriented theory.** Let the fixed point of a theory lie, after
a map `ν` of targets, in the component of the constant fixed point of the positive half of an
oriented theory `W`.  Its value at a framed cell is, up to a path, the image under `ν` of the value
of `W` at the cell oriented by its frame. -/
theorem π₀_mk_evalAt_frame_positive
    (hφ : Bundle.IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2) A).Obj}
    {h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (symmMonoidalFun (PBordFrGamma 2 2) A).core) _⦋0⦌}
    (hZ : PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 2) E hφ Z h)
    (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj B)) _⦋0⦌)
    {positive :
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 B (Matrix.rotationGroup.inclusion 2)
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (symmMonoidalFun (PBordFrGamma 2 2) B).core) _⦋0⦌}
    (hpos : positive.1 = Functor.HomObj.ofNatTrans (SSet.const
      ((TwoDim.fromFieldModel B).app (op ⦋0⦌) ((coherentNat.precomp (frameAt (n := 2)
        (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W))))
    (ν : B ⟶ A)
    (he : SSet.π₀.mk h =
      SSet.π₀.mk ((postcompFixedPoints (Matrix.rotationGroup.inclusion 2) ν).app (op ⦋0⦌) positive))
    (q : Q) (K : (Fin 2 → SimplexCategory)ᵒᵖ)
    (b : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj K) _⦋0⦌) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt A K
        (StableStrTuple.frame (ContinuousMap.const (ExtSimplex 0) (φ q)) b)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk (((ν.app (1 : ℕ)).app K).app (op ⦋0⦌)
        ((coherentNat.evalAt (((1 : ℕ), K) : SegalGamma × _)
          (((frameAt (n := 2) (QuotientGroup.mk 1 : Signs 2)).app
            (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌)
              (((TwoDim.toFrames 2).app (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌) b))).app
          (op ⦋0⦌) W)) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 B (Matrix.rotationGroup.inclusion 2)
  let F := homotopyFixedPoints.forget
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
    (symmMonoidalFun (PBordFrGamma 2 2) A).core
  let V := symmMonoidalFun.evalAt A K b
  refine (π₀_mk_evalAt_frame_of_isTheoryOfFixedPoint E _ hφ hZ q K b).trans ?_
  refine (SSet.mapπ₀_mk (F ≫ V) h).symm.trans ((congrArg (SSet.mapπ₀ (F ≫ V)) he).trans
    ((SSet.mapπ₀_mk (F ≫ V) _).trans (congrArg SSet.π₀.mk ?_)))
  have := TwoDim.isModHom_postcompTheories ν (Matrix.rotationGroup.inclusion 2)
  have hf : (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) positive =
      (TwoDim.fromFieldModel B).app (op ⦋0⦌) ((coherentNat.precomp (frameAt (n := 2)
        (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W) := by
    rw [homotopyFixedPoints.forget_app_apply, hpos]
    exact congrArg (fun b => (symmMonoidalFun (PBordFrGamma 2 2) B).core.map b _)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))|>.trans
        ((symmMonoidalFun (PBordFrGamma 2 2) B).core.map_id_apply _ _)
  refine Eq.trans (congrArg (V.app (op ⦋0⦌)) ((congrArg (fun t => t.app (op ⦋0⦌) positive)
    (mapFixedPoints_forget (TwoDim.postcompTheories 2 ν))).trans
      (congrArg ((TwoDim.postcompTheories 2 ν).app (op ⦋0⦌)) hf))) ?_
  let x₀ := (TwoDim.fromFieldModel B).app (op ⦋0⦌) ((coherentNat.precomp (frameAt (n := 2)
    (QuotientGroup.mk 1 : Signs 2)) (Functor.uncurry.obj B)).app (op ⦋0⦌) W)
  have hν : V.app (op ⦋0⦌) ((TwoDim.postcompTheories 2 ν).app (op ⦋0⦌) x₀) =
      ((ν.app (1 : ℕ)).app K).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt B K b).app (op ⦋0⦌) x₀) :=
    congrArg (fun t => t.app (op ⦋0⦌) x₀) (coherentNat.postcomp_evalAt
      (F := Functor.uncurry.obj (PBordFrGamma 2 2) ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin 2 → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{0} 2).obj (zeroIndex 2)))
      (Functor.uncurry.map ν) (((1 : ℕ), K) : SegalGamma × _) _)
  refine hν.trans (congrArg (((ν.app (1 : ℕ)).app K).app (op ⦋0⦌)) ?_)
  refine (evalAt_fromFieldModel _ K b).trans ?_
  exact congrArg (fun t => t.app (op ⦋0⦌) W) (coherentNat.precomp_evalAt
    (G := Functor.uncurry.obj B) (frameAt (n := 2) (QuotientGroup.mk 1 : Signs 2))
    (((1 : ℕ), K) : SegalGamma × _)
    (((TwoDim.toFrames 2).app (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌) b))

end Stabilise

end FusionFieldTheory
