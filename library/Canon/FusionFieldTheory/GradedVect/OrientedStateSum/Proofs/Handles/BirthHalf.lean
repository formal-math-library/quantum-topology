/-
The value of the stabilised theory at the birth half of a cut upper half.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.BirthValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.HalfDiscCut
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.FramedValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SelectedBoundary
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceValue

/-!
# The value at the birth half

The birth side of a cut upper half is the stabilised framed half disc, which oriented by its
frames is the standard disc.  So a theory of a selected fixed point of space has there, up to a
path, the value of the oriented theory of the fixed point at the standard disc, in the target:
with `exists_birth_square`, the square of the label of the disc.

## Main results

* `FusionFieldTheory.Handles.Tower.π₀_mk_evalAt_framedMember`: a planar theory at a framed member.
* `FusionFieldTheory.Handles.Tower.π₀_mk_evalAt_side`: the value at either side of a cut upper
  half.
* `FusionFieldTheory.Handles.Tower.π₀_mk_evalAt_birthSide`: **the value at the birth side.**
-/

open Bundle CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open HigherCat.NUpleSimplicialSpace
open HigherCat.Bridge (onePlace)
open Surface.StandardModel
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Extension (Signs frameAt)
open FusionFieldTheory.RotationSphere (discIndex)
open FusionFieldTheory.TwoDim (pointDiagram)

noncomputable section

namespace FusionFieldTheory

/-- Coherent transformations have values in one component at simplices in one component. -/
theorem π₀_mk_evalAt_congr {J : Type} [SmallCategory J] {F G : J ⥤ SSet.{0}}
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (φ : coherentNat F G _⦋0⦌) {d : J}
    {q q' : (F.obj d) _⦋0⦌} (h : SSet.π₀.mk q = SSet.π₀.mk q') :
    SSet.π₀.mk ((coherentNat.evalAt d q).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((coherentNat.evalAt d q').app (op ⦋0⦌) φ) := by
  refine ((Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G d)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← π₀_mk_strictHom_app hG, ← π₀_mk_strictHom_app hG,
    ← SSet.mapπ₀_mk, h, SSet.mapπ₀_mk]

/-- Symmetric monoidal functors have values in one component at cells in one component. -/
theorem π₀_mk_symmEvalAt_congr {n : ℕ} {R A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hA : ∀ d, SSet.KanComplex ((Functor.uncurry.obj A).obj d)) (Z : (symmMonoidalFun R A).Obj)
    {K : (Fin n → SimplexCategory)ᵒᵖ} {x x' : ((R.obj (1 : ℕ)).obj K) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk x') :
    SSet.π₀.mk ((symmMonoidalFun.evalAt A K x).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt A K x').app (op ⦋0⦌) Z) := by
  refine π₀_mk_evalAt_congr hA Z ?_
  let c : ((CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)).obj ((1 : ℕ), K)) _⦋0⦌ :=
    ULift.up (Quot.mk _ (toZero K.unop))
  exact (SSet.mapπ₀_mk (lift (𝟙 _) (SSet.const c)) x).symm.trans
    ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ x'))

namespace Handles.Tower

variable {g : ℕ} {lam : Fin g → ℝ} {i : Fin g} {t x₀ y₀ η r : ℝ}

section Plane

variable {B A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [ContinuousSMul (Matrix.rotationGroup 2) Q] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle 2 E).TotalSpace}

/-- **A planar theory at a framed member** has, below an oriented theory `W`, the value of `W`
at any simplex in the component of the member oriented by its frames. -/
theorem π₀_mk_evalAt_framedMember
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2) A).Obj}
    {h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (symmMonoidalFun (PBordFrGamma 2 2) A).core) _⦋0⦌}
    (hZ : PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 2) E hφ Z h)
    (hB : ∀ d, SSet.KanComplex ((Functor.uncurry.obj B).obj d))
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj B)) _⦋0⦌)
    {positive :
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 B (Matrix.rotationGroup.inclusion 2)
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (symmMonoidalFun (PBordFrGamma 2 2) B).core) _⦋0⦌}
    (hpos : positive.1 = Functor.HomObj.ofNatTrans (SSet.const
      ((TwoDim.fromFieldModel B).app (op ⦋0⦌) ((coherentNat.precomp (frameAt (n := 2)
        (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W))))
    (ν : B ⟶ A)
    (he : SSet.π₀.mk h = SSet.π₀.mk
      ((Stabilise.postcompFixedPoints (Matrix.rotationGroup.inclusion 2) ν).app (op ⦋0⦌) positive))
    (q : Q) (b : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op CobordismLow.Local.unitIndex)) _⦋0⦌)
    {z : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌}
    (hz : SSet.π₀.mk (((frameAt (n := 2) (QuotientGroup.mk 1 : Signs 2)).app discIndex).app
        (op ⦋0⦌) (((TwoDim.toFrames 2).app discIndex).app (op ⦋0⦌) b)) = SSet.π₀.mk z) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt A (op CobordismLow.Local.unitIndex)
        (StableStrTuple.frame (ContinuousMap.const (ExtSimplex 0) (φ q)) b)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk (((ν.app (1 : ℕ)).app (op CobordismLow.Local.unitIndex)).app (op ⦋0⦌)
        ((coherentNat.evalAt (G := Functor.uncurry.obj B) discIndex z).app (op ⦋0⦌) W)) := by
  refine (Stabilise.π₀_mk_evalAt_frame_positive E hφ hZ W hpos ν he q _ b).trans ?_
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) (π₀_mk_evalAt_congr hB W
    hz)).trans (SSet.mapπ₀_mk _ _))

end Plane

/-- Evaluations at casts of one member agree after casting. -/
theorem map_evalAt_eq_of_heq {n : ℕ} {R A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun R A).Obj) {J K K' : Fin n → SimplexCategory} (hJ : J = K) (hJ' : J = K')
    {x : ((R.obj (1 : ℕ)).obj (op K)) _⦋0⦌} {x' : ((R.obj (1 : ℕ)).obj (op K')) _⦋0⦌}
    (h : x ≍ x') :
    ((A.obj (1 : ℕ)).map (eqToHom hJ).op).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt A (op K) x).app (op ⦋0⦌) Z) =
      ((A.obj (1 : ℕ)).map (eqToHom hJ').op).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt A (op K') x').app (op ⦋0⦌) Z) := by
  subst hJ hJ'
  cases h
  rfl

/-- Equal framed tuples have, structured by one frame, equal structured tuples. -/
theorem frame_heq {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    {k k' : Fin 2 → ℕ} (hk : k = k') (c : C(ExtSimplex 0, OrthonormalFrameB 2 E))
    {b : StableStrTuple (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) 2 2 1 k 0}
    {b' : StableStrTuple (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) 2 2 1 k' 0} (h : b ≍ b') :
    StableStrTuple.frame c b ≍ StableStrTuple.frame c b' := by
  subst hk
  cases h
  rfl

/-- The index of the side of a cut upper half is that of a 2-morphism. -/
theorem partObjIndex_place :
    (consFunctor 2).obj (⦋1⦌, (onePlace 1).obj ⦋1⦌) = partObjIndex :=
  funext fun j ↦ by fin_cases j <;> rfl

section Space

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}
  {X' Q' : Type} [TopologicalSpace X'] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q'] [ContinuousSMul (Matrix.rotationGroup 3) Q']
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr' : Q' → X'} {φ' : Q' → (orthonormalFrameBundle 3 E').TotalSpace}
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [ContinuousSMul (Matrix.rotationGroup 2) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle 2 E).TotalSpace}

/-- **The value at a side.** A theory of a selected fixed point of space has, at a vertex joined
to the stabilised half disc of either side, a value in each component which contains the image of
the value of the oriented theory of the fixed point at any simplex joined to that half disc. -/
theorem π₀_mk_evalAt_side
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
    {pt : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
    {T : fieldBord (frameType 2 2) ⟶ model (D ⋙ truncation 2 1)}
    {hT : (RotationSphere.restrictFields _).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj _)).inv.app (op ⦋0⦌) (Canon.mapSpace.ofHom T)) =
      (RotationSphere.forgetColourTheory _).app (op ⦋0⦌) u}
    {x : (A.obj (1 : ℕ)).Obj} (S : SelectedFixedPoint ι u pt T hT x)
    (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3) A).Obj}
    (hZ : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
      PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 3) E' hφ' Z
        ((targetFixedPoints ι).app (op ⦋0⦌) S.spatial))
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
    (hΦ : Stabilise.IsStabilisingIso Φ) (v : C(Q, Q'))
    (hv : ∀ (a : Matrix.rotationGroup 2) q, v (a • q) = Stabilisation.rotationHom 2 a • v q)
    (hfr : ∀ q, Stabilise.IsStabilisedFrame Φ (φ q) (φ' (v q))) (q : Q)
    {k : Fin 2} (hd : IsHalfDisc g lam i t (sideSign k) x₀ y₀ η) (hr : 0 < r) (hrη : r ≤ η)
    (hmid : ∀ p, height g lam p = t → |p 0 - centre g i| ≤ halfWidth g + r → r < |p 1|)
    (hmiddle : ∀ p, height g lam p = t → |p 0 - centre g i| ≤ r → p 1 ≤ 0)
    (hx₀ : r < sideSign k * (x₀ - centre g i))
    (hx₀' : sideSign k * (x₀ - centre g i) < halfWidth g - r)
    (b : StableStrTuple (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) 2 2 1
      (fun j : Fin 2 => (partObjIndex j.castSucc).len) 0)
    (hbI : b.1.1 = fun j : Fin 2 => halfIntervals _ (monotone_sideValues i k) t hr j.castSucc)
    (hbG : b.1.2 0 = halfDiscGraph g lam t (sideSign k) b.1.1)
    {w : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3).obj (1 : ℕ)).obj
      (op partObjIndex)) _⦋0⦌}
    (hw : SSet.π₀.mk (X := ((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3).obj (1 : ℕ)).obj
        (op partObjIndex))
        (Stabilise.stabiliseTuple (k := fun j => (partObjIndex j).len) Φ hΦ
          (StableStrTuple.frame (ContinuousMap.const (ExtSimplex 0) (φ q)) b)) = SSet.π₀.mk w)
    (hA : ∀ d, SSet.KanComplex ((Functor.uncurry.obj A).obj d))
    {z₀ : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌}
    (hz₀ : ∀ b₀ : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op CobordismLow.Local.unitIndex)) _⦋0⦌,
      b₀.1.1 = sideIntervals i k hr → b₀.1.2 0 = halfDiscGraph g lam t (sideSign k) b₀.1.1 →
      SSet.π₀.mk (((frameAt (n := 2) (QuotientGroup.mk 1 : Signs 2)).app discIndex).app
        (op ⦋0⦌) (((TwoDim.toFrames 2).app discIndex).app (op ⦋0⦌) b₀)) = SSet.π₀.mk z₀)
    {z : ((A.obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋1⦌, (onePlace 1).obj ⦋1⦌)))) _⦋0⦌}
    (hdisc : SSet.π₀.mk (((A.obj (1 : ℕ)).map (eqToHom discIndex_place).op).app (op ⦋0⦌)
        ((((Functor.whiskerRight ι (truncation 2 1)).app (1 : ℕ)).app
          (op CobordismLow.Local.unitIndex)).app (op ⦋0⦌)
            ((coherentNat.evalAt (G := Functor.uncurry.obj (D ⋙ truncation 2 1)) discIndex
              z₀).app (op ⦋0⦌) S.oriented))) = SSet.π₀.mk z) :
    SSet.π₀.mk (((A.obj (1 : ℕ)).map (eqToHom partObjIndex_place).op).app (op ⦋0⦌)
      ((symmMonoidalFun.evalAt A (op partObjIndex) w).app (op ⦋0⦌) Z)) = SSet.π₀.mk z := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2
    (D ⋙ truncation 2 1) (Matrix.rotationGroup.inclusion 2)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2
    (A ⋙ truncation 2 1) (Matrix.rotationGroup.inclusion 2)
  obtain ⟨b₀, b', hI₀, hG₀, hI', hG', hb⟩ :=
    exists_sideDisc hd hr hrη hmid hmiddle hx₀ hx₀'
  obtain rfl : b' = b := Subtype.ext (Prod.ext (hI'.trans hbI.symm) (funext fun β => by
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hG'.trans ((congrArg _ (hI'.trans hbI.symm)).trans hbG.symm)))
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj (D ⋙ truncation 2 1)).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have hplane := π₀_mk_evalAt_framedMember E hφ
    (Stabilise.isTheoryOfFixedPoint_stabilise (Stabilise.inclusion_rotationHom 2) hφ hφ' hΦ v hv
      hfr hZ)
    hK S.oriented S.positive_eq
    (Functor.whiskerRight ι (truncation 2 1))
    (Stabilise.π₀_mk_stabFixedPoints_selected ι S) q b₀ (hz₀ b₀ hI₀ hG₀)
  have hval := congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).map (eqToHom discIndex_place).op)) hplane
  have hT := congrArg (fun t => t.app (op ⦋0⦌) Z) (Stabilise.truncationPrecomp_evalAt
    (Stabilise.stabiliseTruncated 2 2 Φ hΦ) A (op CobordismLow.Local.unitIndex)
    (StableStrTuple.frame (ContinuousMap.const (ExtSimplex 0) (φ q)) b₀))
  replace hval := (congrArg SSet.π₀.mk (congrArg _ hT.symm)).trans
    ((SSet.mapπ₀_mk _ _).symm.trans (hval.trans ((SSet.mapπ₀_mk _ _).trans hdisc)))
  refine Eq.trans ?_ hval
  refine ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _)
    (π₀_mk_symmEvalAt_congr hA Z hw.symm)).trans (SSet.mapπ₀_mk _ _))).trans ?_
  refine congrArg SSet.π₀.mk (map_evalAt_eq_of_heq Z partObjIndex_place discIndex_place ?_)
  refine Stabilise.stabiliseTuple_heq hΦ (funext fun j => by fin_cases j <;> rfl) ?_
  refine HEq.trans ?_ (Stabilise.map_eqToHom_natTrans_app_heq
    ((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2).obj (1 : ℕ))
    (congrArg Functor.op (appendZeroFunctor_comp_initFunctor 2).symm)
    (op CobordismLow.Local.unitIndex) (L := op ⦋0⦌)
    (StableStrTuple.frame (ContinuousMap.const (ExtSimplex 0) (φ q)) b₀)).symm
  exact frame_heq (funext fun j => by fin_cases j <;> rfl) _ hb.symm

/-- **The value at the birth side.** A theory of a selected fixed point of space has, at a vertex
joined to the stabilised birth half disc, a value in each component which contains the image of
the value of the oriented theory of the fixed point at the standard disc. -/
theorem π₀_mk_evalAt_birthSide
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
    {pt : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
    {T : fieldBord (frameType 2 2) ⟶ model (D ⋙ truncation 2 1)}
    {hT : (RotationSphere.restrictFields _).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj _)).inv.app (op ⦋0⦌) (Canon.mapSpace.ofHom T)) =
      (RotationSphere.forgetColourTheory _).app (op ⦋0⦌) u}
    {x : (A.obj (1 : ℕ)).Obj} (S : SelectedFixedPoint ι u pt T hT x)
    (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3) A).Obj}
    (hZ : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
      PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 3) E' hφ' Z
        ((targetFixedPoints ι).app (op ⦋0⦌) S.spatial))
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
    (hΦ : Stabilise.IsStabilisingIso Φ) (v : C(Q, Q'))
    (hv : ∀ (a : Matrix.rotationGroup 2) q, v (a • q) = Stabilisation.rotationHom 2 a • v q)
    (hfr : ∀ q, Stabilise.IsStabilisedFrame Φ (φ q) (φ' (v q))) (q : Q)
    (hd : IsHalfDisc g lam i t (sideSign 1) x₀ y₀ η) (hr : 0 < r) (hrη : r ≤ η)
    (hmid : ∀ p, height g lam p = t → |p 0 - centre g i| ≤ halfWidth g + r → r < |p 1|)
    (hmiddle : ∀ p, height g lam p = t → |p 0 - centre g i| ≤ r → p 1 ≤ 0)
    (hx₀ : r < sideSign 1 * (x₀ - centre g i))
    (hx₀' : sideSign 1 * (x₀ - centre g i) < halfWidth g - r)
    (b : StableStrTuple (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) 2 2 1
      (fun j : Fin 2 => (partObjIndex j.castSucc).len) 0)
    (hbI : b.1.1 = fun j : Fin 2 => halfIntervals _ (monotone_sideValues i 1) t hr j.castSucc)
    (hbG : b.1.2 0 = halfDiscGraph g lam t (sideSign 1) b.1.1)
    {w : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3).obj (1 : ℕ)).obj
      (op partObjIndex)) _⦋0⦌}
    (hw : SSet.π₀.mk (X := ((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3).obj (1 : ℕ)).obj
        (op partObjIndex))
        (Stabilise.stabiliseTuple (k := fun j => (partObjIndex j).len) Φ hΦ
          (StableStrTuple.frame (ContinuousMap.const (ExtSimplex 0) (φ q)) b)) = SSet.π₀.mk w)
    (hA : ∀ d, SSet.KanComplex ((Functor.uncurry.obj A).obj d))
    {z : ((A.obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋1⦌, (onePlace 1).obj ⦋1⦌)))) _⦋0⦌}
    (hdisc : SSet.π₀.mk (((A.obj (1 : ℕ)).map (eqToHom discIndex_place).op).app (op ⦋0⦌)
        ((((Functor.whiskerRight ι (truncation 2 1)).app (1 : ℕ)).app
          (op CobordismLow.Local.unitIndex)).app (op ⦋0⦌)
            ((coherentNat.evalAt (G := Functor.uncurry.obj (D ⋙ truncation 2 1)) discIndex
              orientedDisc).app (op ⦋0⦌) S.oriented))) = SSet.π₀.mk z) :
    SSet.π₀.mk (((A.obj (1 : ℕ)).map (eqToHom partObjIndex_place).op).app (op ⦋0⦌)
      ((symmMonoidalFun.evalAt A (op partObjIndex) w).app (op ⦋0⦌) Z)) = SSet.π₀.mk z :=
  π₀_mk_evalAt_side S hC hφ' hZ hφ hΦ v hv hfr q hd hr hrη hmid hmiddle hx₀ hx₀' b hbI hbG hw hA
    (fun b₀ hI₀ hG₀ => by
      obtain ⟨hgrid, habove⟩ := isHalfDiscGrid_birth hd hr hrη hmid hmiddle hx₀ hx₀'
      exact π₀_mk_frameAt_eq_orientedDisc hd b₀ (hI₀ ▸ hgrid) (hI₀ ▸ habove) hG₀) hdisc

end Space

end Handles.Tower

end FusionFieldTheory
