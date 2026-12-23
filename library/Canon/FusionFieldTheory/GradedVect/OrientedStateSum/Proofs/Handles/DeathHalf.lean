/-
The value of the stabilised theory at the death half of a cut upper half.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.BirthHalf
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.DeathSquare

/-!
# The value at the death half

The death side of a cut upper half is the stabilised framed half disc before the middle, which
oriented by its frames is the reflected disc.  So a theory of a selected fixed point of space has
there, up to a path, the value of the oriented theory of the fixed point at the reflected disc, in
the target: with `exists_disc_squares`, the square of a label right adjoint to that of the disc.

## Main results

* `FusionFieldTheory.Handles.Tower.π₀_mk_evalAt_deathSide`: **the value at the death side.**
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

namespace Handles.Tower

variable {g : ℕ} {lam : Fin g → ℝ} {i : Fin g} {t x₀ y₀ η r : ℝ}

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

/-- **The value at the death side.** A theory of a selected fixed point of space has, at a vertex
joined to the stabilised death half disc, a value in each component which contains the image of
the value of the oriented theory of the fixed point at the reflected disc. -/
theorem π₀_mk_evalAt_deathSide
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
    (hd : IsHalfDisc g lam i t (sideSign 0) x₀ y₀ η) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrη : r ≤ η)
    (hmid : ∀ p, height g lam p = t → |p 0 - centre g i| ≤ halfWidth g + r → r < |p 1|)
    (hmiddle : ∀ p, height g lam p = t → |p 0 - centre g i| ≤ r → p 1 ≤ 0)
    (hx₀ : r < sideSign 0 * (x₀ - centre g i))
    (hx₀' : sideSign 0 * (x₀ - centre g i) < halfWidth g - r)
    (b : StableStrTuple (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) 2 2 1
      (fun j : Fin 2 => (partObjIndex j.castSucc).len) 0)
    (hbI : b.1.1 = fun j : Fin 2 => halfIntervals _ (monotone_sideValues i 0) t hr j.castSucc)
    (hbG : b.1.2 0 = halfDiscGraph g lam t (sideSign 0) b.1.1)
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
              reversedDisc).app (op ⦋0⦌) S.oriented))) = SSet.π₀.mk z) :
    SSet.π₀.mk (((A.obj (1 : ℕ)).map (eqToHom partObjIndex_place).op).app (op ⦋0⦌)
      ((symmMonoidalFun.evalAt A (op partObjIndex) w).app (op ⦋0⦌) Z)) = SSet.π₀.mk z :=
  π₀_mk_evalAt_side S hC hφ' hZ hφ hΦ v hv hfr q hd hr hrη hmid hmiddle hx₀ hx₀' b hbI hbG hw hA
    (fun b₀ hI₀ hG₀ => by
      obtain ⟨hgrid, habove⟩ := isHalfDiscGrid_death hd hr hr1 hrη hmid hmiddle hx₀ hx₀'
      exact π₀_mk_frameAt_eq_reversedDisc hd b₀ (hI₀ ▸ hgrid) (hI₀ ▸ habove) hG₀) hdisc

end Handles.Tower

end FusionFieldTheory
