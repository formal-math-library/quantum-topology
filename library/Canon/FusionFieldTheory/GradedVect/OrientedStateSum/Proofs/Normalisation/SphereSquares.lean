/-
The stabilised theory of a selected fixed point at the halves of a sphere, as squares of the target.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.BirthHalf
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.DeathValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.DiscSplit
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SignReading

/-!
# The squares of the sides of a sphere

Stabilised to the plane, the theory of a selected fixed point of space has at every planar bordism,
up to a path, the value of the image of its oriented theory at the bordism with the signs of its
frames.  The value of this image at a disc is the square in the target of that disc.  So by
`exists_sphereHalves` the sides of the cut sphere have the squares of
`SelectedPointData.exists_disc_squares`.

## Main results

* `FusionFieldTheory.Normalisation.π₀_mk_evalAt_truncationPrecomp`: **the stabilised theory is
  oriented.**
* `FusionFieldTheory.Normalisation.π₀_mk_discValue_postcomp`: **its squares at the discs.**
-/

open Bundle CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open HigherCat.NUpleSimplicialSpace
open HigherCat.Bridge (onePlace)
open CobordismLow (mapPoint isAdmissible_mapPoint strToFieldBord)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord fieldBordMap)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Extension (Signs)
open FusionFieldTheory.RotationSphere (discIndex)
open FusionFieldTheory.TwoDim (pointDiagram)

noncomputable section

namespace FusionFieldTheory.Normalisation

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A)

/-- The image in the truncated target of an oriented theory. -/
abbrev orientedImage
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌) :
    (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (A ⋙ truncation 2 1))) _⦋0⦌ :=
  (coherentNat.postcomp _ (Functor.uncurry.map (Functor.whiskerRight ι (truncation 2 1)))).app
    (op ⦋0⦌) W

/-- **The squares at the discs.** The value at a disc of the image of an oriented theory is, in
the target, the square of every point in the component of the image of its value there. -/
theorem π₀_mk_discValue_postcomp
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌)
    (q : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌)
    {z : ((A.obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋1⦌, (onePlace 1).obj ⦋1⦌)))) _⦋0⦌}
    (hz : SSet.π₀.mk (((A.obj (1 : ℕ)).map (eqToHom discIndex_place).op).app (op ⦋0⦌)
        ((((Functor.whiskerRight ι (truncation 2 1)).app (1 : ℕ)).app
          (op CobordismLow.Local.unitIndex)).app (op ⦋0⦌)
            ((coherentNat.evalAt (G := Functor.uncurry.obj (D ⋙ truncation 2 1)) discIndex q).app
              (op ⦋0⦌) W))) = SSet.π₀.mk z)
    (h : (appendZeroFunctor 2 1).obj (cellIndex 1 1) =
      (consFunctor 2).obj (⦋1⦌, (onePlace 1).obj ⦋1⦌)) :
    SSet.π₀.mk (X := (A.obj (1 : ℕ)).obj (op ((appendZeroFunctor 2 1).obj (cellIndex 1 1))))
        (Handles.discValue (orientedImage ι W) q) =
      SSet.π₀.mk (((A.obj (1 : ℕ)).map (eqToHom h).op).app (op ⦋0⦌) z) := by
  refine Eq.trans (congrArg SSet.π₀.mk ?_) ((SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).map (eqToHom h).op)) hz).trans (SSet.mapπ₀_mk _ _)))
  refine Eq.trans ?_ (map_discSquare ι _ h).symm
  let ν := Functor.uncurry.map (Functor.whiskerRight ι (truncation 2 1))
  refine (congrArg (((Functor.uncurry.obj (A ⋙ truncation 2 1)).map
    (eqToHom Extension.cubeCell_eq_cell)).app (op ⦋0⦌)) (congrArg (fun t => t.app (op ⦋0⦌) W)
      (coherentNat.postcomp_evalAt (F := fieldBord (structureClassType 2 (Signs 2))) ν discIndex
        q))).trans ?_
  exact (congrArg (fun t => t.app (op ⦋0⦌)
    ((coherentNat.evalAt (G := Functor.uncurry.obj (D ⋙ truncation 2 1)) discIndex q).app (op ⦋0⦌)
      W)) (ν.naturality (eqToHom Extension.cubeCell_eq_cell))).symm

variable {X' Q' : Type} [TopologicalSpace X'] [TopologicalSpace Q']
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

/-- **The stabilised theory is oriented.** Stabilised to the plane, the theory of a selected fixed
point of space has, up to paths, the values of the image of its oriented theory at the bordisms
with the signs of their frames. -/
theorem π₀_mk_evalAt_truncationPrecomp
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
    {pt : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
    {T : fieldBord (frameType 2 2) ⟶ model (D ⋙ truncation 2 1)}
    {hT : (RotationSphere.restrictFields _).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj _)).inv.app (op ⦋0⦌) (Canon.mapSpace.ofHom T)) =
      (RotationSphere.forgetColourTheory _).app (op ⦋0⦌) u}
    {x : (A.obj (1 : ℕ)).Obj} (S : SelectedFixedPoint ι u pt T hT x)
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
    (hΦ : Stabilise.IsStabilisingIso Φ) (v : C(Q, Q'))
    (hv : ∀ (a : Matrix.rotationGroup 2) q, v (a • q) = Stabilisation.rotationHom 2 a • v q)
    (hfr : ∀ q, Stabilise.IsStabilisedFrame Φ (φ q) (φ' (v q)))
    (c : C(OrthonormalFrameB 2 E, Signs 2))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin 2) ℝ) b, c (g • b) = g • c b)
    (hcq : ∀ q, c (φ q) = QuotientGroup.mk 1)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) (p : (((planar E).obj (1 : ℕ)).obj K) _⦋0⦌) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1) K p).app (op ⦋0⦌)
        ((Stabilise.truncationPrecomp (Stabilise.stabiliseTruncated 2 2 Φ hΦ) A).app (op ⦋0⦌) Z)) =
      SSet.π₀.mk ((coherentNat.evalAt (((1 : ℕ), K) : SegalGamma × _)
        (((strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).app
          (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌) p)).app (op ⦋0⦌)
            (orientedImage ι S.oriented)) := by
  let Ψ := fst _ (CategoryTheory.Prod.snd SegalGamma (Fin 2 → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} 2).obj (zeroIndex 2)) ≫ strToFieldBord E ≫
    fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)
  let ν := Functor.whiskerRight ι (truncation 2 1)
  let d : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ := ((1 : ℕ), K)
  let σ := ((strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).app
    d).app (op ⦋0⦌) p
  let V := symmMonoidalFun.evalAt (A ⋙ truncation 2 1) K p
  refine (Bridge.π₀_mk_app_eq V (Stabilise.π₀_mk_truncationPrecomp_signPullback ι S hA hφ' hZ hφ
    hΦ v hv hfr c hc hcq).symm).trans ?_
  have hval : ∀ W, V.app (op ⦋0⦌) (symmMonoidalFun.postcompObj ν
      ((coherentNat.precomp Ψ _).app (op ⦋0⦌) W)) =
      ((ν.app (1 : ℕ)).app K).app (op ⦋0⦌)
        ((coherentNat.evalAt (G := Functor.uncurry.obj (D ⋙ truncation 2 1)) d σ).app
          (op ⦋0⦌) W) := fun W => by
    refine (congrArg (fun t => t.app (op ⦋0⦌) ((coherentNat.precomp Ψ _).app (op ⦋0⦌) W))
      (coherentNat.postcomp_evalAt (Functor.uncurry.map ν) d _)).trans ?_
    exact congrArg (((ν.app (1 : ℕ)).app K).app (op ⦋0⦌))
      (congrArg (fun t => t.app (op ⦋0⦌) W) (coherentNat.precomp_evalAt Ψ d _))
  refine ((congrArg SSet.π₀.mk (hval S.moved)).trans ?_).trans (congrArg SSet.π₀.mk
    (congrArg (fun t => t.app (op ⦋0⦌) S.oriented) (coherentNat.postcomp_evalAt
      (Functor.uncurry.map ν) d σ)).symm)
  exact Bridge.π₀_mk_app_eq (coherentNat.evalAt d σ ≫ (Functor.uncurry.map ν).app d) S.moved_class

end FusionFieldTheory.Normalisation
