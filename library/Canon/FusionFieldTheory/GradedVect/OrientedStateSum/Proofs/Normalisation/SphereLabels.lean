/-
The halves of the sphere of one colour at a selected point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SelectedHalves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereHalves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereNaturalVector
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.OrientedPullback

/-!
# The labels of the halves of the sphere of one colour

The sphere of the plane painted with one colour is the long face of a cell of length two.  At its
short faces a theory on coloured surfaces of a family of fixed points has the values of one
oriented theory at the two discs, and the stabilised theory of space of a selected fixed point
has, without the colours, the squares of two functors with only scalar transformations.

The bordisms of the plane are indexed by `0 + 2` directions and the theories of fixed points by
`2`; theories are read on either index through `planarTheory`, for any target.

## Main definitions and results

* `FusionFieldTheory.planarTheory`: a theory of coloured surfaces, read among lines.
* `FusionFieldTheory.SelectedPointData.exists_sphereLabels`: **the halves of the sphere.**
-/

open Bundle Module Set CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherBord
open HigherCat hiding cellIndex pairIndex mapSpace pinned
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat TensorCat.FinBimodCat
open Canon.Bordism (structureClassType frameType)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open TensorCat.FinTensorCat (vect)
open scoped Manifold ContDiff MonoidalCategory CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory

open FusionFieldTheory.TwoDim (fromFieldModel planeInclusion emptyPlane planeRegular pointDiagram
  planeRotations)
open CosliceTwo (lineLevel)

/-- A theory of coloured surfaces read on the indices of lines. -/
def planarTheory {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    {B : Type} [TopologicalSpace B] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 2)
      C).Obj) :
    (symmMonoidalFun (colouredPlanar E B) C).Obj :=
  T

/-- Components of theories under maps of targets do not see the index. -/
theorem π₀_mk_postcompObj_planarTheory {X : Type} [TopologicalSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    {B : Type} [TopologicalSpace B] {C C' M : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (Ψ : C ⟶ M) (μ : C' ⟶ M)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 2) C).Obj)
    (Y : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 2) C').Obj)
    (h : SSet.π₀.mk (X := (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
        (colourBundle B E) 2 2) M).core) (symmMonoidalFun.postcompObj Ψ T) =
      SSet.π₀.mk (symmMonoidalFun.postcompObj μ Y)) :
    SSet.π₀.mk (X := (symmMonoidalFun (colouredPlanar E B) M).core)
        (symmMonoidalFun.postcompObj Ψ (planarTheory T)) =
      SSet.π₀.mk (symmMonoidalFun.postcompObj μ (planarTheory Y)) :=
  h

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {P : TCPresentation k A}
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hD₃ : IsSymmetricMonoidalComplete D} {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {gc : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {ptc : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  {ω₀ : groupCohomology.mulCocycles₃ G kˣ} {Eb : FinTensorCat.{0, 0, 1} k}
  {Tp : FinTensorCat.Product (VecG.finTensorCat k ω₀) (VecG.finTensorCat k ω₀).mop Eb}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {la lb : LabelBicat (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : la ⟶ lb} {f₂ : lb ⟶ la}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {cb : FinBimodCat k (vect k) Eb} {x₀ : (A.obj (1 : ℕ)).Obj}
  (Sd : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u gc ptc ω₀ Tp pp L h₁ h₂ cb)
  (Fp : SelectedFixedPoint ι u ptc Sd.plane Sd.plane_restrict x₀)
  (hA : IsSymmetricMonoidalComplete A) (hdD : HasDuals D)
  (hcut : planeInclusion ≫ gc =
    Functor.whiskerLeft forgetLast TwoDim.planeSlice ≫ RotationSphere.forgetColour ≫ strictHom u)
  (hempty : emptyPlane.ι ≫ gc = HigherCat.toPoint emptyPlane.toDiagram ≫ ptc)
  {X' Q' : Type} [TopologicalSpace X'] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q'] [ContinuousSMul (Matrix.rotationGroup 3) Q']
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr' : Q' → X'} {φ' : Q' → (orthonormalFrameBundle 3 E').TotalSpace}
  (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
    Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
  {Zs : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3) A).Obj}
  (hZs : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
    PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 3) E' hφ' Zs
      ((targetFixedPoints ι).app (op ⦋0⦌) Fp.spatial))
  {X Q : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [ContinuousSMul (Matrix.rotationGroup 2) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle 2 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
    Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
  {Ξ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  (hΞ : Stabilise.IsStabilisingIso Ξ) (v : C(Q, Q'))
  (hv : ∀ (a : Matrix.rotationGroup 2) q, v (a • q) = Stabilisation.rotationHom 2 a • v q)
  (hfr : ∀ q, Stabilise.IsStabilisedFrame Ξ (φ q) (φ' (v q)))
  {B : Type} [TopologicalSpace B] (W₀ : FiniteGauge.PrincipalBundleB G B)
  (hne : Nonempty W₀.TotalSpace)
  (hW₀ : ∀ (i : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi i W₀.TotalSpace w))

include hA hcut hempty hZs hv hfr in
/-- **The halves of the sphere of one colour at a selected point.** The sphere of the plane, with
frames positive for the pair, painted is the long face of a painted cell of length two; a theory
of a family of fixed points has at the short faces the values at the two discs of one oriented
theory with the framed theory of the family, and the stabilised theory the squares of two
functors with only scalar transformations. -/
theorem SelectedPointData.exists_sphereLabels {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hCc : IsSymmetricMonoidalComplete C) :
    letI := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W₀
    letI := CobordismGeneral.StructureGroup.pullbackAction
      (isPrincipalBundle_prodMap B hφ.1 W₀ fun _ _ _ _ => rfl) ColourBase.toProd
    haveI := (isClassifyingReduction_colourFrame B hφ W₀ hne hW₀).1.continuousSMul
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
    ∀ (H : nerve (SingleObj G) ⟶ homotopyFixedPoints planeRotations
        (symmMonoidalFun (PBordFrGamma 2 2) C).core)
      (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 2)
        C).Obj),
      PBordStrGamma.IsTheoryOfFixedPoint
          ((Matrix.rotationGroup.inclusion 2).comp (ContinuousMonoidHom.fst _ G))
          (colourBundle B E) (isClassifyingReduction_colourFrame B hφ W₀ hne hW₀) T
          (colouredFixedPoint H) →
    ∀ (s₀ : (nerve (SingleObj G)) _⦋0⦌)
      (ψ : (coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C)) _⦋0⦌),
      (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) (H.app (op ⦋0⦌) s₀) =
          (fromFieldModel C).app (op ⦋0⦌) ψ →
    ∀ b : B, ∃ (σ : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (n := 0) (zeroIndex 0)))) _⦋0⦌)
      (g₀ : (BordismB.ClosedOrientedManifold.sphere 2).carrier → X)
      (A₀ : ∀ x, ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g₀ x)),
      (∀ x i, (σ.1.1 i).b 0 (ExtSimplex.vertex 0) < (Normalisation.sphereEmbedding x).2 i ∧
        (Normalisation.sphereEmbedding x).2 i < (σ.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (σ.1.2 0) = range (fun x =>
        Total.toInf ((Normalisation.sphereEmbedding x).1, (Normalisation.sphereEmbedding x).2,
          ExtSimplex.vertex (0 : Fin 1))) ∧
      Continuous g₀ ∧
      Continuous (fun z : (BordismB.ClosedOrientedManifold.sphere 2).carrier ×
          ((Fin 2 → ℝ) × (Fin 2 → ℝ)) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g₀ z.1) (A₀ z.1 z.2)) ∧
      (∀ x (w : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
        w.orientation = (BordismB.ClosedOrientedManifold.sphere 2).orientation.toFun x →
        ∃ z : PositiveFrame φ, ∀ i, (⟨g₀ x, A₀ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
          Normalisation.sphereEmbedding x (w (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨z.proj, z.vec i⟩) ∧
      (∀ x w, ((Total.toInf ((Normalisation.sphereEmbedding x).1,
          (Normalisation.sphereEmbedding x).2, ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd 2 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
            Normalisation.sphereEmbedding x w)),
        (⟨g₀ x, A₀ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
          Normalisation.sphereEmbedding x w)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ σ.1.2 0) ∧
      ∃ (q₀ : (CosliceTwo.lengthCells (planar E) ⦋2⦌) _⦋0⦌)
        (W : (coherentNat (fieldBord (structureClassType 2 (Extension.Signs 2)))
          (Functor.uncurry.obj C)) _⦋0⦌)
        (_ : closedCells.HasUnitFaces 1 (n := 1) (colouredPlanar E B) (lineLevel ⦋2⦌)
          (Stabilise.paint b q₀))
        (Qd : FinBimodCat k (vect k) (vect k)) (_ : IsSemisimple Qd.carrier)
        (sd : regular (vect k) ⟶ Qd) (td : Qd ⟶ regular (vect k)),
        (∀ x : sd ⟶ sd, ∃ a : k, x = a • 𝟙 sd) ∧ (∀ x : td ⟶ td, ∃ a : k, x = a • 𝟙 td) ∧
        (((colouredPlanar E B).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1)
          (CosliceTwo.lineHom (SimplexCategory.δ (1 : Fin 3)))).op).app (op ⦋0⦌)
            (Stabilise.paint b q₀) = Stabilise.paint b σ ∧
        SSet.π₀.mk ((fromFieldModel C).app (op ⦋0⦌) ((coherentNat.precomp
            (Extension.frameAt (QuotientGroup.mk 1 : Extension.Signs 2)) _).app (op ⦋0⦌) W)) =
          SSet.π₀.mk ((fromFieldModel C).app (op ⦋0⦌) ψ) ∧
        (Normalisation.HasDiscValue (planarTheory T) ((((colouredPlanar E B).obj (1 : ℕ)).map
            (loopIndexMap 1 (n := 1)
              (CosliceTwo.lineHom (SimplexCategory.δ (2 : Fin 3)))).op).app (op ⦋0⦌)
                (Stabilise.paint b q₀)) W) ∧
        (Normalisation.HasReversedValue (planarTheory T) ((((colouredPlanar E B).obj (1 : ℕ)).map
            (loopIndexMap 1 (n := 1)
              (CosliceTwo.lineHom (SimplexCategory.δ (0 : Fin 3)))).op).app (op ⦋0⦌)
                (Stabilise.paint b q₀)) W) ∧
        SSet.π₀.mk (((Dualizable.placeInv ((A ⋙ truncation 2 1).obj (1 : ℕ)) (op ⦋1⦌)).app
              (op ⦋1⦌)).app (op ⦋0⦌)
            ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
              (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
                ((((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1)
                  (CosliceTwo.lineHom (SimplexCategory.δ (2 : Fin 3)))).op).app (op ⦋0⦌) q₀)).app
              (op ⦋0⦌) ((Stabilise.truncationPrecomp (Stabilise.stabiliseTruncated 2 2 Ξ hΞ) A).app
                (op ⦋0⦌) Zs))) = SSet.π₀.mk (Handles.labelSquare P sd) ∧
        SSet.π₀.mk (((Dualizable.placeInv ((A ⋙ truncation 2 1).obj (1 : ℕ)) (op ⦋1⦌)).app
              (op ⦋1⦌)).app (op ⦋0⦌)
            ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
              (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
                ((((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1)
                  (CosliceTwo.lineHom (SimplexCategory.δ (0 : Fin 3)))).op).app (op ⦋0⦌) q₀)).app
              (op ⦋0⦌) ((Stabilise.truncationPrecomp (Stabilise.stabiliseTruncated 2 2 Ξ hΞ) A).app
                (op ⦋0⦌) Zs))) = SSet.π₀.mk (Handles.labelSquare P td) := by
  intro H T hT s₀ ψ hψ b
  obtain ⟨σ, g₀, A₀, hI, hsupp, hg₀, hA₀, hpos, hmem, W, q, hq, hqb, hdisc, hrev, hWH, q₀, rfl,
    hplanar⟩ := Normalisation.exists_sphereHalves hCc hφ W₀ hne hW₀ b H (planarTheory T) hT
  obtain ⟨cs, hcs, hcsq⟩ := Stabilise.exists_signClasses hφ
  obtain ⟨Qd, sd, td, hQd, hs, ht, hsd, htd⟩ := Sd.exists_labelSquares hA hcut hempty Fp
  have hA₂' := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hA
  obtain ⟨hp₂, hp₀⟩ := hplanar (A₁ := A ⋙ truncation 2 1) (fun d => (hA₂'.2 d.1).2.1 d.2.unop)
    ((Stabilise.truncationPrecomp (Stabilise.stabiliseTruncated 2 2 Ξ hΞ) A).app (op ⦋0⦌) Zs)
    (Normalisation.orientedImage ι Fp.oriented) cs hcs hcsq
    (fun K x => Normalisation.π₀_mk_evalAt_truncationPrecomp ι Fp hA hφ' hZs hφ hΞ v hv hfr cs
      hcs hcsq K x)
  exact ⟨σ, g₀, A₀, hI, hsupp, hg₀, hA₀, hpos, hmem, q₀, W, hq, Qd, hQd, sd, td, hs, ht, hqb,
    (hWH s₀).trans (congrArg SSet.π₀.mk hψ), hdisc, hrev, hp₂.trans hsd, hp₀.trans htd⟩

end FusionFieldTheory
