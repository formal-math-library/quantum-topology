/-
The theory with colours over the stabilised theory of a selected fixed point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.TheoryPath
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.ColouredPair

/-!
# The theory with colours over the stabilised theory

A family over the nerve of a group of fixed points of the plane with a homotopy from its image,
in a target under the truncation of the middle target, to a constant one in the component of the
fixed theory of the selected cap gives a theory on surfaces with colours. When that change of
target extends to the truncation of the target, the homotopy gives a path from the image of the
theory with colours to that of the stabilised theory of the selected fixed point of space: at a
point of the coloured frames whose frame without colour does not see the colours, it is the fixed
points with colours of the homotopy, closed by an edge pulled back from one without colours.

## Main results

* `FusionFieldTheory.Stabilise.exists_colouredTheory_selected`: **the theory with colours and
  its path.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism Bundle
open HigherCat hiding cellIndex mapSpace
open CobordismLow (Opens.fieldBord)
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.TwoDim (pointDiagram planeRotations constantFibreModObj fixedTheories)
open FusionFieldTheory.RotationSphere (smoothTheory restrictFields forgetColourTheory)

noncomputable section

namespace FusionFieldTheory.Stabilise

/-- Images of homotopy fixed points along a composite of maps of targets. -/
theorem postcompFixedPoints_comp {n : ℕ} {A B C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (χ : Γ →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (f : A ⟶ B) (g : B ⟶ C) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B χ
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    postcompFixedPoints χ (f ≫ g) = postcompFixedPoints χ f ≫ postcompFixedPoints χ g := by
  ext k a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext e
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  exact (congrArg (_ ≫ ·) (congrArg (fun t => t.app σ.right)
    (Functor.uncurry.map_comp f g))).trans (Category.assoc _ _ _).symm

/-- The pullback along the projection forgetting colours of the image of a fixed point of the
rotations is the image of its pullback. -/
theorem postcompFixedPoints_fixedPointsAlong_fst {n : ℕ}
    {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (ν : A ⟶ B)
    (b : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌) :
    let χ := (Matrix.rotationGroup.inclusion n).comp (ContinuousMonoidHom.fst _ G)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B (Matrix.rotationGroup.inclusion n)
    letI := extSing.compHom (ContinuousMonoidHom.fst (Matrix.rotationGroup n) G)
      (symmMonoidalFun (PBordFrGamma n n) A).core
    letI := extSing.compHom (ContinuousMonoidHom.fst (Matrix.rotationGroup n) G)
      (symmMonoidalFun (PBordFrGamma n n) B).core
    (postcompFixedPoints χ ν).app (op ⦋0⦌)
      ((fixedPointsAlong (extSing.map ((ContinuousMonoidHom.fst (Matrix.rotationGroup n) G) :
          C(Matrix.rotationGroup n × G, Matrix.rotationGroup n)))
        (𝟙 (symmMonoidalFun (PBordFrGamma n n) A).core) (fun _ _ _ => rfl)).app (op ⦋0⦌) b) =
      (fixedPointsAlong (extSing.map ((ContinuousMonoidHom.fst (Matrix.rotationGroup n) G) :
          C(Matrix.rotationGroup n × G, Matrix.rotationGroup n)))
        (𝟙 (symmMonoidalFun (PBordFrGamma n n) B).core) (fun _ _ _ => rfl)).app (op ⦋0⦌)
          ((postcompFixedPoints (Matrix.rotationGroup.inclusion n) ν).app (op ⦋0⦌) b) :=
  Subtype.ext (Functor.HomObj.ext (funext fun _ => funext fun _ => by ext; rfl))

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
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle 2 E).TotalSpace}
  {G B : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  [TopologicalSpace B] [T2Space B] [Topology.CWComplex (Set.univ : Set B)]

-- the conclusion is stated at the pullback actions of the colours
set_option maxHeartbeats 800000 in
/-- **The theory with colours over the stabilised theory.** A family of fixed points of the plane
over the nerve of `G` with a homotopy from its image along `Ψ` to a constant one in the component
of the fixed theory of the selected cap along a change of target `κ` has a theory on surfaces
with colours. When `κ` extends to a change `μ` of the target, there is a path from the image of
this theory to that of the stabilisation of the theory of the selected fixed point of space,
along the homotopy and an edge without colours. -/
theorem exists_colouredTheory_selected
    {u : (coherentNat (forgetLast ⋙ Opens.fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    {pt : pointDiagram ⟶ model (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    {t : Opens.fieldBord (frameType 2 2) ⟶ model (D ⋙ NUpleSimplicialSpace.truncation 2 1)}
    {ht : (restrictFields _).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj _)).inv.app (op ⦋0⦌) (Canon.mapSpace.ofHom t)) =
      (forgetColourTheory _).app (op ⦋0⦌) u}
    {x : (A.obj (1 : ℕ)).Obj} (S : SelectedFixedPoint ι u pt t ht x)
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3) A).Obj}
    (hZ : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
      PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 3) E' hφ' Z
        ((targetFixedPoints ι).app (op ⦋0⦌) S.spatial))
    [ContinuousSMul (Matrix.rotationGroup 2) Q]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
    (hΦ : IsStabilisingIso Φ) (v : C(Q, Q'))
    (hv : ∀ (g : Matrix.rotationGroup 2) q, v (g • q) = Stabilisation.rotationHom 2 g • v q)
    (hfr : ∀ q, IsStabilisedFrame Φ (φ q) (φ' (v q)))
    (W : FiniteGauge.PrincipalBundleB G B) (hne : Nonempty W.TotalSpace)
    (hW : ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w))
    {L C' A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hL : IsSymmetricMonoidalComplete L)
    (hA' : IsSymmetricMonoidalComplete A')
    (κ : D ⋙ NUpleSimplicialSpace.truncation 2 1 ⟶ C') (ν : C' ⟶ A')
    (μ : A ⋙ NUpleSimplicialSpace.truncation 2 1 ⟶ A')
    (hμ : κ ≫ ν = Functor.whiskerRight ι (NUpleSimplicialSpace.truncation 2 1) ≫ μ)
    (Ψ : L ⟶ C')
    (H : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 L (Matrix.rotationGroup.inclusion 2)
      nerve (SingleObj G) ⟶ homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (symmMonoidalFun (PBordFrGamma 2 2) L).core)
    (b₀ :
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C' (Matrix.rotationGroup.inclusion 2)
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (symmMonoidalFun (PBordFrGamma 2 2) C').core) _⦋0⦌)
    (hb₀ :
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C' (Matrix.rotationGroup.inclusion 2)
      letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1)
        ((smoothTheory _).app (op ⦋0⦌) u)
      SSet.π₀.mk b₀ = SSet.π₀.mk
        ((postcompFixedPoints (Matrix.rotationGroup.inclusion 2) κ).app (op ⦋0⦌)
          ((fixedTheories _ ((smoothTheory _).app (op ⦋0⦌) u)).app (op ⦋0⦌) S.plane)))
    (K : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 L (Matrix.rotationGroup.inclusion 2)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C' (Matrix.rotationGroup.inclusion 2)
      SSet.Homotopy (H ≫ postcompFixedPoints (Matrix.rotationGroup.inclusion 2) Ψ)
        (SSet.const b₀)) :
    letI := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W
    letI := CobordismGeneral.StructureGroup.pullbackAction
      (isPrincipalBundle_prodMap B hφ.1 W fun _ _ _ _ => rfl) ColourBase.toProd
    haveI := (isClassifyingReduction_colourFrame B hφ W hne hW).1.continuousSMul
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 L (Matrix.rotationGroup.inclusion 2)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C' (Matrix.rotationGroup.inclusion 2)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A' (Matrix.rotationGroup.inclusion 2)
    letI := extSing.compHom (ContinuousMonoidHom.fst (Matrix.rotationGroup 2) G)
      (symmMonoidalFun (PBordFrGamma 2 2) A').core
    ∃ T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 2) L).Obj,
      PBordStrGamma.IsTheoryOfFixedPoint
        ((Matrix.rotationGroup.inclusion 2).comp (ContinuousMonoidHom.fst _ G)) (colourBundle B E)
        (isClassifyingReduction_colourFrame B hφ W hne hW) T (colouredFixedPoint H) ∧
      ∃ w w₀, IsColourPoint (pr := pr) W w w₀ ∧
      ∃ (e : SSet.Edge
          ((Colour.theoryPoint (Matrix.rotationGroup.inclusion 2) E hφ A' w₀).app (op ⦋0⦌)
            (symmMonoidalFun.postcompObj μ
              ((truncationPrecomp (stabiliseTruncated 2 2 Φ hΦ) A).app (op ⦋0⦌) Z)))
          ((postcompFixedPoints (Matrix.rotationGroup.inclusion 2) ν).app (op ⦋0⦌) b₀))
        (P : SSet.Edge (X := (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
            (colourBundle B E) 2 2) A').core)
          (symmMonoidalFun.postcompObj (Ψ ≫ ν) T)
          (symmMonoidalFun.postcompObj μ
            ((truncationPrecomp (stabiliseTruncated 2 2 (colourStabilisation B Φ)
              (isStabilisingIso_colourStabilisation B hΦ)) A).app (op ⦋0⦌) Z))),
        Colour.IsPathAlong (Ψ ≫ ν) (colourBundle B E)
          (isClassifyingReduction_colourFrame B hφ W hne hW) w H
          (K.h ≫ postcompFixedPoints (Matrix.rotationGroup.inclusion 2) ν)
          ((fixedPointsAlong (extSing.map ((ContinuousMonoidHom.fst (Matrix.rotationGroup 2) G) :
              C(Matrix.rotationGroup 2 × G, Matrix.rotationGroup 2)))
            (𝟙 (symmMonoidalFun (PBordFrGamma 2 2) A').core) (fun _ _ _ => rfl)).app (op ⦋1⦌)
              e.edge) P := by
  let _ := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W
  let _ := CobordismGeneral.StructureGroup.pullbackAction
    (isPrincipalBundle_prodMap B hφ.1 W fun _ _ _ _ => rfl)
    (ColourBase.toProd : C(ColourBase X B, X × B))
  have hcol := isClassifyingReduction_colourFrame B hφ W hne hW
  have := hcol.1.continuousSMul
  let _ := ColourBase.cwComplex (X := X) (B := B)
  let A₂ := A ⋙ NUpleSimplicialSpace.truncation 2 1
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2
    (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A₂ (Matrix.rotationGroup.inclusion 2)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 L (Matrix.rotationGroup.inclusion 2)
  let _ := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1)
    ((smoothTheory _).app (op ⦋0⦌) u)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C' (Matrix.rotationGroup.inclusion 2)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A' (Matrix.rotationGroup.inclusion 2)
  let _ := extSing.compHom (ContinuousMonoidHom.fst (Matrix.rotationGroup 2) G)
    (symmMonoidalFun (PBordFrGamma 2 2) A').core
  let _ := extSing.compHom (ContinuousMonoidHom.fst (Matrix.rotationGroup 2) G)
    (symmMonoidalFun (PBordFrGamma 2 2) A₂).core
  let p := (fixedTheories _ ((smoothTheory _).app (op ⦋0⦌) u)).app (op ⦋0⦌) S.plane
  let Pμ := postcompFixedPoints (Matrix.rotationGroup.inclusion 2) μ
  let Pν := postcompFixedPoints (Matrix.rotationGroup.inclusion 2) ν
  let χ := (Matrix.rotationGroup.inclusion 2).comp (ContinuousMonoidHom.fst _ G)
  let Z₀ := (truncationPrecomp (stabiliseTruncated 2 2 Φ hΦ) A).app (op ⦋0⦌) Z
  obtain ⟨w₀, hw₀⟩ := exists_point_stabilised_selected ι S hφ' hZ hφ hΦ v hv hfr
  obtain ⟨w, hw⟩ := exists_colourPoint hφ W hne hW w₀
  have hκ : Pν.app (op ⦋0⦌)
      ((postcompFixedPoints (Matrix.rotationGroup.inclusion 2) κ).app (op ⦋0⦌) p) =
      Pμ.app (op ⦋0⦌) ((postcompFixedPoints (Matrix.rotationGroup.inclusion 2)
        (Functor.whiskerRight ι (NUpleSimplicialSpace.truncation 2 1))).app (op ⦋0⦌) p) :=
    congrArg (fun t => t.app (op ⦋0⦌) p)
      ((postcompFixedPoints_comp _ κ ν).symm.trans
        ((congrArg (postcompFixedPoints (Matrix.rotationGroup.inclusion 2)) hμ).trans
          (postcompFixedPoints_comp _ _ μ)))
  have he : SSet.π₀.mk ((Colour.theoryPoint (Matrix.rotationGroup.inclusion 2) E hφ A' w₀).app
      (op ⦋0⦌) (symmMonoidalFun.postcompObj μ Z₀)) = SSet.π₀.mk (Pν.app (op ⦋0⦌) b₀) :=
    (congrArg SSet.π₀.mk (Colour.theoryPoint_postcompObj _ E hφ w₀ μ Z₀)).trans
      (((SSet.mapπ₀_mk Pμ _).symm.trans ((congrArg (SSet.mapπ₀ Pμ) hw₀).trans
        (SSet.mapπ₀_mk Pμ _))).trans ((congrArg SSet.π₀.mk hκ.symm).trans
          ((SSet.mapπ₀_mk Pν _).symm.trans ((congrArg (SSet.mapπ₀ Pν) hb₀.symm).trans
            (SSet.mapπ₀_mk Pν _)))))
  have := CobordismGeneral.kanComplex_symmMonoidalFun_core (PBordFrGamma 2 2) hA'
  have : SSet.KanComplex (homotopyFixedPoints
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
      (symmMonoidalFun (PBordFrGamma 2 2) A').core) :=
    kanComplex_equivariantHom_of_free fun _ p => smulApp_universalSpace_injective _ p
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ he
  let Fst := fixedPointsAlong (extSing.map ((ContinuousMonoidHom.fst (Matrix.rotationGroup 2) G) :
      C(Matrix.rotationGroup 2 × G, Matrix.rotationGroup 2)))
    (𝟙 (symmMonoidalFun (PBordFrGamma 2 2) A').core) (fun _ _ _ => rfl)
  let e' : SSet.Edge _ _ := SSet.Edge.mk (e.map Fst).edge
    (x₀ := (Colour.theoryPoint χ (colourBundle B E) hcol A' w).app (op ⦋0⦌)
      (symmMonoidalFun.postcompObj μ ((truncationPrecomp (stabiliseTruncated 2 2
        (colourStabilisation B Φ) (isStabilisingIso_colourStabilisation B hΦ)) A).app (op ⦋0⦌) Z)))
    (x₁ := colouredFixedPoint (SSet.ι₁ ≫ K.h ≫ Pν))
    ((e.map Fst).src_eq.trans ((congrArg (Fst.app (op ⦋0⦌))
        (Colour.theoryPoint_postcompObj _ E hφ w₀ μ Z₀)).trans
      ((postcompFixedPoints_fixedPointsAlong_fst G μ _).symm.trans
        ((congrArg ((postcompFixedPoints χ μ).app (op ⦋0⦌))
          (theoryPoint_colourStabilisation hφ W hne hW hΦ ⟨fun q => φ' (v q),
            hφ'.2.2.1.comp v.continuous⟩ hfr Z w w₀ hw).symm).trans
          (Colour.theoryPoint_postcompObj χ _ hcol w μ _).symm))))
    ((e.map Fst).tgt_eq.trans ((Colour.colouredFixedPoint_const _).symm.trans
      (congrArg (fun f => colouredFixedPoint f)
        ((SSet.const_comp _ Pν).symm.trans ((congrArg (· ≫ Pν) K.h₁.symm).trans
          (Category.assoc _ _ _))))))
  obtain ⟨T, hT, P, hP⟩ := Colour.exists_colouredTheory_path (Ψ ≫ ν) (colourBundle B E) hcol w hL
    hA' H (K.h ≫ Pν) (by rw [← Category.assoc, K.h₀, Category.assoc, ← postcompFixedPoints_comp])
    e'
  exact ⟨T, hT, w, w₀, hw, e, P, hP⟩

end FusionFieldTheory.Stabilise
