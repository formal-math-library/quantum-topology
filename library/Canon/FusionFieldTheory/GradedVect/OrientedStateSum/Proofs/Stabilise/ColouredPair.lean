/-
The stabilised theory of a selected fixed point at the coloured classifying pair.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Pair
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.TheoryPath
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SelectedBoundary

/-!
# The stabilised theory at the coloured pair

A map of a classifying pair of the rotations of the plane to one of the rotations of space, along
which frames go to stabilised frames, gives one out of the coloured pair by forgetting the
colours.  A point of the coloured frames can be chosen so that its frame without colour does not
see the colours; there the fixed point of a stabilised theory is the pullback along the
projection to the rotations of that of the stabilised theory without colours.

## Main definitions

* `FusionFieldTheory.Stabilise.colourStabilisation B Φ`: the map of bundles without colours.
* `FusionFieldTheory.Stabilise.IsColourPoint u u₀`: a point of the coloured frames over `u₀`.

## Main results

* `FusionFieldTheory.Stabilise.exists_colourPoint`: there is a point over every point.
* `FusionFieldTheory.Stabilise.theoryPoint_colourStabilisation`: **the stabilised theory at
  such a point.**
* `FusionFieldTheory.Stabilise.exists_point_stabilised_selected`: **the stabilised theory without
  colours of a selected fixed point.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism Bundle
open HigherCat hiding cellIndex mapSpace
open CobordismLow (Opens.fieldBord)
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.TwoDim (pointDiagram planeRotations constantFibreModObj fixedTheories)
open FusionFieldTheory.RotationSphere (smoothTheory restrictFields forgetColourTheory)
open homotopyFixedPoints (universalSpace)

noncomputable section

namespace FusionFieldTheory.Stabilise

section Bundle

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (B : Type) [TopologicalSpace B]
  {n : ℕ} {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E')]

/-- A map out of `E ⊕ ℝ` as a map out of the bundle of colours plus a line, forgetting the
colour. -/
def colourStabilisation
    (Φ : TotalSpace (EuclideanSpace ℝ (Fin n)) E × ℝ →
      TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E')
    (z : TotalSpace (EuclideanSpace ℝ (Fin n)) (colourBundle B E) × ℝ) :
    TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E' :=
  Φ (Pullback.lift (ColourBase.fst : C(ColourBase X B, X)) z.1, z.2)

variable {Φ : TotalSpace (EuclideanSpace ℝ (Fin n)) E × ℝ →
  TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E'}

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] in
/-- Forgetting the colour keeps a map stabilising. -/
theorem isStabilisingIso_colourStabilisation (hΦ : IsStabilisingIso Φ) :
    IsStabilisingIso (colourStabilisation B Φ) := by
  obtain ⟨hc, ψ, Ψ, hψ, h⟩ := hΦ
  refine ⟨hc.comp (((Pullback.continuous_lift (EuclideanSpace ℝ (Fin n)) E
    (ColourBase.fst : C(ColourBase X B, X))).comp continuous_fst).prodMk continuous_snd),
    fun p => ψ (ColourBase.fst p), fun p => Ψ (ColourBase.fst p),
    hψ.comp ColourBase.fst.continuous, fun z => h _⟩

variable {Q : Type} {pr : Q → X} {G : Type} [Group G]

omit [TopologicalSpace X'] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E')] in
/-- Frames with colours go to the stabilised frames of their frames. -/
theorem isStabilisedFrame_colourFrame {φ : Q → OrthonormalFrameB n E}
    {b : Q → OrthonormalFrameB (n + 1) E'} (h : ∀ q, IsStabilisedFrame Φ (φ q) (b q))
    (W : FiniteGauge.PrincipalBundleB G B) (z : ColourTotal B pr W) :
    IsStabilisedFrame (colourStabilisation B Φ) (colourFrame B E φ W z) (b z.1.2.1) :=
  h z.1.2.1

/-- The projection of the frames with colours to the frames. -/
def colourForget [TopologicalSpace Q] [TopologicalSpace G] (W : FiniteGauge.PrincipalBundleB G B) : C(ColourTotal B pr W, Q) :=
  ⟨fun z => z.1.2.1, continuous_fst.comp (continuous_snd.comp continuous_subtype_val)⟩

end Bundle

section Points

variable {n : ℕ} {G B : Type} [Group G] [TopologicalSpace G] [TopologicalSpace B]
  [IsTopologicalGroup G]
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  {pr : Q → X}

/-- A fixed point `u` of the coloured frames is **over** the fixed point `u₀` of the frames when
its frame without colour is `u₀` at the projection to the rotations. -/
def IsColourPoint (W : FiniteGauge.PrincipalBundleB G B)
    [MulAction (Matrix.rotationGroup n × G) (ColourTotal B pr W)]
    [ContinuousSMul (Matrix.rotationGroup n × G) (ColourTotal B pr W)]
    [ContinuousSMul (Matrix.rotationGroup n) Q]
    (u : (homotopyFixedPoints
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n × G))
      (ContinuousMap.yonedaPresheaf extSimplexTop (ColourTotal B pr W))) _⦋0⦌)
    (u₀ : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌) : Prop :=
  ∀ c b p, (extSing.map (colourForget B W)).app c (u.1.app c b p) =
    u₀.1.app c b (colourProjection.app c p)

variable [DiscreteTopology G] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
    Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
  (W : FiniteGauge.PrincipalBundleB G B) (hne : Nonempty W.TotalSpace)
  (hW : ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w))

include hφ hne hW in
/-- **Over every fixed point of the frames there is one of the coloured frames**: the frame of
the first with the colour of any fixed point of the coloured frames. -/
theorem exists_colourPoint [ContinuousSMul (Matrix.rotationGroup n) Q]
    (u₀ : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌) :
    letI := colourAction (H := Matrix.rotationGroup n) (Q := Q) B W
    letI := CobordismGeneral.StructureGroup.pullbackAction
      (isPrincipalBundle_prodMap B hφ.1 W fun _ _ _ _ => rfl) ColourBase.toProd
    haveI := (isClassifyingReduction_colourFrame B hφ W hne hW).1.continuousSMul
    ∃ u, IsColourPoint (pr := pr) W u u₀ := by
  let _ := colourAction (H := Matrix.rotationGroup n) (Q := Q) B W
  let _ := CobordismGeneral.StructureGroup.pullbackAction
    (isPrincipalBundle_prodMap B hφ.1 W fun _ _ _ _ => rfl)
    (ColourBase.toProd : C(ColourBase X B, X × B))
  have hcol := isClassifyingReduction_colourFrame B hφ W hne hW
  have := hcol.1.continuousSMul
  obtain ⟨w⟩ := CobordismGeneral.StructureGroup.nonempty_homotopyFixedPoints_extSing
    (G := Matrix.rotationGroup n × G) hcol.2.1.1 hcol.2.1.2
  let m : ∀ k, C(ExtSimplex k, Q) → C(ExtSimplex k, W.TotalSpace) →
      C(ExtSimplex k, ColourTotal B pr W) := fun k f g =>
    ⟨fun x => ⟨(ColourBase.mk (pr (f x)) (W.proj (g x)), (f x, g x)), rfl⟩,
      ((ColourBase.continuous_mk (hφ.1.continuous.comp f.continuous)
        (W.isQuotientCoveringMap.continuous.comp g.continuous)).prodMk
          (f.continuous.prodMk g.continuous)).subtype_mk _⟩
  let paint : C(ColourTotal B pr W, W.TotalSpace) :=
    ⟨fun z => z.1.2.2, continuous_snd.comp (continuous_snd.comp continuous_subtype_val)⟩
  let q : ∀ c (b : op ⦋0⦌ ⟶ c),
      (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.rotationGroup n × G) : SSet.{0})).obj c →
      (ContinuousMap.yonedaPresheaf extSimplexTop (ColourTotal B pr W)).obj c :=
    fun c b p => m _ (u₀.1.app c b (colourProjection.app c p))
      ((extSing.map paint).app c (w.1.app c b p))
  have hn : ∀ c d (θ : c ⟶ d) (b : op ⦋0⦌ ⟶ c) p,
      q d (b ≫ θ) ((universalSpace _).map θ p) =
        (ContinuousMap.yonedaPresheaf extSimplexTop (ColourTotal B pr W)).map θ (q c b p) := by
    intro c d θ b p
    exact congrArg₂ (m _)
      ((congrArg (u₀.1.app d (b ≫ θ)) (NatTrans.naturality_apply colourProjection θ p)).trans
        (congrArg (fun f => f (colourProjection.app c p)) (u₀.1.naturality θ b)))
      ((congrArg ((extSing.map paint).app d)
        (congrArg (fun f => f p) (w.1.naturality θ b))).trans
        (NatTrans.naturality_apply (extSing.map paint) θ _))
  refine ⟨⟨{ app := fun c b => ↾(q c b)
             naturality := fun θ b => by ext p; exact hn _ _ θ b p }, fun c b g p => ?_⟩,
    fun c b p => rfl⟩
  have e₀ := u₀.2 c b ((extSing.map ContinuousMap.fst).app c g) (colourProjection.app c p)
  refine (congrArg₂ (fun q z => m _ q ((extSing.map paint).app c z))
    e₀ (w.2 c b g p)).trans (ContinuousMap.ext fun s => ?_)
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact congrArg₂ ColourBase.mk (hφ.1.map_smul _ _) (W.isQuotientCoveringMap.map_smul _)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
  {X' : Type} [TopologicalSpace X'] {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E']
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E']
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin n)) E × ℝ →
    TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E'}

/-- **The stabilised theory at a point over a point without colours**: its fixed point is that of
the stabilised theory without colours, pulled back along the projection to the rotations. -/
theorem theoryPoint_colourStabilisation [ContinuousSMul (Matrix.rotationGroup n) Q]
    (hΦ : IsStabilisingIso Φ) (a : C(Q, OrthonormalFrameB (n + 1) E'))
    (ha : ∀ q, IsStabilisedFrame Φ (φ q) (a q))
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin (n + 1))) E' (n + 1) (n + 1))
      A).Obj) :
    letI := colourAction (H := Matrix.rotationGroup n) (Q := Q) B W
    letI := CobordismGeneral.StructureGroup.pullbackAction
      (isPrincipalBundle_prodMap B hφ.1 W fun _ _ _ _ => rfl) ColourBase.toProd
    haveI := (isClassifyingReduction_colourFrame B hφ W hne hW).1.continuousSMul
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n (A ⋙ NUpleSimplicialSpace.truncation n 1)
      (Matrix.rotationGroup.inclusion n)
    letI := extSing.compHom (ContinuousMonoidHom.fst (Matrix.rotationGroup n) G)
      (symmMonoidalFun (PBordFrGamma n n) (A ⋙ NUpleSimplicialSpace.truncation n 1)).core
    ∀ u u₀, IsColourPoint (pr := pr) W u u₀ →
      (Colour.theoryPoint ((Matrix.rotationGroup.inclusion n).comp (ContinuousMonoidHom.fst _ G))
          (colourBundle B E) (isClassifyingReduction_colourFrame B hφ W hne hW)
          (A ⋙ NUpleSimplicialSpace.truncation n 1) u).app (op ⦋0⦌)
          ((truncationPrecomp (stabiliseTruncated n n (colourStabilisation B Φ)
            (isStabilisingIso_colourStabilisation B hΦ)) A).app (op ⦋0⦌) Z) =
        (fixedPointsAlong (extSing.map ((ContinuousMonoidHom.fst (Matrix.rotationGroup n) G) :
            C(Matrix.rotationGroup n × G, Matrix.rotationGroup n)))
          (𝟙 (symmMonoidalFun (PBordFrGamma n n) (A ⋙ NUpleSimplicialSpace.truncation n 1)).core)
          (fun _ _ _ => rfl)).app (op ⦋0⦌)
          ((Colour.theoryPoint (Matrix.rotationGroup.inclusion n) E hφ
            (A ⋙ NUpleSimplicialSpace.truncation n 1) u₀).app (op ⦋0⦌)
            ((truncationPrecomp (stabiliseTruncated n n Φ hΦ) A).app (op ⦋0⦌) Z)) := by
  let _ := colourAction (H := Matrix.rotationGroup n) (Q := Q) B W
  let _ := CobordismGeneral.StructureGroup.pullbackAction
    (isPrincipalBundle_prodMap B hφ.1 W fun _ _ _ _ => rfl)
    (ColourBase.toProd : C(ColourBase X B, X × B))
  have hcol := isClassifyingReduction_colourFrame B hφ W hne hW
  have := hcol.1.continuousSMul
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n (A ⋙ NUpleSimplicialSpace.truncation n 1)
    (Matrix.rotationGroup.inclusion n)
  let χ := (Matrix.rotationGroup.inclusion n).comp (ContinuousMonoidHom.fst _ G)
  let C := A ⋙ NUpleSimplicialSpace.truncation n 1
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  intro u u₀ hu
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  refine (homotopyFixedPoints.precomp_app_val_app u (op ⦋0⦌)
    ((PBordStrGamma.toHomotopyFixedPoints χ (colourBundle B E) hcol).app (op ⦋0⦌) _) c b p).trans ?_
  refine Eq.trans ?_ (homotopyFixedPoints.precomp_app_val_app u₀ (op ⦋0⦌)
    ((PBordStrGamma.toHomotopyFixedPoints (Matrix.rotationGroup.inclusion n) E hφ).app (op ⦋0⦌) _)
    c b (colourProjection.app c p)).symm
  let q := u.1.app c (((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op ≫ b) p
  let q₀ := u₀.1.app c (((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op ≫ b)
    (colourProjection.app c p)
  have h₁ := restrictFramesMap_map_stabilise (isStabilisingIso_colourStabilisation B hΦ)
    (A := A) ⟨colourFrame B E φ W, hcol.2.2.1⟩ (a.comp (colourForget B W))
    (isStabilisedFrame_colourFrame B ha W) b Z q
  have h₂ := restrictFramesMap_map_stabilise (A := A) hΦ ⟨φ, hφ.2.2.1⟩ a ha b Z q₀
  have hq : (extSing.map (a.comp (colourForget B W))).app c q = (extSing.map a).app c q₀ :=
    congrArg ((extSing.map a).app c) (hu c _ p)
  refine (toHomotopyFixedPoints_app_app χ hcol
    ((truncationPrecomp (stabiliseTruncated n n (colourStabilisation B Φ)
      (isStabilisingIso_colourStabilisation B hΦ)) A).app (op ⦋0⦌) Z) b q).trans (h₁.trans ?_)
  refine Eq.trans ?_ ((toHomotopyFixedPoints_app_app (Matrix.rotationGroup.inclusion n) hφ
    ((truncationPrecomp (stabiliseTruncated n n Φ hΦ) A).app (op ⦋0⦌) Z) b q₀).trans h₂).symm
  exact congrArg (fun z => (stabFrames A).app c ((PBordStrGamma.restrictFramesMap E' A).app c
    ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin (n + 1))) E' (n + 1) (n + 1))
      A).core.map b Z, z))) hq

end Points

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A)
  {X' Q' : Type} [TopologicalSpace X'] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q'] [ContinuousSMul (Matrix.rotationGroup 3) Q']
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr' : Q' → X'} {φ' : Q' → (orthonormalFrameBundle 3 E').TotalSpace}
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle 2 E).TotalSpace}

/-- **The stabilised theory without colours of a selected fixed point.** The stabilisation of a
theory of the selected fixed point of space has, at a point of the frames of the plane, a fixed
point in the component of the image of the fixed theory of the selected cap. -/
theorem exists_point_stabilised_selected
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
    (hfr : ∀ q, IsStabilisedFrame Φ (φ q) (φ' (v q))) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (A ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
    letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1)
      ((smoothTheory _).app (op ⦋0⦌) u)
    ∃ u₀, SSet.π₀.mk ((Colour.theoryPoint (Matrix.rotationGroup.inclusion 2) E hφ
        (A ⋙ NUpleSimplicialSpace.truncation 2 1) u₀).app (op ⦋0⦌)
          ((truncationPrecomp (stabiliseTruncated 2 2 Φ hΦ) A).app (op ⦋0⦌) Z)) =
      SSet.π₀.mk ((postcompFixedPoints (Matrix.rotationGroup.inclusion 2)
        (Functor.whiskerRight ι (NUpleSimplicialSpace.truncation 2 1))).app (op ⦋0⦌)
        ((fixedTheories _ ((smoothTheory _).app (op ⦋0⦌) u)).app (op ⦋0⦌) S.plane)) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2
    (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2
    (A ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
  let _ := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1)
    ((smoothTheory _).app (op ⦋0⦌) u)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
  obtain ⟨w, e⟩ := isTheoryOfFixedPoint_stabilise
    (χ := Matrix.rotationGroup.inclusion 2) (ρ := Stabilisation.rotationHom 2)
    (inclusion_rotationHom 2) hφ hφ' hΦ v hv hfr hZ
  let P := postcompFixedPoints (Matrix.rotationGroup.inclusion 2)
    (Functor.whiskerRight ι (NUpleSimplicialSpace.truncation 2 1))
  exact ⟨w, e.trans ((π₀_mk_stabFixedPoints_selected ι S).trans ((SSet.mapπ₀_mk P _).symm.trans
    ((congrArg (SSet.mapπ₀ P) S.positive_class).trans (SSet.mapπ₀_mk P _))))⟩

end FusionFieldTheory.Stabilise
