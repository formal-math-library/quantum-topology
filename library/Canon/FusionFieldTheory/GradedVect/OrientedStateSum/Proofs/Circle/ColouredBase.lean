/-
The framed theories of a theory with colours over the colours.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredSuspension
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FamilyTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FixedPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Pair
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.TheoryLoops
import Canon.Lemmas.Bordism.Higher.FrameRestriction
import Canon.Lemmas.HigherCat.ExtendedSingularFiller
import Canon.Lemmas.Topology.CWComplex.CompactlyGenerated

/-!
# The framed theories of a theory with colours over the colours

A field theory of a homotopy fixed point restricts along every frame of the classifying reduction
to a framed theory in the component of the fixed point.  For colours the frames over one frame of
the bundle form a section over the colours, so a theory with colours gives coloured curves in the
undercategory, and at a constant colour these are the curves of the fixed point at the vertex.
At a coloured curve they are the undercategory part of the levels where the theory has the product
of the curve with the interval.

## Main definitions

* `FusionFieldTheory.colourSection`: the frames over a frame, at all colours.

## Main results

* `FusionFieldTheory.π₀_mk_restrictFrames_of_isTheoryOfFixedPoint`: **the frames of the theory.**
* `FusionFieldTheory.CircleValue.exists_colouredReading_of_theory`: **coloured curves of a theory
  with colours.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle
open CobordismLow (strToFieldBord)
open CobordismLow.Slices (colouredFrameType colouredPairing forgetLast Directions
  structuredSuspension)
open CobordismLow.Local (Index model)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Codiagonal (rowCells decalage)
open FusionFieldTheory.RotationSphere (restrictFields forgetColourTheory)
open FusionFieldTheory.TwoDim (fromFieldModel)

noncomputable section

namespace FusionFieldTheory

section Component

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction G Q] [ContinuousSMul G Q] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Points of a space without homotopy groups are in one component of its singular simplices. -/
theorem π₀_mk_const_eq_of_subsingleton_pi {Y : Type} [TopologicalSpace Y]
    (hY : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y)) (x y : Y) :
    SSet.π₀.mk (X := ContinuousMap.yonedaPresheaf extSimplexTop Y)
        (ContinuousMap.const (ExtSimplex 0) x) =
      SSet.π₀.mk (X := ContinuousMap.yonedaPresheaf extSimplexTop Y)
        (ContinuousMap.const (ExtSimplex 0) y) := by
  have := hY 0 x
  have h : Subsingleton (ZerothHomotopy Y) :=
    (HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := x)).symm.subsingleton
  obtain ⟨σ, rfl, rfl⟩ := (extSing.exists_edge_iff_joined x y).2
    (Quotient.exact (h.elim (Quotient.mk _ _) (Quotient.mk _ _)))
  exact SSet.π₀.sound (.mk σ (extSing_δ_one_edge σ) (extSing_δ_zero_edge σ))

/-- **The frames of the theory.** A theory of a fixed point restricts along every frame of the
classifying reduction to a framed theory in the component of that fixed point. -/
theorem π₀_mk_restrictFrames_of_isTheoryOfFixedPoint
    (hφ : IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj}
    {h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌}
    (hT : PBordStrGamma.IsTheoryOfFixedPoint χ E hφ T h) (q : Q) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    SSet.π₀.mk ((PBordStrGamma.restrictFrames T).app (op ⦋0⦌)
        (ContinuousMap.const (ExtSimplex 0) (φ q))) =
      SSet.π₀.mk ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  obtain ⟨u, e⟩ := hT
  have e' := congrArg (SSet.mapπ₀ (homotopyFixedPoints.forget _ _)) e
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e'
  refine Eq.trans ?_ e'
  let R : ContinuousMap.yonedaPresheaf extSimplexTop Q ⟶ _ :=
    extSing.map ⟨φ, hφ.2.2.1⟩ ≫ PBordStrGamma.restrictFrames T
  let w : C(ExtSimplex 0, Q) := (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) u
  -- the fixed point of the theory at the unit is the theory restricted at that of `u`
  have f : (homotopyFixedPoints.forget _ _).app (op ⦋0⦌)
      ((homotopyFixedPoints.precomp u).app (op ⦋0⦌)
        ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) T)) =
      R.app (op ⦋0⦌) w := by
    let p₀ : (homotopyFixedPoints.universalSpace
        (ContinuousMap.yonedaPresheaf extSimplexTop G : SSet.{0})).obj (op ⦋0⦌) :=
      fun _ ↦ oneApp (ContinuousMap.yonedaPresheaf extSimplexTop G : SSet.{0}) (op ⦋0⦌)
    have h := congrArg (lift (SSet.const p₀) (𝟙 (Δ[0] : SSet.{0})) ≫ ·)
      (familyValue_precomp_toHomotopyFixedPoints χ hφ T u)
    simp only [← Category.assoc, lift_const_comp_familyValue_const] at h
    replace h := h.trans (SSet.const_comp _ _)
    refine (homotopyFixedPoints.forget_app_apply _ _ _ _).trans
      ((eq_of_const_eq h).trans (congrArg (R.app (op ⦋0⦌)) ?_))
    exact (homotopyFixedPoints.forget_app_apply _ _ _ _).symm
  rw [f]
  have hw : w = ContinuousMap.const (ExtSimplex 0) (w (ExtSimplex.vertex 0)) :=
    ContinuousMap.ext fun s ↦ by rw [ExtSimplex.eq_vertex_zero s]; rfl
  have hR := congrArg (SSet.mapπ₀ R)
    (π₀_mk_const_eq_of_subsingleton_pi hφ.2.1.2 q (w (ExtSimplex.vertex 0)))
  rw [← hw] at hR
  have hR' := (SSet.mapπ₀_mk R (show (ContinuousMap.yonedaPresheaf extSimplexTop Q : SSet.{0}) _⦋0⦌
    from ContinuousMap.const (ExtSimplex 0) q)).symm.trans (hR.trans (SSet.mapπ₀_mk R w))
  refine Eq.trans (congrArg SSet.π₀.mk ?_) hR'
  exact congrArg ((PBordStrGamma.restrictFrames T).app (op ⦋0⦌)) rfl

end Component

section Sections

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [CompactlyGeneratedSpace B]
  {n : ℕ} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The frames over a frame, at all colours. -/
def colourSection (e : OrthonormalFrameB n E) : C(B, OrthonormalFrameB n (colourBundle B E)) where
  toFun b := ⟨ColourBase.mk e.proj b, e.basis⟩
  continuous_toFun := by
    have hc : Continuous fun b : B ↦ ColourBase.mk e.proj b :=
      ColourBase.continuous_mk continuous_const continuous_id
    refine OrthonormalFrameB.isInducing_toProd.continuous_iff.2
      (hc.prodMk (continuous_pi fun i ↦ ?_))
    exact (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin n)) E
      (ColourBase.fst : C(ColourBase X B, X))).continuous_iff.2 (hc.prodMk
      (continuous_const (y := (⟨e.proj, e.basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E))))

end Sections

namespace CircleValue

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  {X Q B : Type} [TopologicalSpace X] [TopologicalSpace Q] [TopologicalSpace B] [T2Space B]
  [Topology.CWComplex (Set.univ : Set B)]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [MulAction (Matrix.rotationGroup 2) Q]
  {pr : Q → X} {ψ : Q → (orthonormalFrameBundle 2 E).TotalSpace}
  {Z : Canon.GammaSpace.{0} 3}

/-- **Coloured curves of a theory with colours.** A theory with colours of a family of fixed
points, whose framed theories come from planar theories with curves read through the first row,
gives coloured curves in the undercategory: over parameters of colours and of the family where
the two framed theories are homotopic they are those curves.  In particular they are so at every
constant colour and every vertex of the family.  At each coloured curve, where the theory has at
the product with the interval in a direction `e` the cell of a cell of the levels over the grid
without steps, they have its undercategory part, up to a path. -/
theorem exists_colouredReading_of_theory (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    {R : Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (rowCells (CosliceTwo.familyObj (CosliceTwo.levels Z)))) ⟶
        underDiagram (CosliceTwo.firstTwo.obj Z)}
    (hR : Functor.uncurry.map (CosliceTwo.firstRow Z) ≫ Canon.InjectiveReplacement.unit _ ≫ R =
      Canon.InjectiveReplacement.unit _)
    (hR₀ : Functor.uncurry.map (CosliceTwo.pointUnit (CosliceTwo.levels Z)) ≫
        Canon.InjectiveReplacement.unit _ ≫ R =
      Functor.uncurry.map (CosliceTwo.zeroUnder Z) ≫ Canon.InjectiveReplacement.unit _)
    (hψ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr ψ)
    (W : FiniteGauge.PrincipalBundleB G B) (hne : Nonempty W.TotalSpace)
    (hW : ∀ (i : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi i W.TotalSpace w))
    (H :
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (CosliceTwo.familyObj (CosliceTwo.levels Z)) (Matrix.rotationGroup.inclusion 2)
      nerve (SingleObj G) ⟶ homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (symmMonoidalFun (PBordFrGamma 2 2) (CosliceTwo.familyObj (CosliceTwo.levels Z))).core)
    {T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 2)
      (CosliceTwo.familyObj (CosliceTwo.levels Z))).Obj}
    (hT :
      letI := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W
      letI := CobordismGeneral.StructureGroup.pullbackAction
        (isPrincipalBundle_prodMap B hψ.1 W fun _ _ _ _ => rfl) ColourBase.toProd
      haveI := (isClassifyingReduction_colourFrame B hψ W hne hW).1.continuousSMul
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (CosliceTwo.familyObj (CosliceTwo.levels Z)) (Matrix.rotationGroup.inclusion 2)
      PBordStrGamma.IsTheoryOfFixedPoint
        ((Matrix.rotationGroup.inclusion 2).comp (ContinuousMonoidHom.fst _ G))
        (colourBundle B E) (isClassifyingReduction_colourFrame B hψ W hne hW) T
        (colouredFixedPoint H))
    (v : nerve (SingleObj G) ⟶
      hoPullback (restrictFields (CosliceTwo.familyObj (CosliceTwo.levels Z)))
        (forgetColourTheory _))
    (hv :
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (CosliceTwo.familyObj (CosliceTwo.levels Z)) (Matrix.rotationGroup.inclusion 2)
      H ≫ homotopyFixedPoints.forget _ _ = v ≫ hoPullback.fst _ _ ≫ fromFieldModel _)
    (l : nerve (SingleObj G) ⟶ coherentNat curves
      (Functor.uncurry.obj (Codiagonal.obj (decalage (CosliceTwo.firstTwo.obj Z)))))
    (hl : v ≫ hoPullback.snd _ _ = l ≫ Colour.rowTheories (CosliceTwo.firstRow Z)) (q₀ : Q)
    (e : Directions) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (CosliceTwo.familyObj (CosliceTwo.levels Z)) (Matrix.rotationGroup.inclusion 2)
    ∃ q : fieldBord (colouredFrameType B) ⟶ underDiagram (CosliceTwo.firstTwo.obj Z),
      (∀ {K : SSet.{0}} (k : K ⟶ ContinuousMap.yonedaPresheaf extSimplexTop B)
          (k' : K ⟶ nerve (SingleObj G))
          (i : curves ⋙ tensorRight K ⟶ fieldBord (colouredFrameType B)),
        smoothPairs K ≫ i = (_ ◁ (Functor.const _).map k) ≫ colouredPairing B →
        HomotopyClass.mk (k ≫ extSing.map (colourSection (ψ q₀)) ≫
            PBordStrGamma.restrictFrames T) =
          HomotopyClass.mk (k' ≫ H ≫ homotopyFixedPoints.forget _ _) →
        SSet.π₀.mk (Canon.mapSpace.ofHom (i ≫ q)) =
          SSet.π₀.mk (Canon.mapSpace.ofHom (strictHom (familyTheory (k' ≫ l))))) ∧
      (∀ {K : SSet.{0}} (b : B) (x : (nerve (SingleObj G)) _⦋0⦌)
          (i : curves ⋙ tensorRight K ⟶ fieldBord (colouredFrameType B)),
        smoothPairs K ≫ i = (_ ◁ (Functor.const _).map (SSet.const
            (ContinuousMap.const (ExtSimplex 0) b))) ≫ colouredPairing B →
        SSet.π₀.mk (Canon.mapSpace.ofHom (i ≫ q)) =
          SSet.π₀.mk (Canon.mapSpace.ofHom
            (strictHom (familyTheory (SSet.const (l.app (op ⦋0⦌) x) : K ⟶ _))))) ∧
      ∀ (d : Index 1) (c : ((fieldBord (colouredFrameType B)).obj d) _⦋0⦌)
          (x : ((Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
            (colourBundle B E) 2 2)).obj (rowLevel.obj d)) _⦋0⦌)
          (y : ((Functor.uncurry.obj (((CosliceTwo.levels Z).flip ⋙ CosliceTwo.zeroGrid) ⋙
            CosliceTwo.lineEntry)).obj d) _⦋0⦌),
        SSet.π₀.mk (((strToFieldBord (colourBundle B E)).app (rowLevel.obj d)).app (op ⦋0⦌) x) =
          SSet.π₀.mk (((structuredSuspension (colourSection (ψ q₀)) e).app (rowLevel.obj d)).app
            (op ⦋0⦌) (((fieldBord (colouredFrameType B)).map (rowUnit.app d)).app (op ⦋0⦌) c)) →
        SSet.π₀.mk (theoryRowValue T d x) =
          SSet.π₀.mk (((Functor.uncurry.map (CosliceTwo.pointUnit (CosliceTwo.levels Z))).app d).app
            (op ⦋0⦌) y) →
        SSet.π₀.mk ((q.app d).app (op ⦋0⦌) c) =
          SSet.π₀.mk (((Canon.InjectiveReplacement.unit _).app d).app (op ⦋0⦌)
            (((Functor.uncurry.map (CosliceTwo.zeroUnder Z)).app d).app (op ⦋0⦌) y)) := by
  let _ := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W
  let _ := CobordismGeneral.StructureGroup.pullbackAction
    (isPrincipalBundle_prodMap B hψ.1 W fun _ _ _ _ => rfl)
    (ColourBase.toProd : C(ColourBase X B, X × B))
  have hcol := isClassifyingReduction_colourFrame B hψ W hne hW
  have := hcol.1.continuousSMul
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2
    (CosliceTwo.familyObj (CosliceTwo.levels Z)) (Matrix.rotationGroup.inclusion 2)
  have hT' := CosliceTwo.isSymmetricMonoidalComplete_levels hZ hZ'
  obtain ⟨g, hg, hg'⟩ := exists_fieldModelInverse hT'
  obtain ⟨t, ht⟩ := exists_structuredFields hT' T
  let t₀ : forgetLast ⋙ fieldBord (colouredFrameType B) ⟶
      model (CosliceTwo.familyObj (CosliceTwo.levels Z)) :=
    structuredSuspension (colourSection (ψ q₀)) e ≫ t
  have ht₀ := π₀_mk_ofHom_structuredSuspension hT' T ht hg' (colourSection (B := B) (ψ q₀)) e
  have hall : ∀ {K : SSet.{0}} (k : K ⟶ ContinuousMap.yonedaPresheaf extSimplexTop B)
      (k' : K ⟶ nerve (SingleObj G))
      (i : curves ⋙ tensorRight K ⟶ fieldBord (colouredFrameType B)),
      smoothPairs K ≫ i = (_ ◁ (Functor.const _).map k) ≫ colouredPairing B →
      HomotopyClass.mk (k ≫ extSing.map (colourSection (ψ q₀)) ≫
          PBordStrGamma.restrictFrames T) =
        HomotopyClass.mk (k' ≫ H ≫ homotopyFixedPoints.forget _ _) →
      SSet.π₀.mk (Canon.mapSpace.ofHom (i ≫ modelRows t₀ ≫ R)) =
        SSet.π₀.mk (Canon.mapSpace.ofHom (strictHom (familyTheory (k' ≫ l)))) :=
    fun k k' i hi hk ↦ π₀_mk_ofHom_colouredReading hZ hZ' hR hg e (t := t₀) ht₀ k i (k' ≫ v)
      (k' ≫ l) hi
      (hk.trans (congrArg HomotopyClass.mk (by rw [hv, Category.assoc])))
      (by rw [Category.assoc, hl, Category.assoc])
  refine ⟨modelRows t₀ ≫ R, hall, fun {K} b x i hi ↦ ?_, fun d c x y hx hy ↦ ?_⟩
  swap
  · exact π₀_mk_modelRows_structuredSuspension hT' T ht _ e hR₀ d c x y hx hy
  have h := hall _ (SSet.const x) i hi ?_
  · rwa [SSet.const_comp] at h
  obtain ⟨w, hw⟩ := W.isQuotientCoveringMap.surjective b
  have e := π₀_mk_restrictFrames_of_isTheoryOfFixedPoint
    ((Matrix.rotationGroup.inclusion 2).comp (ContinuousMonoidHom.fst _ G)) hcol hT
    ⟨(ColourBase.mk (pr q₀) (W.proj w), (q₀, w)), rfl⟩
  replace e := e.trans (congrArg SSet.π₀.mk (colouredFixedPoint_forget H x))
  refine (congrArg HomotopyClass.mk (SSet.const_comp _ _)).trans
    ((Colour.homotopyClass_mk_const_eq (Eq.trans ?_ e)).trans
      (congrArg HomotopyClass.mk (SSet.const_comp x (H ≫ homotopyFixedPoints.forget _ _)).symm))
  subst hw
  rfl

end CircleValue

end FusionFieldTheory
