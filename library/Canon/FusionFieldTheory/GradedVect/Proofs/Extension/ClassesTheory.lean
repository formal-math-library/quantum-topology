/-
Field theories on bordisms with classes of frames from fixed points of the rotations.
-/
import Canon.CobordismLow.Structured.Proofs.Mapping.FieldModel
import Canon.FusionFieldTheory.GradedVect.Proofs.Oriented.TheoryOfFixedPoint
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.FrameAction
import Canon.Lemmas.HigherCat.CoherentPairingPrecomp

/-!
# Theories on bordisms with classes of frames from fixed points

For a classifying pair of a group over `O(n)`, a homotopy fixed point on the framed field
theories gives a coherent transformation out of the bordisms with classes of the frames of the
bundle as fields. Pulled back to the bordisms with a frame along any frame in the image of the
pair it gives back the framed field theory underlying the fixed point, up to a path.

* `FusionFieldTheory.Extension.frameAt`: the bordisms with a frame as bordisms with classes, at
  a point.
* `FusionFieldTheory.Extension.exists_classesTheory_of_fixedPoint`: the theory.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow (pointPairing pointPairing_natural)
open CobordismGeneral.Assembly (framesIso)

noncomputable section

namespace FusionFieldTheory.Extension

variable {n : ℕ}

section FrameAt

variable {P : Type} [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] (u : P)

/-- A point pairs the continuous framed bordisms into bordisms with fields of classes. -/
def pairingAt : Functor.uncurry.obj (CobordismLow.continuousBord n) ⟶
    CobordismLow.Opens.fieldBord (structureClassType n P) where
  app d := lift (𝟙 _) (SSet.const (ContinuousMap.const _ u :
    (ContinuousMap.yonedaPresheaf extSimplexTop P : SSet.{0}) _⦋0⦌)) ≫ pointPairing P d
  naturality d d' f := by
    ext L x
    let v : (ContinuousMap.yonedaPresheaf extSimplexTop P : SSet.{0}).obj L :=
      ContinuousMap.const _ u
    let z : ((Functor.uncurry.obj (CobordismLow.continuousBord n)).obj d ⊗
      ContinuousMap.yonedaPresheaf extSimplexTop P).obj L := (x, v)
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (pointPairing_natural P d d' f) L) z

/-- The bordisms with a frame as bordisms with classes of a point `u` and vectors: a frame `v`
gives the class of `(u, v)`. -/
def frameAt : CobordismLow.Opens.fieldBord (frameType n n) ⟶
    CobordismLow.Opens.fieldBord (structureClassType n P) :=
  (framesIso n).inv ≫ pairingAt u

end FrameAt

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- A frame turns framed bordisms into structured ones. -/
def framedToStr (b : Bundle.OrthonormalFrameB n E) :
    PBordFrGamma n n ⟶ PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n where
  app m :=
    { app := fun K ↦ lift (𝟙 _) (SSet.const (ContinuousMap.const _ b :
          (ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E) : SSet.{0})
            _⦋0⦌)) ≫ PBordFrGamma.frame E m K
      naturality := fun K K' g ↦ by
        ext L x
        let v : (ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E) :
          SSet.{0}).obj L := ContinuousMap.const _ b
        let z : (((PBordFrGamma n n).obj m).obj K ⊗ ContinuousMap.yonedaPresheaf extSimplexTop
          (Bundle.OrthonormalFrameB n E)).obj L := (x, v)
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (PBordFrGamma.frame_map (n := n) (E := E) m g) L) z }
  naturality m m' f := by
    refine NatTrans.ext (funext fun K ↦ ?_)
    ext L x
    let v : (ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E) :
      SSet.{0}).obj L := ContinuousMap.const _ b
    let z : (((PBordFrGamma n n).obj m).obj K ⊗ ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.OrthonormalFrameB n E)).obj L := (x, v)
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (PBordFrGamma.frame_app (n := n) (E := E) f K) L) z

/-- Restricted to topological simplices, a frame gives the bordisms with its classes. -/
theorem framedToStr_strToFieldBord (b : Bundle.OrthonormalFrameB n E) :
    Functor.uncurry.map (framedToStr b) ≫ CobordismLow.strToFieldBord E =
      TwoDim.toFrames n ≫ frameAt b := by
  rw [TwoDim.toFrames, frameAt, Category.assoc, Iso.hom_inv_id_assoc]
  ext d L p
  exact CobordismLow.strToFields_frame (a := L.unop)
    (ContinuousMap.const _ b) p

variable [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)

/-- **The theory on classes of frames of a homotopy fixed point.** For every classifying pair of
`χ` and every equivariant map `u` from the universal space to its total space, a homotopy fixed
point on the framed field theories is, up to a path of fixed points, the one which `u` gives to
a transformation out of the bordisms with classes of frames. This transformation underlies it at
every frame in the image of the pair. -/
theorem exists_classesTheory_of_fixedPoint (hC : IsSymmetricMonoidalComplete C)
    (s : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) C).core) _⦋0⦌)
    {Q : Type} [TopologicalSpace Q] [MulAction G Q] [ContinuousSMul G Q] {pr : Q → X}
    {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    ∃ W : (coherentNat (CobordismLow.Opens.fieldBord
        (structureClassType n (Bundle.OrthonormalFrameB n E))) (Functor.uncurry.obj C)) _⦋0⦌,
      SSet.π₀.mk ((coherentNat.precomp
            (fst _ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
              (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) ≫
              CobordismLow.strToFieldBord E) (Functor.uncurry.obj C) ≫
          PBordStrGamma.toHomotopyFixedPoints χ E hφ ≫ homotopyFixedPoints.precomp u).app
            (op ⦋0⦌) W) = SSet.π₀.mk s ∧
      ∀ q : Q, SSet.π₀.mk ((TwoDim.fromFieldModel C).app (op ⦋0⦌)
          ((coherentNat.precomp (frameAt (φ q)) (Functor.uncurry.obj C)).app (op ⦋0⦌) W)) =
        SSet.π₀.mk ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) s) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  have hw := (isWeakEquivalence_toHomotopyFixedPoints (A := C) E χ hC hφ).comp
    (homotopyFixedPoints.isWeakEquivalence_precomp
      (Y := (symmMonoidalFun (PBordFrGamma n n) C).core)
      (CobordismLow.smulApp_extSing_injective hφ.1)
      (extSing.exists_boundary_filler hφ.2.1.1 hφ.2.1.2) u)
  obtain ⟨z, hz⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk s)
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective z
  -- the theory of bordisms with structure as one on bordisms with classes
  let R : CobordismLow.Local.Diagram n :=
    CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)
  let U := Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)
  have hU : ∀ d, IsWeakEquivalence ((fst U R ≫ CobordismLow.strToFieldBord E).app d) := fun d ↦ by
    have : IsIso ((lift (𝟙 U) (symmMonoidalFun.toZeroCell U)).app d) :=
      CobordismLow.isIso_pointCell_app n (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) d
    have : IsIso ((fst U R).app d) :=
      IsIso.of_isIso_fac_left (congrArg (fun t : U ⟶ U ↦ t.app d)
        (lift_fst (𝟙 _) (symmMonoidalFun.toZeroCell _)))
    rw [NatTrans.comp_app]
    exact (isWeakEquivalence_of_isIso _).comp
      (CobordismLow.isWeakEquivalence_strToFieldBord d)
  have hpre := Bridge.isWeakEquivalence_precomp (G := Functor.uncurry.obj C) hU
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  obtain ⟨w, hW⟩ := hpre.bijective_mapπ₀.2 (SSet.π₀.mk Z)
  obtain ⟨W, rfl⟩ := SSet.π₀.mk_surjective w
  refine ⟨W, ?_, fun q ↦ ?_⟩
  · have h₁ := congrArg (SSet.mapπ₀ (PBordStrGamma.toHomotopyFixedPoints χ E hφ ≫
      homotopyFixedPoints.precomp u)) hW
    rw [SSet.mapπ₀_mk] at h₁
    exact ((SSet.mapπ₀_mk _ _).symm.trans h₁).trans hz
  -- the point of `Q` underlying `u`
  let q₀ : Q := extSing.vertexEquiv Q ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) u)
  have hu : (homotopyFixedPoints.forget (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)).app (op ⦋0⦌) u =
      ContinuousMap.const _ q₀ :=
    ((extSing.vertexEquiv Q).symm_apply_apply _).symm
  have hunder : (homotopyFixedPoints.forget (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) C).core).app (op ⦋0⦌)
        ((homotopyFixedPoints.precomp u).app (op ⦋0⦌)
          ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z)) =
      (PBordStrGamma.restrictFrames Z).app (op ⦋0⦌) (ContinuousMap.const _ (φ q₀)) := by
    rw [homotopyFixedPoints.forget_precomp_app_zero, hu]
    have e₀ : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    change (PBordStrGamma.restrictFramesMap E C).app (op ⦋0⦌)
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.map (𝟙 _) Z,
          _) = (PBordStrGamma.restrictFramesMap E C).app (op ⦋0⦌)
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.map
          (⦋0⦌.const ⦋0⦌ 0).op Z, _)
    rw [e₀]
    rfl
  -- the frames in the image of the pair are joined
  obtain ⟨e, he₁, he₀⟩ := (extSing.exists_edge_iff_joined (φ q) (φ q₀)).2
    ((joined_of_isClassifyingReduction E χ hφ q q₀).map hφ.2.2.1)
  have hq : SSet.π₀.mk ((PBordStrGamma.restrictFrames Z).app (op ⦋0⦌)
      (ContinuousMap.const _ (φ q))) = SSet.π₀.mk ((homotopyFixedPoints.forget _ _).app _ s) := by
    have h₁ := congrArg (SSet.mapπ₀ (homotopyFixedPoints.forget _ _)) hz
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hunder] at h₁
    rw [← h₁]
    refine (SSet.mapπ₀_mk (PBordStrGamma.restrictFrames Z) _).symm.trans (Eq.trans ?_
      (SSet.mapπ₀_mk (PBordStrGamma.restrictFrames Z) _))
    refine congrArg _ (SSet.π₀.sound (SSet.Edge.mk (X := ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.OrthonormalFrameB n E)) e ?_ ?_))
    · rw [← he₁]
      exact extSing_δ_one_edge e
    · rw [← he₀]
      exact extSing_δ_zero_edge e
  refine Eq.trans ?_ hq
  -- restriction at a frame is composition with the structure of that frame
  have hZ : (PBordStrGamma.restrictFrames Z).app (op ⦋0⦌) (ContinuousMap.const _ (φ q)) =
      (coherentNat.precomp (Functor.uncurry.map (framedToStr (φ q)) ▷ R)
        (Functor.uncurry.obj C)).app (op ⦋0⦌) Z :=
    symmMonoidalFun.restrict_app_eq_objMap_precomp (PBordFrGamma.frame E)
      (fun m _ _ g ↦ PBordFrGamma.frame_map m g) (fun _ _ f K ↦ PBordFrGamma.frame_app f K) Z
      (ContinuousMap.const _ (φ q)) (framedToStr (φ q)) fun _ _ _ _ ↦ rfl
  have hcomp : Functor.uncurry.map (framedToStr (φ q)) ▷ R ≫
      fst U R ≫ CobordismLow.strToFieldBord E =
      (fst (Functor.uncurry.obj (PBordFrGamma n n)) R ≫ TwoDim.toFrames n) ≫ frameAt (φ q) := by
    rw [← Category.assoc, whiskerRight_fst, Category.assoc]
    exact (congrArg (fst _ R ≫ ·) (framedToStr_strToFieldBord (φ q))).trans
      (Category.assoc _ _ _).symm
  rw [hZ]
  have hP := congrArg (SSet.mapπ₀ (coherentNat.precomp
    (Functor.uncurry.map (framedToStr (φ q)) ▷ R) (Functor.uncurry.obj C))) hW
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hP
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (hP.trans (SSet.mapπ₀_mk _ _))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((congrArg (coherentNat.precomp · (Functor.uncurry.obj C)) hcomp).symm.trans
      (coherentNat.precomp_comp _ _ _)) (op ⦋0⦌)) W)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (coherentNat.precomp_comp (fst (Functor.uncurry.obj (PBordFrGamma n n)) R ≫
      TwoDim.toFrames n) (frameAt (φ q)) (Functor.uncurry.obj C)) (op ⦋0⦌)) W).symm

end FusionFieldTheory.Extension
