/-
Stabilised field theories and their homotopy fixed points.
-/
import Canon.Bordism.Higher.FixedPointTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.Stabilisation.Group
import Canon.Lemmas.FusionFieldTheory.FixedPoints.AlongHom
import Canon.Lemmas.FusionFieldTheory.Stabilisation.StrStabilisation
import Canon.Lemmas.FusionFieldTheory.Stabilisation.TruncationEquivariance
import Canon.Lemmas.HigherCat.ExtendedSingularFiller
import Canon.Lemmas.HigherCat.FreeEquivariantLift
import Canon.Bordism.Higher.StructureGroup.Proofs.FixedPoints

/-!
# Stabilised field theories and their homotopy fixed points

The stabilisation of framed bordisms restricts framed theories of dimension `n + 1` to framed
theories of dimension `n` with values in the truncation, equivariantly along the stabilisation
of the orthogonal groups. So it sends homotopy fixed points of a structure group to those of any
structure group mapping to it compatibly, and it takes the fixed point of a theory to the fixed
point of the stabilised theory when two classifying pairs are compatible.

## Main definitions

* `FusionFieldTheory.Stabilise.stabFrames A`: the restriction of framed theories.
* `FusionFieldTheory.Stabilise.stabFixedPoints`: the restriction of homotopy fixed points.

## Main results

* `FusionFieldTheory.Stabilise.stabFrames_smulApp`: the restriction is equivariant.
* `FusionFieldTheory.Stabilise.isTheoryOfFixedPoint_stabilise`: **the stabilised theory is a
  theory of the restricted fixed point.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Bundle
open FusionFieldTheory.Stabilisation (orthogonalHom)

noncomputable section

namespace FusionFieldTheory.Stabilise

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {n d l m : ℕ}

/-- Appending the speed commutes with a rotation and the bordered rotation. -/
theorem rotateTotal_appendSpeed (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin n) ℝ)
    (s : ExtSimplex l)
    (e : TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))) (τ : ℝ) :
    rotateTotal (fun t => orthogonalHom n (γ t)) (s, appendSpeed n (e, τ)) =
      appendSpeed n (rotateTotal γ (s, e), τ) := by
  refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) PUnit.unit) ?_
  change orthogonalLinearEquiv (orthogonalHom n (γ s)) (euclideanSnoc n (e.snd, τ)) =
    euclideanSnoc n (orthogonalLinearEquiv (γ s) e.snd, τ)
  ext i
  change Matrix.mulVec (CobordismGeneral.Slices.borderOne (γ s).1) _ i = _
  induction i using Fin.lastCases <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, orthogonalLinearEquiv_apply]

/-- Stabilising rotated framings gives the framings rotated by the bordered matrices. -/
theorem stabiliseTuple_rotate {k : Fin (d + 1) → ℕ}
    (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) n d m (fun i => k i.castSucc) l) :
    stabiliseTuple (appendSpeed n) (isStabilisingIso_appendSpeed n) (p.rotate γ) =
      (stabiliseTuple (k := k) (appendSpeed n) (isStabilisingIso_appendSpeed n) p).rotate
        ((orthogonalHom n : C(Matrix.orthogonalGroup (Fin n) ℝ,
          Matrix.orthogonalGroup (Fin (n + 1)) ℝ)).comp γ) := by
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  ext z
  constructor
  · rintro ⟨_, ⟨z₀, hz₀, rfl⟩, t, ht, τ, rfl⟩
    exact ⟨_, ⟨z₀, hz₀, t, ht, τ, rfl⟩,
      Prod.ext rfl (rotateTotal_appendSpeed γ _ z₀.2 τ)⟩
  · rintro ⟨_, ⟨z₀, hz₀, t, ht, τ, rfl⟩, rfl⟩
    exact ⟨_, ⟨z₀, hz₀, rfl⟩, t, ht, τ,
      Prod.ext rfl (rotateTotal_appendSpeed γ _ z₀.2 τ)⟩

/-- Stabilisation of framed bordisms into the truncation is equivariant along bordering. -/
theorem stabiliseTruncated_appendSpeed_smulApp (m : SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj c)
    (x : (((PBordFrGamma n d).obj m).obj K).obj c) :
    (((stabiliseTruncated n d (appendSpeed n) (isStabilisingIso_appendSpeed n)).app m).app K).app c
        (smulApp _ (((PBordFrGamma n d).obj m).obj K) g x) =
      smulApp _ (((PBordFrGamma (n + 1) (d + 1)).obj m).obj
          ((appendZeroFunctor d 1).op.obj K))
        ((extSing.map (orthogonalHom n : C(Matrix.orthogonalGroup (Fin n) ℝ,
          Matrix.orthogonalGroup (Fin (n + 1)) ℝ))).app c g)
        ((((stabiliseTruncated n d (appendSpeed n)
          (isStabilisingIso_appendSpeed n)).app m).app K).app c x) := by
  have key := fun t => (isModHom_iff_smulApp _ _ _ _).1 (PBordFrGamma.isModHom_map n d m
    (K := K) (K' := op ((initFunctor d).obj ((appendZeroFunctor d 1).obj K.unop))) t) c g x
  exact (congrArg (fun p => ((stabilise n d (appendSpeed n) (isStabilisingIso_appendSpeed n)).app
    m).app (op ((appendZeroFunctor d 1).obj K.unop)) |>.app c p) (key _)).trans
      (stabiliseTuple_rotate g _)

section Theories

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))

/-- Framed theories restricted along the stabilisation, with values in the truncation. -/
def stabFrames :
    (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) A).core ⟶
      (symmMonoidalFun (PBordFrGamma n n) (A ⋙ NUpleSimplicialSpace.truncation n 1)).core :=
  truncationPrecomp (stabiliseTruncated n n (appendSpeed n) (isStabilisingIso_appendSpeed n)) A

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (χ : Γ →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
  (χ' : G →ₜ* Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (ρ : Γ →ₜ* G)
  (hρ : ∀ g, χ' (ρ g) = orthogonalHom n (χ g))

include hρ in
/-- **The restriction of framed theories is equivariant** along compatible structure groups. -/
theorem stabFrames_smulApp (c : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop Γ).obj c)
    (Z : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) A).core.obj c) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n
      (A ⋙ NUpleSimplicialSpace.truncation n 1) χ
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom (n + 1) A χ'
    (stabFrames A).app c (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) A).core
        ((extSing.map (ρ : C(Γ, G))).app c g) Z) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
        (symmMonoidalFun (PBordFrGamma n n) (A ⋙ NUpleSimplicialSpace.truncation n 1)).core g
        ((stabFrames A).app c Z) := by
  let H := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
  refine Eq.trans ?_ (truncationPrecomp_smulApp (P := PBordFrGamma n n)
    (P' := PBordFrGamma (n + 1) (n + 1)) (extSing.map (orthogonalHom n :
      C(Matrix.orthogonalGroup (Fin n) ℝ, Matrix.orthogonalGroup (Fin (n + 1)) ℝ))) _
    stabiliseTruncated_appendSpeed_smulApp A c
    ((extSing.map (χ : C(Γ, Matrix.orthogonalGroup (Fin n) ℝ))).app c g) Z)
  refine congrArg (fun q => (stabFrames A).app c
    (smulApp H (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) A).core q Z)) ?_
  exact ContinuousMap.ext fun s => hρ _

/-- **The restriction of homotopy fixed points** along the stabilisation. -/
def stabFixedPoints :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n
      (A ⋙ NUpleSimplicialSpace.truncation n 1) χ
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom (n + 1) A χ'
    homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) A).core ⟶
      homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
        (symmMonoidalFun (PBordFrGamma n n) (A ⋙ NUpleSimplicialSpace.truncation n 1)).core :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n
    (A ⋙ NUpleSimplicialSpace.truncation n 1) χ
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom (n + 1) A χ'
  fixedPointsAlong (extSing.map (ρ : C(Γ, G))) (stabFrames A) (stabFrames_smulApp A χ χ' ρ hρ)

/-- The restriction of fixed points is that of the underlying theories. -/
theorem stabFixedPoints_forget :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n
      (A ⋙ NUpleSimplicialSpace.truncation n 1) χ
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom (n + 1) A χ'
    stabFixedPoints A χ χ' ρ hρ ≫ homotopyFixedPoints.forget _ _ =
      homotopyFixedPoints.forget _ _ ≫ stabFrames A :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n
    (A ⋙ NUpleSimplicialSpace.truncation n 1) χ
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom (n + 1) A χ'
  fixedPointsAlong_forget _ _ _

end Theories

section Pairs

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {χ : Γ →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}
  {χ' : G →ₜ* Matrix.orthogonalGroup (Fin (n + 1)) ℝ} {ρ : Γ →ₜ* G}
  {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {X' : Type} [TopologicalSpace X'] {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E']
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E']
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin n)) E × ℝ →
    TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E'}

/-- Restricting a stabilised theory along frames is restricting the theory along the stabilised
frames and stabilising the framings. -/
theorem restrictFramesMap_stabilise (hΦ : IsStabilisingIso Φ) {Y : Type} [TopologicalSpace Y]
    (a : C(Y, OrthonormalFrameB n E)) (a' : C(Y, OrthonormalFrameB (n + 1) E'))
    (h : ∀ y, IsStabilisedFrame Φ (a y) (a' y)) (c : SimplexCategoryᵒᵖ)
    (W : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin (n + 1))) E' (n + 1) (n + 1))
      A).core.obj c)
    (q : (ContinuousMap.yonedaPresheaf extSimplexTop Y).obj c) :
    (PBordStrGamma.restrictFramesMap E (A ⋙ NUpleSimplicialSpace.truncation n 1)).app c
        ((truncationPrecomp (stabiliseTruncated n n Φ hΦ) A).app c W,
          (extSing.map a).app c q) =
      (stabFrames A).app c
        ((PBordStrGamma.restrictFramesMap E' A).app c (W, (extSing.map a').app c q)) := by
  have e := pair_truncationPrecomp
    (fun m K => _ ◁ extSing.map a ≫ PBordFrGamma.frame E m K)
    (fun m K K' g => by
      rw [← Category.assoc, ← whisker_exchange, Category.assoc, PBordFrGamma.frame_map,
        Category.assoc])
    (fun m m' f K => by
      rw [← Category.assoc, ← whisker_exchange, Category.assoc, PBordFrGamma.frame_app,
        Category.assoc])
    (PBordFrGamma.frame E') (fun m _ _ g => PBordFrGamma.frame_map m g)
    (fun _ _ f K => PBordFrGamma.frame_app f K) (stabiliseTruncated n n Φ hΦ)
    (stabiliseTruncated n n (appendSpeed n) (isStabilisingIso_appendSpeed n)) (extSing.map a')
    (frame_stabiliseTruncated hΦ a a' h) A
  refine Eq.trans ?_ (congrArg (fun t => t.app c (W, q)) e)
  refine Subtype.ext (funext fun r => funext fun σ => ?_)
  ext t x
  exact congrArg (fun v => (((truncationPrecomp (stabiliseTruncated n n Φ hΦ) A).app c W).1
      r σ).app t ((((PBordFrGamma.frame E σ.left.1 σ.left.2).app t (x.1.1, v)), x.1.2), x.2))
    (congrArg (fun f => f.app t x.2.2) (SSet.yonedaEquiv_symm_comp q (extSing.map a))).symm

/-- The same at an image of a simplex of theories. -/
theorem restrictFramesMap_map_stabilise (hΦ : IsStabilisingIso Φ) {Y : Type} [TopologicalSpace Y]
    (a : C(Y, OrthonormalFrameB n E)) (a' : C(Y, OrthonormalFrameB (n + 1) E'))
    (h : ∀ y, IsStabilisedFrame Φ (a y) (a' y)) {i c : SimplexCategoryᵒᵖ} (b : i ⟶ c)
    (W : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin (n + 1))) E' (n + 1) (n + 1))
      A).core.obj i)
    (q : (ContinuousMap.yonedaPresheaf extSimplexTop Y).obj c) :
    (PBordStrGamma.restrictFramesMap E (A ⋙ NUpleSimplicialSpace.truncation n 1)).app c
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)
            (A ⋙ NUpleSimplicialSpace.truncation n 1)).core.map b
          ((truncationPrecomp (stabiliseTruncated n n Φ hΦ) A).app i W),
          (extSing.map a).app c q) =
      (stabFrames A).app c
        ((PBordStrGamma.restrictFramesMap E' A).app c
          ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin (n + 1))) E' (n + 1) (n + 1))
            A).core.map b W, (extSing.map a').app c q)) := by
  rw [← NatTrans.naturality_apply]
  exact restrictFramesMap_stabilise hΦ a a' h c _ q

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1))) E']
  {Q : Type} [TopologicalSpace Q] [MulAction Γ Q] [ContinuousSMul Γ Q] {pr : Q → X}
  {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}
  {Q' : Type} [TopologicalSpace Q'] [MulAction G Q'] [ContinuousSMul G Q'] {pr' : Q' → X'}
  {φ' : Q' → (Bundle.orthonormalFrameBundle (n + 1) E').TotalSpace}

variable (χ) in
/-- The components of the fixed point of a theory. -/
theorem toHomotopyFixedPoints_app_app {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hφ : Bundle.IsClassifyingReduction (χ : Γ →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {i c : SimplexCategoryᵒᵖ}
    (W : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) B).core.obj i)
    (b : i ⟶ c) (q : (ContinuousMap.yonedaPresheaf extSimplexTop Q).obj c) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n B χ
    ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app i W).1.app c b q =
      (PBordStrGamma.restrictFramesMap E B).app c
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) B).core.map b W,
          (extSing.map (⟨φ, hφ.2.2.1⟩ : C(Q, _))).app c q) :=
  rfl

/-- **The stabilised theory is a theory of the restricted fixed point**, for classifying pairs
joined by a map of their total spaces along which frames go to stabilised frames. -/
theorem isTheoryOfFixedPoint_stabilise (hρ : ∀ g, χ' (ρ g) = orthogonalHom n (χ g))
    (hφ : Bundle.IsClassifyingReduction (χ : Γ →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (hφ' : Bundle.IsClassifyingReduction (χ' : G →* Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
      pr' φ')
    (hΦ : IsStabilisingIso Φ) (u : C(Q, Q')) (hu : ∀ (g : Γ) (q : Q), u (g • q) = ρ g • u q)
    (hfr : ∀ q, IsStabilisedFrame Φ (φ q) (φ' (u q)))
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin (n + 1))) E' (n + 1) (n + 1))
      A).Obj}
    {h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom (n + 1) A χ'
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) A).core) _⦋0⦌}
    (hZ : PBordStrGamma.IsTheoryOfFixedPoint χ' E' hφ' Z h) :
    PBordStrGamma.IsTheoryOfFixedPoint χ E hφ
      ((truncationPrecomp (stabiliseTruncated n n Φ hΦ) A).app (op ⦋0⦌) Z)
      ((stabFixedPoints A χ χ' ρ hρ).app (op ⦋0⦌) h) := by
  let Γ' := ContinuousMap.yonedaPresheaf extSimplexTop Γ
  let S' := ContinuousMap.yonedaPresheaf extSimplexTop Q'
  let B := A ⋙ NUpleSimplicialSpace.truncation n 1
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n B χ
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom (n + 1) A χ'
  let _ : ModObj Γ' S' := extSing.compHom ρ S'
  obtain ⟨u', e⟩ := hZ
  obtain ⟨v⟩ := CobordismGeneral.StructureGroup.nonempty_homotopyFixedPoints_extSing (G := Γ)
    hφ.2.1.1 hφ.2.1.2
  -- the points of the second total space as framed theories of the lower dimension
  let F' : C(Q', OrthonormalFrameB (n + 1) E') := ⟨φ', hφ'.2.2.1⟩
  let k : S' ⟶ (symmMonoidalFun (PBordFrGamma n n) B).core :=
    extSing.map F' ≫ PBordStrGamma.restrictFrames Z ≫ stabFrames A
  have hk : IsModHom Γ' k := (isModHom_iff_smulApp _ _ _ _).2 fun c g p => by
    refine Eq.trans ?_ (stabFrames_smulApp A χ χ' ρ hρ c g _)
    refine congrArg ((stabFrames A).app c) (Eq.trans ?_ ((isModHom_iff_smulApp _ _ _ _).1
      (PBordStrGamma.isModHom_restrictFrames Z) c
      ((extSing.map (χ' : C(G, _))).app c ((extSing.map (ρ : C(Γ, G))).app c g)) _))
    exact congrArg ((PBordStrGamma.restrictFrames Z).app c)
      (ContinuousMap.ext fun _ => hφ'.2.2.2.2 _ _)
  let x : (equivariantHom Γ' S' (symmMonoidalFun (PBordFrGamma n n) B).core).toSSet _⦋0⦌ :=
    ⟨_, (ofNatTrans_mem_equivariantHom_iff Γ' _ _ k _).2 hk⟩
  let w : (homotopyFixedPoints Γ' S') _⦋0⦌ :=
    (fixedPointsAlong (extSing.map (ρ : C(Γ, G))) (𝟙 S') fun _ _ _ => rfl).app (op ⦋0⦌) u'
  let w' : (homotopyFixedPoints Γ' S') _⦋0⦌ :=
    (homotopyFixedPoints.map (G := Γ') (P := ContinuousMap.yonedaPresheaf extSimplexTop Q) (Y := S')
      ⟨Functor.HomObj.ofNatTrans (extSing.map u),
        fun _ _ _ _ => ContinuousMap.ext fun _ => hu _ _⟩).app (op ⦋0⦌) v
  have hw : SSet.π₀.mk w' = SSet.π₀.mk w :=
    let ⟨a⟩ := nonempty_edge_of_free (fun _ p => smulApp_universalSpace_injective _ p)
      (extSing.exists_boundary_filler hφ'.2.1.1 hφ'.2.1.2) w' w
    SSet.π₀.sound a
  refine ⟨v, ?_⟩
  refine Eq.trans ?_ ((SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ (stabFixedPoints A χ χ' ρ hρ)) e).trans (SSet.mapπ₀_mk _ _)))
  refine Eq.trans (congrArg SSet.π₀.mk ?_)
    (((SSet.mapπ₀_mk (homotopyFixedPoints.map x) w').symm.trans
      ((congrArg (SSet.mapπ₀ (homotopyFixedPoints.map x)) hw).trans (SSet.mapπ₀_mk _ _))).trans
      (congrArg SSet.π₀.mk ?_))
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    have hb : b = (c.unop.const ⦋0⦌ 0).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    subst hb
    refine (homotopyFixedPoints.precomp_app_val_app v (op ⦋0⦌) _ c _ p).trans ?_
    refine Eq.trans ?_ (homotopyFixedPoints.map_app_val_app x (op ⦋0⦌) w' c _ p).symm
    have hc : ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op ≫ (c.unop.const ⦋0⦌ 0).op =
        (c.unop.const ⦋0⦌ 0).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    rw [hc]
    refine Eq.trans ?_ (congrArg (x.1.app c (c.unop.const ⦋0⦌ 0).op)
      (homotopyFixedPoints.map_app_val_app _ (op ⦋0⦌) v c _ p)).symm
    refine (toHomotopyFixedPoints_app_app χ hφ _ _ _).trans ?_
    refine (restrictFramesMap_map_stabilise hΦ ⟨φ, hφ.2.2.1⟩ (F'.comp u) hfr _ _ _).trans ?_
    rfl
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    have hb : b = (c.unop.const ⦋0⦌ 0).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    subst hb
    refine (homotopyFixedPoints.map_app_val_app x (op ⦋0⦌) w c _ p).trans ?_
    refine Eq.trans ?_ (fixedPointsAlong_app_val_app _ _ _ _ _ p).symm
    refine Eq.trans ?_ (congrArg ((stabFrames A).app c)
      ((homotopyFixedPoints.precomp_app_val_app u' (op ⦋0⦌) _ c _ _).trans
        (toHomotopyFixedPoints_app_app χ' hφ' _ _ _))).symm
    have hc : ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op ≫ (c.unop.const ⦋0⦌ 0).op =
        (c.unop.const ⦋0⦌ 0).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    rw [hc]
    rfl

end Pairs

end FusionFieldTheory.Stabilise
