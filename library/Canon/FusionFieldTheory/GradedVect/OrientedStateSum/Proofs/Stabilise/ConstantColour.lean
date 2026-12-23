/-
Theories of coloured surfaces restricted to surfaces of one colour.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Cut
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FixedPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Pair
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Uniqueness
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Vectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.FixedPoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.OrientedPullback
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedTheory

/-!
# Surfaces of one colour

A map of structured bordisms that carries the structures of the frames of one classifying pair to
those of another pulls the theory of a fixed point back to the theory of the fixed point restricted
along the homomorphism of the groups. Painting surfaces with one colour is such a map, over the
inclusion of the rotations into their product with the colours. So a theory on coloured surfaces of
a family of fixed points restricts on surfaces of one colour to the theory of the member at the
vertex of the nerve, and hence to an oriented theory read through the signs of the frames.

## Main definitions

* `FusionFieldTheory.Stabilise.constantColour`: surfaces painted with one colour.

## Main results

* `FusionFieldTheory.Stabilise.isTheoryOfFixedPoint_precomp`: pullback of theories.
* `FusionFieldTheory.Stabilise.isTheoryOfFixedPoint_constantColour`: **the theory at one colour.**
* `FusionFieldTheory.Stabilise.exists_oriented_constantColour`: **it is an oriented theory.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
  Bundle Canon.Bordism FiniteGauge
open HigherCat hiding cellIndex mapSpace
open CobordismLow (mapPoint isAdmissible_mapPoint strToFields strToFieldBord)
open CobordismLow.Opens (fieldBord fieldBordMap)
open CobordismGeneral.StructureGroup
open FusionFieldTheory.Extension (Signs frameAt)

noncomputable section

namespace FusionFieldTheory.Stabilise

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- Theories pulled back along a map of the sources, as a map of their spaces. -/
abbrev precompCore {n : ℕ} {P P' A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (α : P ⟶ P') :
    (symmMonoidalFun P' A).core ⟶ (symmMonoidalFun P A).core :=
  coherentNat.precomp (Functor.uncurry.map α ▷ _) _

section Pullback

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {X' : Type} [TopologicalSpace X'] {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E']
  (α : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶
    PBordStrGamma (EuclideanSpace ℝ (Fin n)) E' n n)

/-- Restricting along frames a theory pulled back along a map of bordisms that carries these
frames to others is restricting the theory along the others. -/
theorem restrictFramesMap_precomp {Y : Type} [TopologicalSpace Y]
    (a : C(Y, OrthonormalFrameB n E)) (a' : C(Y, OrthonormalFrameB n E'))
    (hframe : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (x : (((PBordFrGamma n n).obj m).obj K).obj c)
      (q : (ContinuousMap.yonedaPresheaf extSimplexTop Y).obj c),
      ((α.app m).app K).app c ((PBordFrGamma.frame E m K).app c (x, (extSing.map a).app c q)) =
        (PBordFrGamma.frame E' m K).app c (x, (extSing.map a').app c q))
    {i c : SimplexCategoryᵒᵖ} (b : i ⟶ c)
    (W : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E' n n) A).core.obj i)
    (q : (ContinuousMap.yonedaPresheaf extSimplexTop Y).obj c) :
    (PBordStrGamma.restrictFramesMap E A).app c
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.map b
          ((precompCore α).app i W),
          (extSing.map a).app c q) =
      (PBordStrGamma.restrictFramesMap E' A).app c
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E' n n) A).core.map b W,
          (extSing.map a').app c q) := by
  rw [show (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.map b
      ((precompCore α).app i W) =
      (precompCore α).app c
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E' n n) A).core.map b W) from
    (NatTrans.naturality_apply (precompCore α) b W).symm]
  generalize (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E' n n) A).core.map b W = V
  refine Subtype.ext (funext fun r => funext fun σ => ?_)
  ext t x
  refine congrArg (fun y => (V.1 r σ).app t ((y, x.1.2), x.2)) ?_
  refine Eq.trans ?_ ((hframe σ.left.1 σ.left.2 t x.1.1
    ((SSet.yonedaEquiv.symm q).app t x.2.2)).trans ?_)
  · exact congrArg (fun v => ((α.app σ.left.1).app σ.left.2).app t
      ((PBordFrGamma.frame E σ.left.1 σ.left.2).app t (x.1.1, v)))
      (congrArg (fun f => f.app t x.2.2) (SSet.yonedaEquiv_symm_comp q (extSing.map a))).symm
  · exact congrArg (fun v => (PBordFrGamma.frame E' σ.left.1 σ.left.2).app t (x.1.1, v))
      (congrArg (fun f => f.app t x.2.2) (SSet.yonedaEquiv_symm_comp q (extSing.map a')))

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {χ : Γ →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} {χ' : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}
  (ρ : Γ →ₜ* G) (hρ : ∀ g, χ' (ρ g) = χ g)

include hρ in
/-- Framed theories are translated by the image of a simplex of a group as by that simplex, for
compatible homomorphisms to the orthogonal group. -/
theorem smulApp_of_comp_eq (c : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop Γ).obj c)
    (y : (symmMonoidalFun (PBordFrGamma n n) A).core.obj c) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ'
    (𝟙 (symmMonoidalFun (PBordFrGamma n n) A).core :).app c
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G) _
          ((extSing.map (ρ : C(Γ, G))).app c g) y) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop Γ) _ g y := by
  refine congrArg (fun q => smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
    (Matrix.orthogonalGroup (Fin n) ℝ)) (symmMonoidalFun (PBordFrGamma n n) A).core q y) ?_
  exact ContinuousMap.ext fun _ => hρ _

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E']
  {Q : Type} [TopologicalSpace Q] [MulAction Γ Q] [ContinuousSMul Γ Q] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
  {Q' : Type} [TopologicalSpace Q'] [MulAction G Q'] [ContinuousSMul G Q'] {pr' : Q' → X'}
  {φ' : Q' → (orthonormalFrameBundle n E').TotalSpace}

/-- **Pullback of theories.** A map of bordisms carrying the frames of one classifying pair to
those of another, along an equivariant map of their total spaces, pulls a theory of a fixed point
back to a theory of the restricted fixed point. -/
theorem isTheoryOfFixedPoint_precomp
    (hφ : IsClassifyingReduction (χ : Γ →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (hφ' : IsClassifyingReduction (χ' : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr' φ')
    (u : C(Q, Q')) (hu : ∀ (g : Γ) (q : Q), u (g • q) = ρ g • u q)
    (hframe : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (x : (((PBordFrGamma n n).obj m).obj K).obj c)
      (q : (ContinuousMap.yonedaPresheaf extSimplexTop Q).obj c),
      ((α.app m).app K).app c ((PBordFrGamma.frame E m K).app c
          (x, (extSing.map (⟨φ, hφ.2.2.1⟩ : C(Q, _))).app c q)) =
        (PBordFrGamma.frame E' m K).app c
          (x, (extSing.map ((⟨φ', hφ'.2.2.1⟩ : C(Q', _)).comp u)).app c q))
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E' n n) A).Obj}
    {h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ'
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌}
    (hZ : PBordStrGamma.IsTheoryOfFixedPoint χ' E' hφ' Z h) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ'
    PBordStrGamma.IsTheoryOfFixedPoint χ E hφ ((precompCore α).app (op ⦋0⦌) Z)
      ((fixedPointsAlong (extSing.map (ρ : C(Γ, G))) (𝟙 _) (smulApp_of_comp_eq ρ hρ)).app
        (op ⦋0⦌) h) := by
  let Γ' := ContinuousMap.yonedaPresheaf extSimplexTop Γ
  let S' := ContinuousMap.yonedaPresheaf extSimplexTop Q'
  let Y := (symmMonoidalFun (PBordFrGamma n n) A).core
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ'
  let _ : ModObj Γ' S' := extSing.compHom ρ S'
  obtain ⟨u', e⟩ := hZ
  obtain ⟨v⟩ := nonempty_homotopyFixedPoints_extSing (G := Γ) hφ.2.1.1 hφ.2.1.2
  -- the points of the second total space as framed theories
  let F' : C(Q', OrthonormalFrameB n E') := ⟨φ', hφ'.2.2.1⟩
  let k : S' ⟶ Y := extSing.map F' ≫ PBordStrGamma.restrictFrames Z
  have hk : IsModHom Γ' k := (isModHom_iff_smulApp _ _ _ _).2 fun c g p => by
    refine Eq.trans ?_ (smulApp_of_comp_eq ρ hρ c g _)
    refine Eq.trans ?_ ((isModHom_iff_smulApp _ _ _ _).1
      (PBordStrGamma.isModHom_restrictFrames Z) c
      ((extSing.map (χ' : C(G, _))).app c ((extSing.map (ρ : C(Γ, G))).app c g)) _)
    exact congrArg ((PBordStrGamma.restrictFrames Z).app c)
      (ContinuousMap.ext fun _ => hφ'.2.2.2.2 _ _)
  let x : (equivariantHom Γ' S' Y).toSSet _⦋0⦌ :=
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
  let along := fixedPointsAlong (extSing.map (ρ : C(Γ, G))) (𝟙 Y) (smulApp_of_comp_eq ρ hρ)
  have hc : ∀ c : SimplexCategoryᵒᵖ,
      ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op ≫ (c.unop.const ⦋0⦌ 0).op =
        (c.unop.const ⦋0⦌ 0).op :=
    fun c => Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  refine ⟨v, ?_⟩
  refine Eq.trans ?_ ((SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ along) e).trans (SSet.mapπ₀_mk _ _)))
  refine Eq.trans (congrArg SSet.π₀.mk ?_)
    (((SSet.mapπ₀_mk (homotopyFixedPoints.map x) w').symm.trans
      ((congrArg (SSet.mapπ₀ (homotopyFixedPoints.map x)) hw).trans (SSet.mapπ₀_mk _ _))).trans
      (congrArg SSet.π₀.mk ?_))
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    obtain rfl : b = (c.unop.const ⦋0⦌ 0).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    refine (homotopyFixedPoints.precomp_app_val_app v (op ⦋0⦌) _ c _ p).trans ?_
    refine Eq.trans ?_ (homotopyFixedPoints.map_app_val_app x (op ⦋0⦌) w' c _ p).symm
    rw [hc]
    refine Eq.trans ?_ (congrArg (x.1.app c (c.unop.const ⦋0⦌ 0).op)
      (homotopyFixedPoints.map_app_val_app _ (op ⦋0⦌) v c _ p)).symm
    refine (toHomotopyFixedPoints_app_app χ hφ _ _ _).trans ?_
    refine (restrictFramesMap_precomp α ⟨φ, hφ.2.2.1⟩ (F'.comp u) hframe _ _ _).trans ?_
    rfl
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    obtain rfl : b = (c.unop.const ⦋0⦌ 0).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    refine (homotopyFixedPoints.map_app_val_app x (op ⦋0⦌) w c _ p).trans ?_
    refine Eq.trans ?_ (fixedPointsAlong_app_val_app _ _ _ _ _ p).symm
    refine Eq.trans ?_ ((homotopyFixedPoints.precomp_app_val_app u' (op ⦋0⦌) _ c _ _).trans
      (toHomotopyFixedPoints_app_app χ' hφ' _ _ _)).symm
    rw [hc]
    rfl

end Pullback

section Colour

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {B : Type} [TopologicalSpace B]

/-- A tuple painted with one colour. -/
abbrev paint {d m l : ℕ} {k : Fin d → ℕ} (b : B)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 d m k l) :
    StableStrTuple (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 d m k l :=
  StableStrTuple.colour p (fun _ => b) fun _ => continuousOn_const

/-- **Surfaces painted with one colour.** -/
def constantColour (b : B) : planar E ⟶ colouredPlanar E B where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (paint b)
          naturality := fun L L' f => by
            ext p : 3
            exact (StableStrTuple.spatial_colour f.unop.toOrderHom p (fun _ => b)
              (fun _ => continuousOn_const) fun _ => continuousOn_const).symm }
      naturality := fun K K' g => by
        ext L p : 4
        exact (StableStrTuple.reindex_colour (fun i => (g.unop i).toOrderHom) p (fun _ => b)
          fun _ => continuousOn_const).symm }
  naturality m m' f := by
    ext K L p : 6
    exact (StableStrTuple.gamma_colour f.hom.toFun p (fun _ => b) (fun _ => continuousOn_const)
      fun _ => continuousOn_const).symm

/-- The value of painting. -/
theorem constantColour_app (b : B) (m : SegalGamma) (K : (Fin 2 → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ) (p : (((planar E).obj m).obj K).obj c) :
    (((constantColour b).app m).app K).app c p = paint b p :=
  rfl

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  {Q : Type} [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [ContinuousSMul (Matrix.rotationGroup 2) Q] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle 2 E).TotalSpace}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The theory at one colour.** A theory on coloured surfaces of a family of fixed points
restricts on surfaces of one colour to a theory of the member at the vertex. -/
theorem isTheoryOfFixedPoint_constantColour [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (hψ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (W₀ : FiniteGauge.PrincipalBundleB G B) (hne : Nonempty W₀.TotalSpace)
    (hW : ∀ (i : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi i W₀.TotalSpace w))
    (w₀ : W₀.TotalSpace) (v : (nerve (SingleObj G)) _⦋0⦌) :
    letI := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W₀
    letI := CobordismGeneral.StructureGroup.pullbackAction
      (isPrincipalBundle_prodMap B hψ.1 W₀ fun _ _ _ _ => rfl) ColourBase.toProd
    haveI := (isClassifyingReduction_colourFrame B hψ W₀ hne hW).1.continuousSMul
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
    ∀ (H : nerve (SingleObj G) ⟶ homotopyFixedPoints TwoDim.planeRotations
        (symmMonoidalFun (PBordFrGamma 2 2) A).core)
      (T : (symmMonoidalFun (colouredPlanar E B) A).Obj),
      PBordStrGamma.IsTheoryOfFixedPoint
          ((Matrix.rotationGroup.inclusion 2).comp (ContinuousMonoidHom.fst _ G))
          (colourBundle B E) (isClassifyingReduction_colourFrame B hψ W₀ hne hW) T
          (colouredFixedPoint H) →
        PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 2) E hψ
          ((precompCore (constantColour (W₀.proj w₀))).app (op ⦋0⦌) T) (H.app (op ⦋0⦌) v) := by
  let _ := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W₀
  let _ := CobordismGeneral.StructureGroup.pullbackAction
    (isPrincipalBundle_prodMap B hψ.1 W₀ fun _ _ _ _ => rfl)
    (ColourBase.toProd : C(ColourBase X B, X × B))
  have := (isClassifyingReduction_colourFrame B hψ W₀ hne hW).1.continuousSMul
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
  intro H T hT
  let χ' : (Matrix.rotationGroup 2 × G) →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ :=
    (Matrix.rotationGroup.inclusion 2).comp (ContinuousMonoidHom.fst _ G)
  let ρ : Matrix.rotationGroup 2 →ₜ* Matrix.rotationGroup 2 × G :=
    ContinuousMonoidHom.inl _ G
  have hρ : ∀ g, χ' (ρ g) = Matrix.rotationGroup.inclusion 2 g := fun _ => rfl
  have : CompactlyGeneratedSpace X :=
    compactlyGeneratedSpace_of_isClosed_of_t2 fun s hs =>
      (Topology.CWComplex.closed (Set.univ : Set X) s (Set.subset_univ s)).2 fun k j =>
        hs _ (Topology.RelCWComplex.isCompact_closedCell)
  let u : C(Q, ColourTotal B pr W₀) :=
    ⟨fun q => ⟨(ColourBase.mk (pr q) (W₀.proj w₀), (q, w₀)), rfl⟩,
      Continuous.subtype_mk (Continuous.prodMk
        ((ColourBase.continuous_mk (Y := X) continuous_id continuous_const).comp hψ.1.continuous)
        (continuous_id.prodMk continuous_const)) _⟩
  have hu : ∀ (g : Matrix.rotationGroup 2) q, u (g • q) = ρ g • u q := fun g q =>
    Subtype.ext (Prod.ext (congrArg (fun y => ColourBase.mk y (W₀.proj w₀)) (hψ.1.map_smul g q))
      (Prod.ext rfl (by
        change w₀ = MulOpposite.op (1 : G)⁻¹ • w₀
        rw [inv_one, MulOpposite.op_one, one_smul])))
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A χ'
  have key := isTheoryOfFixedPoint_precomp (constantColour (W₀.proj w₀)) ρ hρ hψ
    (isClassifyingReduction_colourFrame B hψ W₀ hne hW) u hu (fun m K c x q => ?_) hT
  · refine (congrArg (PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 2) E hψ _)
      ?_).mp key
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine (fixedPointsAlong_app_val_app _ _ _ _ _ p).trans ?_
    obtain rfl : b = (c.unop.const ⦋0⦌ 0).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    have hval : (H.app c ((nerve (SingleObj G)).map (c.unop.const ⦋0⦌ 0).op v)).1.app c (𝟙 c) p =
        (H.app (op ⦋0⦌) v).1.app c (c.unop.const ⦋0⦌ 0).op p := by
      refine (congrArg (fun a => a.1.app c (𝟙 c) p)
        (NatTrans.naturality_apply H (c.unop.const ⦋0⦌ 0).op v)).trans ?_
      exact congrArg (fun t => (H.app (op ⦋0⦌) v).1.app c t p)
        (Category.comp_id (c.unop.const ⦋0⦌ 0).op :)
    refine Eq.trans ?_ hval
    refine congrArg (fun z => (H.app c z).1.app c (𝟙 c) p) ?_
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine Eq.trans ?_ (v.map_id _).symm
    exact inv_mul_cancel (1 : G)
  · refine Eq.trans ?_ (StableStrTuple.frame_eq_colour
      ((extSing.map ((⟨_, (isClassifyingReduction_colourFrame B hψ W₀ hne hW).2.2.1⟩ :
        C(ColourTotal B pr W₀, _)).comp u)).app c q)
      ((extSing.map (⟨φ, hψ.2.2.1⟩ : C(Q, _))).app c q)
      (ContinuousMap.const _ (W₀.proj w₀)) (fun _ => rfl) x).symm
    exact StableStrTuple.colour_congr _ (fun _ => continuousOn_const) (fun _ => continuousOn_const)
      fun _ _ _ => rfl

/-- **The theory at one colour is oriented.** A theory on coloured surfaces of a family of fixed
points has at surfaces of one colour, up to paths, the values of one oriented theory at the
surfaces with the signs of their frames, which forgets to the member at every vertex. -/
theorem exists_oriented_constantColour [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (hA : IsSymmetricMonoidalComplete A)
    (hψ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (W₀ : FiniteGauge.PrincipalBundleB G B) (hne : Nonempty W₀.TotalSpace)
    (hW : ∀ (i : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi i W₀.TotalSpace w))
    (b : B) :
    letI := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W₀
    letI := CobordismGeneral.StructureGroup.pullbackAction
      (isPrincipalBundle_prodMap B hψ.1 W₀ fun _ _ _ _ => rfl) ColourBase.toProd
    haveI := (isClassifyingReduction_colourFrame B hψ W₀ hne hW).1.continuousSMul
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
    ∀ (H : nerve (SingleObj G) ⟶ homotopyFixedPoints TwoDim.planeRotations
        (symmMonoidalFun (PBordFrGamma 2 2) A).core)
      (T : (symmMonoidalFun (colouredPlanar E B) A).Obj),
      PBordStrGamma.IsTheoryOfFixedPoint
          ((Matrix.rotationGroup.inclusion 2).comp (ContinuousMonoidHom.fst _ G))
          (colourBundle B E) (isClassifyingReduction_colourFrame B hψ W₀ hne hW) T
          (colouredFixedPoint H) →
      ∃ (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
          (Functor.uncurry.obj A)) _⦋0⦌)
        (c : C(OrthonormalFrameB 2 E, Signs 2))
        (hc : ∀ (g : Matrix.orthogonalGroup (Fin 2) ℝ) f, c (g • f) = g • c f),
        (∀ q, c (φ q) = QuotientGroup.mk 1) ∧
        (∀ v, SSet.π₀.mk ((TwoDim.fromFieldModel A).app (op ⦋0⦌)
            ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W)) =
          SSet.π₀.mk ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) (H.app (op ⦋0⦌) v))) ∧
        ∀ (K : (Fin 2 → SimplexCategory)ᵒᵖ) (p : (((planar E).obj (1 : ℕ)).obj K) _⦋0⦌),
          SSet.π₀.mk ((symmMonoidalFun.evalAt A K (paint b p)).app (op ⦋0⦌) T) =
            SSet.π₀.mk ((coherentNat.evalAt (((1 : ℕ), K) : SegalGamma × _)
              (((strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).app
                (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌) p)).app (op ⦋0⦌) W) := by
  let _ := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W₀
  let _ := CobordismGeneral.StructureGroup.pullbackAction
    (isPrincipalBundle_prodMap B hψ.1 W₀ fun _ _ _ _ => rfl)
    (ColourBase.toProd : C(ColourBase X B, X × B))
  have := (isClassifyingReduction_colourFrame B hψ W₀ hne hW).1.continuousSMul
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
  intro H T hT
  obtain ⟨w₀, rfl⟩ := W₀.isQuotientCoveringMap.surjective b
  let v : (nerve (SingleObj G)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)
  have h₁ := isTheoryOfFixedPoint_constantColour (A := A) hψ W₀ hne hW w₀ v H T hT
  obtain ⟨W, b₀, hb₀, hbH, hbv⟩ :=
    Extension.exists_orientedFieldTheory (C := A) hA (H.app (op ⦋0⦌) v)
  obtain ⟨c, hc, hcq⟩ := exists_signClasses hψ
  refine ⟨W, c, hc, hcq, fun v' => ?_, fun K p => ?_⟩
  · rw [show v' = v from ComposableArrows.ext₀ rfl]
    exact hbv
  obtain ⟨u, hu⟩ := isTheoryOfFixedPoint_signPullback hψ c hc hcq W b₀ hb₀
  have e := π₀_mk_eq_of_isTheoryOfFixedPoint E (Matrix.rotationGroup.inclusion 2) hA hψ _ h₁
    ⟨u, hu.trans hbH⟩
  have e₁ : (symmMonoidalFun.evalAt A K p).app (op ⦋0⦌)
      ((precompCore (constantColour (W₀.proj w₀))).app (op ⦋0⦌) T) =
      (symmMonoidalFun.evalAt A K (paint (W₀.proj w₀) p)).app (op ⦋0⦌) T :=
    congrArg (fun t => t.app (op ⦋0⦌) T) (coherentNat.precomp_evalAt
      (Functor.uncurry.map (constantColour (E := E) (W₀.proj w₀)) ▷ _)
      (((1 : ℕ), K) : SegalGamma × _) _)
  refine (congrArg SSet.π₀.mk e₁).symm.trans ?_
  refine (Bridge.π₀_mk_app_eq (symmMonoidalFun.evalAt A K p) e).trans (congrArg SSet.π₀.mk ?_)
  exact congrArg (fun t => t.app (op ⦋0⦌) W) (coherentNat.precomp_evalAt
    (fst _ (CategoryTheory.Prod.snd SegalGamma (Fin 2 → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} 2).obj (zeroIndex 2)) ≫ strToFieldBord E ≫
        fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc))
    (((1 : ℕ), K) : SegalGamma × _) _)

end Colour

end FusionFieldTheory.Stabilise
