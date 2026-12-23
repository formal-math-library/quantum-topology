import Canon.HigherFusion.Ribbon.Proofs.Bead.ChainColours
import Canon.HigherFusion.Ribbon.Proofs.Bead.LabelledStage
import Canon.HigherFusion.Ribbon.Proofs.LastLevels

/-!
# One strand suffices among configurations coloured by chains of zones

The standard strand with a colour is the point at the origin whose chain is the identity of the
`c + 1` zones.  The empty configurations with these strands, attached along the boundary of the
cell of the first two directions, include locally in the configurations coloured by chains: at
each value of the last index this is the statement that one point suffices.

## Main definitions

* `HigherFusion.Bead.strand S c`: the strands.
* `HigherFusion.Bead.emptyChains S c`: the empty configurations.

## Main results

* `HigherFusion.Bead.isLocal_strandStage`: they suffice.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace pathMap labelModel mapPointModel pointFamilyBase)
open TangleGeneral.Local

noncomputable section

namespace HigherFusion.Bead

/-- The chain of a map into the zones. -/
def chainOf {c : ℕ} {Z : SimplexCategory} (θ : Z ⟶ ⦋c⦌) : ZoneChain c Z :=
  ⟨θ.toOrderHom, θ.toOrderHom.monotone⟩

/-- Maps into the zones are chains. -/
theorem bijective_chainOf (c : ℕ) (Z : SimplexCategory) :
    Function.Bijective (chainOf (c := c) (Z := Z)) :=
  ⟨fun _ _ h ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (congrArg Subtype.val h)),
    fun χ ↦ ⟨SimplexCategory.Hom.mk ⟨χ.1, χ.2⟩, rfl⟩⟩

variable (S : Type) [TopologicalSpace S] (c : ℕ)

/-- The label of a colour and a chain: the constant path. -/
def strandLabel (Z : SimplexCategory) :
    C(S × ZoneChain c Z, PathSpace (chainPlane S c Z)) where
  toFun x := ⟨(x, ContinuousMap.const _ (basePoint 0 2 0)), rfl⟩
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _

/-- The labels of the colours with a chain. -/
def strandColour {Z : SimplexCategory} (θ : Z ⟶ ⦋c⦌) : C(S, PathSpace (chainPlane S c Z)) :=
  (strandLabel S c Z).comp ((ContinuousMap.id S).prodMk (ContinuousMap.const S (chainOf θ)))

/-- The cells of the strands: the cell of the first two directions times the simplex of zones,
with colours. -/
abbrev strandCell : Diagram (2 + 1) :=
  (timesLast ⦋c⦌).obj (representable.{0} (cellIndex (2 + 0) 2)) ⋙
    tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop S)

/-- The families of one point at the origin over a value of the last index. -/
def pointAt {Z : SimplexCategory} {J : Fin (2 + 0) → SimplexCategory} {L : SimplexCategoryᵒᵖ}
    (f : J ⟶ cellIndex (2 + 0) 2)
    (u : C(ExtSimplex L.unop.len, PathSpace (chainPlane S c Z))) :
    ((labelModel (chainPlane S c Z)).diagram.obj (op J)).obj L :=
  ((pointMembers (chainPlane S c Z)).app (op J)).app L ((ULift.up f, u) : _ × _)

/-- Selection of intervals in all directions. -/
def chainMap {Z Z' : SimplexCategory} (θ : Z' ⟶ Z) {J J' : Fin (2 + 0) → SimplexCategory}
    (h : J' ⟶ J) :
    (labelModel (chainPlane S c Z)).diagram.obj (op J) ⟶
      (labelModel (chainPlane S c Z')).diagram.obj (op J') :=
  (labelModel (chainPlane S c Z)).diagram.map h.op ≫
    (mapPointModel (π := chainPlane S c Z') (π' := chainPlane S c Z)
      ((ContinuousMap.id S).prodMap (zoneChainMap c θ)) fun _ ↦ rfl).app (op J')

/-- The maps of the configurations coloured by chains. -/
theorem chainColoured_map {K K' : (Fin (2 + 1) → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
    (chainColoured S c).map g = chainMap S c (g.unop 2) ((initFunctor 2).map g.unop) :=
  rfl

/-- Selection of intervals moves the families of one point. -/
theorem chainMap_pointAt {Z Z' : SimplexCategory} (θ : Z' ⟶ Z)
    {J J' : Fin (2 + 0) → SimplexCategory}
    (h : J' ⟶ J) {L : SimplexCategoryᵒᵖ} (f : J ⟶ cellIndex (2 + 0) 2)
    (u : C(ExtSimplex L.unop.len, PathSpace (chainPlane S c Z))) :
    (chainMap S c θ h).app L (pointAt S c f u) =
      pointAt S c (h ≫ f) ((pathMap (π := chainPlane S c Z) (π' := chainPlane S c Z')
          ((ContinuousMap.id S).prodMap (zoneChainMap c θ)) fun _ ↦ rfl).comp u) := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((pointMembers (chainPlane S c Z)).naturality h.op) L) ((ULift.up f, u) : _ × _)
  refine (congrArg (((mapPointModel (π := chainPlane S c Z') (π' := chainPlane S c Z)
    ((ContinuousMap.id S).prodMap (zoneChainMap c θ)) fun _ ↦ rfl).app (op J')).app L)
      e.symm).trans ?_
  exact pointMembers_mapPointModel _ _ (h ≫ f) u

/-- Selection of intervals keeps the empty families. -/
theorem chainMap_emptyMembers {Z Z' : SimplexCategory} (θ : Z' ⟶ Z)
    {J J' : Fin (2 + 0) → SimplexCategory} (h : J' ⟶ J) {L : SimplexCategoryᵒᵖ}
    (I : ((IntN (2 + 0)).obj (op J)).obj L) :
    (chainMap S c θ h).app L (((emptyMembers (chainPlane S c Z)).app (op J)).app L I) =
      ((emptyMembers (chainPlane S c Z')).app (op J')).app L
        (((IntN (2 + 0)).map h.op).app L I) := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((emptyMembers (chainPlane S c Z)).naturality h.op) L) I
  refine (congrArg (((mapPointModel (π := chainPlane S c Z') (π' := chainPlane S c Z)
    ((ContinuousMap.id S).prodMap (zoneChainMap c θ)) fun _ ↦ rfl).app (op J')).app L)
      e.symm).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (emptyMembers_mapPointModel (π := chainPlane S c Z') (π' := chainPlane S c Z)
      ((ContinuousMap.id S).prodMap (zoneChainMap c θ)) fun _ ↦ rfl) (op J')) L) _

/-- The strands at a level. -/
def strandApp (Z : SimplexCategory) (J : Fin (2 + 0) → SimplexCategory) :
    ((representable.{0} (cellIndex (2 + 0) 2)).obj (op J) ⊗
        (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{0} (Z ⟶ ⦋c⦌))) ⊗
          ContinuousMap.yonedaPresheaf extSimplexTop S ⟶
      (labelModel (chainPlane S c Z)).diagram.obj (op J) where
  app L := ↾fun z ↦ pointAt (Z := Z) (J := J) (L := L) S c
    (z.1.1.down : J ⟶ cellIndex (2 + 0) 2)
    ((strandColour S c (z.1.2.down : Z ⟶ ⦋c⦌)).comp (z.2 : C(ExtSimplex L.unop.len, S)))
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦
    NatTrans.naturality_apply ((pointMembers (chainPlane S c Z)).app (op J)) f
      ((z.1.1, (strandColour S c (z.1.2.down : Z ⟶ ⦋c⦌)).comp
        (z.2 : C(ExtSimplex _, S))) : _ × _)

/-- Strands are natural in all directions. -/
theorem chainMap_strandApp {Z Z' : SimplexCategory} (θ : Z' ⟶ Z)
    {J J' : Fin (2 + 0) → SimplexCategory} (h : J' ⟶ J) {L : SimplexCategoryᵒᵖ}
    (f : J ⟶ cellIndex (2 + 0) 2) (τ : Z ⟶ ⦋c⦌) (u : C(ExtSimplex L.unop.len, S)) :
    (chainMap S c θ h).app L
        ((strandApp S c Z J).app L (((ULift.up f, ULift.up τ), u) : _ × _)) =
      (strandApp S c Z' J').app L (((ULift.up (h ≫ f), ULift.up (θ ≫ τ)), u) : _ × _) :=
  chainMap_pointAt S c θ h f _

/-- **The strands**: the points at the origin with a colour and a chain. -/
def strand : strandCell S c ⟶ chainColoured S c where
  app K := strandApp S c (K.unop 2) ((initFunctor 2).obj K.unop)
  naturality K K' g := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact (chainMap_strandApp S c (g.unop 2) ((initFunctor 2).map g.unop) z.1.1.down z.1.2.down
      z.2).symm

/-- **The empty configurations.** -/
def emptyChains : (initFunctor 2).op ⋙ IntN (2 + 0) ⟶ chainColoured S c where
  app K := (emptyMembers (chainPlane S c (K.unop 2))).app (op ((initFunctor 2).obj K.unop))
  naturality K K' g := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun I ↦ ?_
    exact (chainMap_emptyMembers S c (g.unop 2) ((initFunctor 2).map g.unop) I).symm

/-- The boundary of the cells of the strands. -/
abbrev strandBoundaryι :
    (timesLast ⦋c⦌).obj (representableBoundary.{0} (cellIndex (2 + 0) 2)) ⋙
        tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop S) ⟶ strandCell S c :=
  Functor.whiskerRight ((timesLast ⦋c⦌).map (representableBoundaryι.{0} (cellIndex (2 + 0) 2))) _

/-- The first factor of a product with the simplex of zones. -/
def timesLastFst (M : Diagram (2 + 0)) : (timesLast ⦋c⦌).obj M ⟶ (initFunctor 2).op ⋙ M where
  app _ := CartesianMonoidalCategory.fst _ _
  naturality _ _ _ := CartesianMonoidalCategory.tensorHom_fst _ _

/-- The intervals of the boundary of the strands. -/
def strandBase :
    (timesLast ⦋c⦌).obj (representableBoundary.{0} (cellIndex (2 + 0) 2)) ⋙
        tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop S) ⟶
      (initFunctor 2).op ⋙ IntN (2 + 0) :=
  tensorFst _ _ ≫ timesLastFst c _ ≫ Functor.whiskerLeft (initFunctor 2).op
    (representableBoundaryι.{0} (cellIndex (2 + 0) 2) ≫
      representable.desc (Tang.pointIntervals 2 0))

/-- The strands are empty on the boundary of the cell. -/
theorem boundary_strand :
    strandBase S c ≫ emptyChains S c = strandBoundaryι S c ≫ strand S c := by
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun L ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  exact boundary_pointMembers_app (chainPlane S c (K.unop 2))
    (K := op ((initFunctor 2).obj K.unop)) (L := L) z.1.1
    ((strandColour S c z.1.2.down).comp z.2)

/-- Selections compose. -/
theorem chainMap_comp {Z Z' Z'' : SimplexCategory} (θ : Z' ⟶ Z) (θ' : Z'' ⟶ Z')
    {J J' J'' : Fin (2 + 0) → SimplexCategory} (h : J' ⟶ J) (h' : J'' ⟶ J') :
    chainMap S c θ h ≫ chainMap S c θ' h' = chainMap S c (θ' ≫ θ) (h' ≫ h) := by
  let f := fun {W W' : SimplexCategory} (a : W' ⟶ W) ↦ mapPointModel
    (π := chainPlane S c W') (π' := chainPlane S c W)
    ((ContinuousMap.id S).prodMap (zoneChainMap c a)) fun _ ↦ rfl
  have e₁ := (labelModel (chainPlane S c Z)).diagram.map_comp h.op h'.op
  have e₂ := (f θ).naturality h'.op
  simp only [chainMap, Category.assoc]
  rw [op_comp, e₁, Category.assoc]
  refine congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) e₂.symm)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  ext L v : 4
  refine Subtype.ext (funext fun s ↦ TangMember.ext rfl (funext fun e ↦ ?_))
  change (((v.1 s).label e).map _).map _ = ((v.1 s).label e).map _
  rw [Option.map_map]
  rfl

/-- The trivial selection. -/
theorem chainMap_id (Z : SimplexCategory) (J : Fin (2 + 0) → SimplexCategory) :
    chainMap S c (𝟙 Z) (𝟙 J) = 𝟙 _ := by
  rw [chainMap, op_id, CategoryTheory.Functor.map_id, Category.id_comp]
  ext L v : 4
  exact Subtype.ext (funext fun s ↦ TangMember.ext rfl (funext fun e ↦ Option.map_id_apply))

/-- A selection of intervals of the first directions alone. -/
theorem map_eq_chainMap (Z : SimplexCategory) {J J' : Fin (2 + 0) → SimplexCategory} (h : J' ⟶ J) :
    (labelModel (chainPlane S c Z)).diagram.map h.op = chainMap S c (𝟙 Z) h := by
  refine (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_)
  ext L v : 4
  exact Subtype.ext (funext fun s ↦ TangMember.ext rfl (funext fun e ↦ Option.map_id_apply.symm))

/-- Selections along isomorphisms are isomorphisms. -/
theorem isIso_chainMap {Z Z' : SimplexCategory} (θ : Z' ⟶ Z) [IsIso θ]
    {J J' : Fin (2 + 0) → SimplexCategory} (h : J' ⟶ J) [IsIso h] : IsIso (chainMap S c θ h) :=
  ⟨chainMap S c (inv θ) (inv h),
    by rw [chainMap_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, chainMap_id],
    by rw [chainMap_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, chainMap_id]⟩

/-- A multi-index is the beginning of its extension. -/
theorem isIso_initSnoc (Z : SimplexCategory) (d : Fin (2 + 0) → SimplexCategory) :
    IsIso (initSnoc Z d) :=
  (isIso_pi_iff _).2 fun j ↦ by exact (eqToIso (snocFunctor_obj_castSucc Z d j)).isIso_hom

/-- The products with the maps into a simplex are natural in the first factor. -/
theorem timesLastLevel_naturality {N : ℕ} {M M' : Diagram N} (f : M ⟶ M') (v a : SimplexCategory) :
    Functor.whiskerRight f (tensorRight ((Functor.const SimplexCategoryᵒᵖ).obj
        (ULift.{0} (a ⟶ v)))) ≫ LastLevels.timesLastLevel M' v a =
      LastLevels.timesLastLevel M v a ≫
        Functor.whiskerLeft (snocFunctor a).op ((timesLast v).map f) :=
  NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    have h : M.map (initSnoc a d.unop).op ≫ f.app _ =
        f.app _ ≫ M'.map (initSnoc a d.unop).op := f.naturality _
    refine Prod.ext ?_ rfl
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h l) z.1).symm)

section Levels

variable (Z : SimplexCategory)

/-- The configurations over a value of the last index, as a restriction. -/
def levelModel :
    (labelModel (chainPlane S c Z)).diagram ⟶ (snocFunctor Z).op ⋙ chainColoured S c where
  app d := chainMap S c (eqToHom (snocFunctor_obj_last Z d.unop)) (initSnoc Z d.unop)
  naturality d d' g := by
    refine (congrArg (· ≫ _) (map_eq_chainMap S c Z g.unop)).trans
      ((chainMap_comp S c _ _ _ _).trans
      (Eq.trans ?_ ((congrArg (chainMap S c _ _ ≫ ·) (chainColoured_map S c
        ((snocFunctor Z).map g.unop).op)).trans (chainMap_comp S c _ _ _ _)).symm))
    have e := initSnoc_naturality Z g.unop
    have e' : (snocFunctor Z).map g.unop (Fin.last 2) ≫
        eqToHom (snocFunctor_obj_last Z d.unop) = eqToHom (snocFunctor_obj_last Z d'.unop) := by
      rw [snocFunctor_map_last, eqToHom_trans]
    exact (congrArg₂ (fun θ h ↦ chainMap S c θ h) ((Category.comp_id _).trans e'.symm) e.symm)

/-- The intervals over a value of the last index. -/
def levelIntervals : IntN (2 + 0) ⟶ (snocFunctor Z).op ⋙ (initFunctor 2).op ⋙ IntN (2 + 0) where
  app d := (IntN (2 + 0)).map (initSnoc Z d.unop).op
  naturality d d' g := by
    have e : g ≫ (initSnoc Z d'.unop).op =
        (initSnoc Z d.unop).op ≫ ((initFunctor 2).map ((snocFunctor Z).map g.unop)).op :=
      congrArg Quiver.Hom.op (initSnoc_naturality Z g.unop).symm
    exact ((IntN (2 + 0)).map_comp g _).symm.trans
      ((congrArg (fun φ ↦ (IntN (2 + 0)).map φ) e).trans ((IntN (2 + 0)).map_comp _ _))

/-- The colours at a value of the last index: a colour and a chain. -/
def colourChains : (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{0} (Z ⟶ ⦋c⦌)) ⊗
      ContinuousMap.yonedaPresheaf extSimplexTop S ⟶
    ContinuousMap.yonedaPresheaf extSimplexTop (PathSpace (chainPlane S c Z)) where
  app L := ↾fun z ↦ (strandColour S c (z.1.down : Z ⟶ ⦋c⦌)).comp
    (z.2 : C(ExtSimplex L.unop.len, S))

/-- The labels are a colour and a chain. -/
theorem isIso_colourChains : IsIso (colourChains S c Z) := by
  have : ∀ L, IsIso ((colourChains S c Z).app L) := fun L ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · rintro ⟨⟨τ⟩, u⟩ ⟨⟨τ'⟩, u'⟩ h
    have h' := fun s : ExtSimplex L.unop.len ↦
      congrArg (fun v : C(ExtSimplex L.unop.len, PathSpace (chainPlane S c Z)) ↦ (v s).1.1) h
    refine Prod.ext (ULift.ext _ _ ((bijective_chainOf c Z).1
      (congrArg Prod.snd (h' (ExtSimplex.vertex 0))))) ?_
    exact ContinuousMap.ext fun s ↦ congrArg Prod.fst (h' s)
  · intro v
    let v' : C(ExtSimplex L.unop.len, PathSpace (chainPlane S c Z)) := v
    let q : C(PathSpace (chainPlane S c Z), S × ZoneChain c Z) :=
      ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtype_val⟩
    obtain ⟨τ, hτ⟩ := (bijective_chainOf c Z).2 ((q (v' (ExtSimplex.vertex 0))).2)
    refine ⟨(ULift.up τ, ContinuousMap.fst.comp (q.comp v')), ContinuousMap.ext fun s ↦
      Subtype.ext (Prod.ext (Prod.ext rfl ?_)
        (ContinuousMap.ext fun _ ↦
          (TangleGeneral.DimensionZero.subsingleton_normalPlanes 2).elim _ _))⟩
    have : PathConnectedSpace (ExtSimplex L.unop.len) := ExtSimplex.pathConnectedSpace _
    exact hτ.trans (PreconnectedSpace.constant inferInstance
      ((continuous_snd.comp q.continuous).comp v'.continuous))

/-- The colours and chains of the cells over a value of the last index. -/
def levelColours (M : Diagram (2 + 0)) :
    (M ⋙ tensorRight ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{0} (Z ⟶ ⦋c⦌)))) ⋙
        tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop S) ⟶
      M ⋙ tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop
        (PathSpace (chainPlane S c Z))) where
  app d := (α_ (M.obj d) _ _).hom ≫ M.obj d ◁ colourChains S c Z
  naturality d d' g := by
    simp only [Functor.comp_map]
    exact ((associator_naturality_left_assoc _ _ _ _).trans
      (congrArg (_ ≫ ·) (whisker_exchange _ _).symm)).trans (Category.assoc _ _ _).symm

/-- Labels at a value of the last index are colours and chains. -/
theorem isLocal_levelColours (M : Diagram (2 + 0)) : IsLocal (levelColours S c Z M) :=
  isLocal_of_levelwise fun d ↦ by
    have := isIso_colourChains S c Z
    exact (Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_of_isIso ((α_ (M.obj d) _ _).hom ≫ M.obj d ◁ colourChains S c Z))

/-- The cells over a value of the last index. -/
abbrev levelCells (M : Diagram (2 + 0)) :
    (M ⋙ tensorRight ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{0} (Z ⟶ ⦋c⦌)))) ⋙
        tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop S) ⟶
      (snocFunctor Z).op ⋙ (timesLast ⦋c⦌).obj M ⋙
        tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop S) :=
  Functor.whiskerRight (LastLevels.timesLastLevel M ⦋c⦌ Z) _

/-- The cells over a value of the last index are restrictions. -/
theorem isLocal_levelCells (M : Diagram (2 + 0)) : IsLocal (levelCells S c Z M) := by
  have := LastLevels.isIso_timesLastLevel M ⦋c⦌ Z
  exact isLocal_of_isIso _

/-- The strands over a value of the last index are the points with the colours and chains. -/
theorem levelCells_strand :
    levelCells S c Z (representable.{0} (cellIndex (2 + 0) 2)) ≫
        Functor.whiskerLeft (snocFunctor Z).op (strand S c) =
      levelColours S c Z _ ≫ pointMembers (chainPlane S c Z) ≫ levelModel S c Z :=
  NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    (chainMap_strandApp S c (eqToHom (snocFunctor_obj_last Z d.unop)) (initSnoc Z d.unop) (L := L)
      z.1.1.down z.1.2.down z.2).symm)

/-- The empty configurations over a value of the last index. -/
theorem levelIntervals_emptyChains :
    levelIntervals Z ≫ Functor.whiskerLeft (snocFunctor Z).op (emptyChains S c) =
      emptyMembers (chainPlane S c Z) ≫ levelModel S c Z :=
  NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun I ↦
    (chainMap_emptyMembers S c (eqToHom (snocFunctor_obj_last Z d.unop)) (initSnoc Z d.unop)
      (L := L) I).symm)

/-- The boundary of the cells over a value of the last index. -/
theorem levelCells_strandBase :
    levelCells S c Z (representableBoundary.{0} (cellIndex (2 + 0) 2)) ≫
        Functor.whiskerLeft (snocFunctor Z).op (strandBase S c) =
      (levelColours S c Z _ ≫ pointFamilyBase _) ≫ levelIntervals Z :=
  NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((representableBoundaryι.{0} (cellIndex (2 + 0) 2) ≫
        representable.desc (Tang.pointIntervals 2 0)).naturality (initSnoc Z d.unop).op) L) z.1.1))

/-- The boundary of the cells over a value of the last index is kept. -/
theorem levelCells_strandBoundaryι :
    levelCells S c Z (representableBoundary.{0} (cellIndex (2 + 0) 2)) ≫
        Functor.whiskerLeft (snocFunctor Z).op (strandBoundaryι S c) =
      Functor.whiskerRight (Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (2 + 0) 2))
        (tensorRight ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{0} (Z ⟶ ⦋c⦌)))))
          (tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop S)) ≫ levelCells S c Z _ := by
  exact ((Functor.whiskerRight_comp _ _ _).symm.trans (congrArg
    (fun φ ↦ Functor.whiskerRight φ (tensorRight _)) (timesLastLevel_naturality
      (representableBoundaryι.{0} (cellIndex (2 + 0) 2)) ⦋c⦌ Z).symm)).trans
        (Functor.whiskerRight_comp _ _ _)

/-- The boundary of the colours and chains is kept. -/
theorem levelColours_boundaryι :
    Functor.whiskerRight (Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (2 + 0) 2))
        (tensorRight _)) (tensorRight _) ≫ levelColours S c Z _ =
      levelColours S c Z _ ≫ Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (2 + 0) 2))
        (tensorRight _) :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The intervals over a value of the last index are restrictions. -/
theorem isLocal_levelIntervals : IsLocal (levelIntervals Z) :=
  have : ∀ d, IsIso ((levelIntervals Z).app d) := fun d ↦
    have := isIso_initSnoc Z d.unop
    inferInstanceAs (IsIso ((IntN (2 + 0)).map (initSnoc Z d.unop).op))
  have := NatIso.isIso_of_isIso_app (levelIntervals Z)
  isLocal_of_isIso _

/-- The configurations over a value of the last index are restrictions. -/
theorem isLocal_levelModel : IsLocal (levelModel S c Z) :=
  have : ∀ d, IsIso ((levelModel S c Z).app d) := fun d ↦
    have := isIso_initSnoc Z d.unop
    isIso_chainMap S c (eqToHom (snocFunctor_obj_last Z d.unop)) (initSnoc Z d.unop)
  have := NatIso.isIso_of_isIso_app (levelModel S c Z)
  isLocal_of_isIso _

end Levels

/-- A map out of a pushout is local when, read on a third pushout mapped to its span and to the
span of a local map out of a pushout, it is that map. -/
theorem isLocal_of_pushouts {N : ℕ} {P E R T P₁ E₁ R₁ T₁ P₂ E₂ R₂ T₂ D : Diagram N}
    {b : P ⟶ E} {i : P ⟶ R} {l : E ⟶ T} {l' : R ⟶ T} (sq : IsPushout b i l l') [Mono i]
    {b₁ : P₁ ⟶ E₁} {i₁ : P₁ ⟶ R₁} {l₁ : E₁ ⟶ T₁} {l₁' : R₁ ⟶ T₁} (sq₁ : IsPushout b₁ i₁ l₁ l₁')
    [Mono i₁] {b₂ : P₂ ⟶ E₂} {i₂ : P₂ ⟶ R₂} {l₂ : E₂ ⟶ T₂} {l₂' : R₂ ⟶ T₂}
    (sq₂ : IsPushout b₂ i₂ l₂ l₂') [Mono i₂]
    {p₁ : P ⟶ P₁} {q₁ : E ⟶ E₁} {r₁ : R ⟶ R₁} (wb₁ : b ≫ q₁ = p₁ ≫ b₁) (wi₁ : i ≫ r₁ = p₁ ≫ i₁)
    {p₂ : P ⟶ P₂} {q₂ : E ⟶ E₂} {r₂ : R ⟶ R₂} (wb₂ : b ≫ q₂ = p₂ ≫ b₂) (wi₂ : i ≫ r₂ = p₂ ≫ i₂)
    (hp₁ : IsLocal p₁) (hq₁ : IsLocal q₁) (hr₁ : IsLocal r₁) (hp₂ : IsLocal p₂) (hq₂ : IsLocal q₂)
    (hr₂ : IsLocal r₂) {ψ : T₁ ⟶ D} {χ : T₂ ⟶ D} (hχ : IsLocal χ)
    (he : q₁ ≫ l₁ ≫ ψ = q₂ ≫ l₂ ≫ χ) (hr : r₁ ≫ l₁' ≫ ψ = r₂ ≫ l₂' ≫ χ) : IsLocal ψ := by
  have w₁ : b ≫ q₁ ≫ l₁ = i ≫ r₁ ≫ l₁' := by
    rw [reassoc_of% wb₁, sq₁.w, reassoc_of% wi₁]
  have w₂ : b ≫ q₂ ≫ l₂ = i ≫ r₂ ≫ l₂' := by
    rw [reassoc_of% wb₂, sq₂.w, reassoc_of% wi₂]
  have h₁ : IsLocal (sq.desc _ _ w₁) := IsLocal.pushout_map sq sq₁ wb₁ wi₁
    (sq.inl_desc _ _ _) (sq.inr_desc _ _ _) hp₁ hq₁ hr₁
  have h₂ : IsLocal (sq.desc _ _ w₂) := IsLocal.pushout_map sq sq₂ wb₂ wi₂
    (sq.inl_desc _ _ _) (sq.inr_desc _ _ _) hp₂ hq₂ hr₂
  refine IsLocal.of_comp_left h₁ ((congrArg IsLocal ?_).mp (h₂.comp hχ))
  apply sq.hom_ext
  · rw [sq.inl_desc_assoc, sq.inl_desc_assoc, Category.assoc, Category.assoc, he]
  · rw [sq.inr_desc_assoc, sq.inr_desc_assoc, Category.assoc, Category.assoc, hr]

/-- **The empty configurations and the standard strands suffice**: they include locally in the
configurations coloured by chains of zones. -/
theorem isLocal_strandStage :
    IsLocal (pushout.desc (emptyChains S c) (strand S c) (boundary_strand S c)) := by
  refine isLocal_of_lastLevels _ fun a ↦ ?_
  let Z := a.unop
  let W := (Functor.whiskeringLeft _ _ SSet.{0}).obj (snocFunctor (N := 2) Z).op
  let H := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{0} (Z ⟶ ⦋c⦌))
  let Q := ContinuousMap.yonedaPresheaf extSimplexTop S
  let P := ContinuousMap.yonedaPresheaf extSimplexTop (PathSpace (chainPlane S c Z))
  let r : Diagram (2 + 0) := representable.{0} (cellIndex (2 + 0) 2)
  let j := representableBoundaryι.{0} (cellIndex (2 + 0) 2)
  have := mono_whiskerRight j H
  have := mono_whiskerRight (Functor.whiskerRight j (tensorRight H)) Q
  have := mono_whiskerRight j P
  have := mono_whiskerRight ((timesLast ⦋c⦌).map j) Q
  have : Mono (W.map (strandBoundaryι S c)) :=
    mono_of_injective _ fun d l ↦ injective_app_of_mono (strandBoundaryι S c) _ l
  let ψ := pushout.desc (emptyChains S c) (strand S c) (boundary_strand S c)
  have hψ₀ : W.map (pushout.inl (strandBase S c) (strandBoundaryι S c)) ≫ W.map ψ =
      W.map (emptyChains S c) :=
    (W.map_comp _ _).symm.trans
      (congrArg (fun φ ↦ W.map φ) (pushout.inl_desc _ _ (boundary_strand S c)))
  have hψ₁ : W.map (pushout.inr (strandBase S c) (strandBoundaryι S c)) ≫ W.map ψ =
      W.map (strand S c) :=
    (W.map_comp _ _).symm.trans
      (congrArg (fun φ ↦ W.map φ) (pushout.inr_desc _ _ (boundary_strand S c)))
  change IsLocal (W.map ψ)
  refine isLocal_of_pushouts
    (IsPushout.of_hasPushout (levelColours S c Z _ ≫ pointFamilyBase P)
      (Functor.whiskerRight (Functor.whiskerRight j (tensorRight H)) (tensorRight Q)))
    ((IsPushout.of_hasPushout (strandBase S c) (strandBoundaryι S c)).map W)
    (IsPushout.of_hasPushout (pointFamilyBase P) (Functor.whiskerRight j (tensorRight P)))
    (levelCells_strandBase S c Z).symm (levelCells_strandBoundaryι S c Z).symm
    (p₂ := levelColours S c Z _) (q₂ := 𝟙 _) (Category.comp_id _) (levelColours_boundaryι S c Z)
    (isLocal_levelCells S c Z _) (isLocal_levelIntervals Z) (isLocal_levelCells S c Z r)
    (isLocal_levelColours S c Z _) (isLocal_of_isIso _) (isLocal_levelColours S c Z r)
    ((isLocal_memberStageOne (chainPlane S c Z)).comp (isLocal_levelModel S c Z)) ?_ ?_
  · exact ((congrArg (levelIntervals Z ≫ ·) hψ₀).trans (levelIntervals_emptyChains S c Z)).trans
      (((congrArg (· ≫ levelModel S c Z) (pushout.inl_desc _ _ _)).symm.trans
        (Category.assoc _ _ _)).trans (Category.id_comp _).symm)
  · exact ((congrArg (levelCells S c Z r ≫ ·) hψ₁).trans (levelCells_strand S c Z)).trans
      (congrArg (levelColours S c Z r ≫ ·) ((congrArg (· ≫ levelModel S c Z)
        (pushout.inr_desc _ _ _)).symm.trans (Category.assoc _ _ _)))

end HigherFusion.Bead
