/-
The singular presheaf of pictures into the point on boxes as families over the parameters.
-/
import Canon.HigherFusion.Ribbon.Proofs.BoxLifts
import Canon.HigherFusion.Ribbon.Proofs.PictureTangle
import Canon.HigherFusion.Ribbon.Proofs.SingularPresheaf
import Canon.Lemmas.HigherFusion.Ribbon.FramedDiagram

/-!
# Families of pictures into the point on boxes

A natural family of pictures into the cell of one point over a box is the same as a family of
sections of the pictures over its parameters, by the restricted cells.  Taking framed tangles
gives a natural map to the diagram of framed tangles that lies over the map from pictures to
tangles by preimages of the point, and it is a levelwise weak equivalence as soon as the framed
tangles of pictures are a homotopy equivalence over the parameters.

## Main definitions

* `HigherFusion.pointPictures`: the pictures into the cell of one point, on boxes.
* `HigherFusion.singularToSections J`: natural families as sections over the parameters.
* `HigherFusion.singularToFramedTangles`: the map to the diagram of framed tangles.

## Main results

* `HigherFusion.singularUnit_toFramedTangles_forget`
* `HigherFusion.isWeakEquivalence_singularToFramedTangles`
-/

open CategoryTheory Simplicial Opposite HigherBord Set
open Canon (mapSpace)

noncomputable section

namespace HigherFusion

/-- The pictures into the cell of one point, on boxes. -/
abbrev pointPictures : BoxCellᵒᵖ ⥤ SSet.{0} :=
  BoxCell.toPicture.op ⋙ mapSpace.corep (op (PictureCell.mk pointCell))

variable {J : Cell} {p q : ℕ}

/-- The inclusion of a further restricted cell as an operator of cells. -/
def restrictStep (θ : Fin (p + 1) →o Fin (J.dim + 1)) (α : Fin (q + 1) →o Fin (p + 1)) :
    @Quiver.Hom BoxCell _ (J.restrictParam (θ.comp α)) (J.restrictParam θ) :=
  ⟨(α, fun _ => OrderHom.id), fun i j s => by
    change (J.I i).a j (ExtSimplex.map θ (ExtSimplex.map α s)) ≤
        (J.I i).a j (ExtSimplex.map (θ ∘ α) s) ∧
      (J.I i).b j (ExtSimplex.map (θ ∘ α) s) ≤
        (J.I i).b j (ExtSimplex.map θ (ExtSimplex.map α s))
    exact ⟨le_of_eq (congrArg ((J.I i).a j) (ExtSimplex.map_comp α θ s).symm),
      le_of_eq (congrArg ((J.I i).b j) (ExtSimplex.map_comp α θ s))⟩⟩

/-- The factor of an operator through the restriction of its target along its parameters. -/
def operatorFactor {K L : BoxCell} (e : K ⟶ L) (θ : Fin (K.cell.dim + 1) →o Fin (L.cell.dim + 1))
    (h : θ = e.1.1) : @Quiver.Hom BoxCell _ K (L.cell.restrictParam θ) :=
  ⟨(OrderHom.id, e.1.2), fun i j s => by
    subst h
    change (L.cell.I i).a _ (ExtSimplex.map e.1.1 (ExtSimplex.map id s)) ≤ _ ∧
      _ ≤ (L.cell.I i).b _ (ExtSimplex.map e.1.1 (ExtSimplex.map id s))
    rw [ExtSimplex.map_id]
    exact e.2 i j s⟩

/-- The picture at a simplex of a family lies over its parameters. -/
theorem SectionFamily.picture_param {n : ℕ} (σ : SectionFamily (pictureProj J) n) (p : ℕ)
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) (η : Fin (p + 1) →o Fin (n + 1)) :
    (σ.1 p θ η).param = θ :=
  congrArg SimplexCategory.Hom.toOrderHom
    (SSet.stdSimplex.objEquiv.symm.injective (σ.2.1 p θ η))

/-- The factors through restricted cells of a composite operator. -/
theorem operatorFactor_step {K L N : BoxCell} (d : N ⟶ K) (e : K ⟶ L)
    {s : PictureSimplex L.cell K.cell.dim} (hs : s.param = e.1.1)
    {s' : PictureSimplex L.cell N.cell.dim} (h : s.restrict d.1.1 = s')
    (hs' : s'.param = (d ≫ e).1.1) :
    BoxCell.toPicture.map (operatorFactor (d ≫ e) s'.param hs') ≫ s'.picture =
      BoxCell.toPicture.map d ≫
        BoxCell.toPicture.map (operatorFactor e s.param hs) ≫ s.picture := by
  subst h
  have he : operatorFactor (d ≫ e) (s.param.comp d.1.1) hs' ≫ restrictStep s.param d.1.1 =
      d ≫ operatorFactor e s.param hs :=
    Subtype.ext (Prod.ext rfl rfl)
  change BoxCell.toPicture.map (operatorFactor (d ≫ e) (s.param.comp d.1.1) hs') ≫
    BoxCell.toPicture.map (restrictStep s.param d.1.1) ≫ s.picture = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ s.picture) ((BoxCell.toPicture.map_comp _ _).symm.trans
      ((congrArg BoxCell.toPicture.map he).trans (BoxCell.toPicture.map_comp _ _)))).trans
        (Category.assoc _ _ _))

/-- The pictures of a natural family over the restricted cells. -/
def familyOfSingular {J : BoxCellᵒᵖ} {n : SimplexCategoryᵒᵖ}
    (σ : SingularSimplex boxParam pointPictures J n) :
    SectionFamily (pictureProj J.unop.cell) n.unop.len :=
  ⟨fun _ θ η =>
    ⟨θ, (σ.app (restrictOperator J.unop.cell θ).op (SimplexCategory.Hom.mk η)).unop⟩,
    fun _ _ _ => rfl, fun _ _ α θ η => congrArg (PictureSimplex.mk (θ.comp α))
      (congrArg Quiver.Hom.unop (σ.naturality (restrictStep θ α).op
        (restrictOperator J.unop.cell θ).op (SimplexCategory.Hom.mk η))).symm⟩

/-- A family of sections gives a natural family by the factors through restricted cells. -/
def singularOfFamily {J : BoxCellᵒᵖ} {n : SimplexCategoryᵒᵖ}
    (τ : SectionFamily (pictureProj J.unop.cell) n.unop.len) :
    SingularSimplex boxParam pointPictures J n where
  app {K} f q := (BoxCell.toPicture.map (operatorFactor f.unop
      (τ.1 K.unop.cell.dim f.unop.1.1 q.toOrderHom).param (τ.picture_param _ _ _)) ≫
    (τ.1 K.unop.cell.dim f.unop.1.1 q.toOrderHom).picture).op
  naturality g f q := congrArg Quiver.Hom.op
    (operatorFactor_step g.unop f.unop (τ.picture_param _ _ _)
      (τ.2.2 _ _ g.unop.1.1 f.unop.1.1 q.toOrderHom) _)

/-- A natural family is determined by its pictures over the restricted cells. -/
theorem singularOfFamily_familyOfSingular {J : BoxCellᵒᵖ} {n : SimplexCategoryᵒᵖ}
    (σ : SingularSimplex boxParam pointPictures J n) :
    singularOfFamily (familyOfSingular σ) = σ := by
  refine SingularSimplex.ext' fun K f q => ?_
  let d := operatorFactor f.unop f.unop.1.1 rfl
  have hf : (restrictOperator J.unop.cell f.unop.1.1).op ≫ d.op = f :=
    Quiver.Hom.unop_inj (Subtype.ext (Prod.ext rfl rfl))
  have h := σ.naturality d.op (restrictOperator J.unop.cell f.unop.1.1).op
    (SimplexCategory.Hom.mk q.toOrderHom)
  rw [hf] at h
  exact h.symm.trans (congrArg (σ.app f) (Category.id_comp q))

/-- A picture over a restricted cell factors through it trivially. -/
theorem mk_operatorFactor_restrictOperator {θ : Fin (p + 1) →o Fin (J.dim + 1)}
    (s : PictureSimplex J p) (h : s.param = θ) :
    (⟨θ, BoxCell.toPicture.map
        (operatorFactor (restrictOperator J θ) s.param h) ≫ s.picture⟩ : PictureSimplex J p) =
      s := by
  subst h
  have he : operatorFactor (restrictOperator J s.param) s.param rfl = 𝟙 _ :=
    Subtype.ext (Prod.ext rfl rfl)
  exact congrArg (PictureSimplex.mk s.param)
    ((congrArg (fun f => BoxCell.toPicture.map f ≫ s.picture) he).trans
      ((congrArg (· ≫ s.picture) (BoxCell.toPicture.map_id _)).trans (Category.id_comp _)))

/-- The pictures over the restricted cells determine the family of sections. -/
theorem familyOfSingular_singularOfFamily {J : BoxCellᵒᵖ} {n : SimplexCategoryᵒᵖ}
    (τ : SectionFamily (pictureProj J.unop.cell) n.unop.len) :
    familyOfSingular (singularOfFamily (J := J) (n := n) τ) = τ :=
  SectionFamily.ext' fun p θ η =>
    mk_operatorFactor_restrictOperator (τ.1 p θ η) (τ.picture_param p θ η)

/-- Natural families of pictures into the point as sections over the parameters. -/
def singularToSections (J : BoxCellᵒᵖ) :
    singularObj boxParam pointPictures J ⟶ sectionFamilies (pictureProj J.unop.cell) where
  app _ := TypeCat.ofHom familyOfSingular
  naturality _ _ _ := rfl

/-- Natural families of pictures are the sections over the parameters. -/
theorem isIso_singularToSections (J : BoxCellᵒᵖ) : IsIso (singularToSections J) := by
  have : ∀ n, IsIso ((singularToSections J).app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨Function.LeftInverse.injective singularOfFamily_familyOfSingular,
      fun τ => ⟨singularOfFamily τ, familyOfSingular_singularOfFamily τ⟩⟩
  exact NatIso.isIso_of_isIso_app _

variable {K : Cell}

/-- The framed tangle of the part of a picture in a smaller box. -/
theorem PictureSimplex.framedTangle_pull (e : @Quiver.Hom BoxCell _ K J)
    (θ : Fin (p + 1) →o Fin (K.dim + 1))
    (P : PictureCell.mk (J.restrictParam (e.1.1.comp θ)) ⟶ PictureCell.mk pointCell) :
    (⟨θ, BoxCell.toPicture.map (operatorFactor
        (restrictOperator K θ ≫ e) (e.1.1.comp θ) rfl) ≫ P⟩ :
        PictureSimplex K p).framedTangle =
      (⟨e.1.1.comp θ, P⟩ : PictureSimplex J p).framedTangle.pull e θ rfl := by
  set d := operatorFactor (restrictOperator K θ ≫ e) (e.1.1.comp θ) rfl
  let a : PictureSimplex J p := ⟨e.1.1.comp θ, P⟩
  let b : PictureSimplex K p := ⟨θ, BoxCell.toPicture.map d ≫ P⟩
  change b.framedTangle = a.framedTangle.pull e θ rfl
  let D : TubeMap (K.restrictParam θ) (J.restrictParam (e.1.1.comp θ)) :=
    (BoxCell.toPicture.map d).tube
  have htarget : ∀ {x : SpacePoint p}, x ∈ D.U → D.toTarget x = x := fun {x} hx =>
    Prod.ext (indicator_of_mem hx _) (ExtSimplex.map_id x.2)
  have hbU : ∀ x, x ∈ b.picture.tube.U ↔
      x ∈ boxFamily (K.restrictParam θ).I ∧ x ∈ a.picture.tube.U := fun x => by
    refine ⟨fun h => ⟨h.1.1, (congrArg (· ∈ a.picture.tube.U) (htarget h.1)).mp h.2⟩,
      fun ⟨hb, ha⟩ => ?_⟩
    have hD : x ∈ D.U := by
      refine ⟨hb, ?_⟩
      exact (congrArg (fun y : SpacePoint p => y ∈ (J.restrictParam (e.1.1.comp θ)).tubeSpace)
        (Prod.ext rfl (ExtSimplex.map_id x.2) : ((x.1, ExtSimplex.map
          (OrderHom.id : Fin (p + 1) →o Fin (p + 1)) x.2) : SpacePoint p) = x)).mpr
            (a.picture.tube.subset ha)
    exact ⟨hD, (congrArg (· ∈ a.picture.tube.U) (htarget hD)).mpr ha⟩
  have hψ : ∀ x ∈ b.picture.tube.U, b.picture.tube.ψ x = a.picture.tube.ψ x := fun x hx =>
    (TubeMap.compMap_of_mem _ _ hx).trans (congrArg a.picture.tube.ψ (htarget hx.1))
  have hframe : ∀ x ∈ b.picture.tube.U, b.pushedFrame x = a.pushedFrame x := fun x hx => by
    funext t
    have h : b.picture.frame x t = a.picture.frame x t := by
      refine (Picture.compFrame_of_mem _ _ hx t).trans ?_
      change _ * D.U.indicator (1 : SpacePoint p → unitInterval →
        Matrix (Fin 3) (Fin 3) ℝ) x t = _
      exact (congrArg₂ (· * ·) (congrArg (fun y => a.picture.frame y t) (htarget hx.1))
        (congrFun (indicator_of_mem hx.1 (1 : SpacePoint p → unitInterval →
          Matrix (Fin 3) (Fin 3) ℝ)) t)).trans (mul_one _)
    exact congrArg (fun A => pushThird A (1 - (t : ℝ))) h
  have hover : ∀ x : SpacePoint p, x ∈ boxFamily (K.restrictParam θ).I →
      x ∈ a.picture.tube.U → TubeMap.over θ ((0, x) : Total 0 3 p) ∈
        (CellOperator.tube (J := K) (K := J) e).U := fun x hb ha => by
    refine ⟨hb, ?_⟩
    have h : ((x.1, ExtSimplex.map (e.1.1.comp θ) x.2) : SpacePoint J.dim) ∈ J.tubeSpace :=
      a.picture.tube.subset ha
    rwa [OrderHom.comp_coe, ExtSimplex.map_comp] at h
  have hmem : ∀ x, x ∈ b.tangle.points ↔ x ∈ (a.tangle.pull e θ rfl).points := fun x => by
    rw [b.mem_tangle]
    constructor
    · rintro ⟨hx, h0⟩
      have hU := hover x ((hbU x).1 hx).1 ((hbU x).1 hx).2
      have ha : x ∈ a.tangle.points := a.mem_tangle.2 ⟨((hbU x).1 hx).2, by
        rw [← h0]
        exact funext fun i : Fin 2 => congrFun (hψ x hx).symm i.castSucc⟩
      exact ⟨hU, (congrArg (· ∈ a.tangle.tangle.M)
        (CellOperator.imagePoint_tube e θ hU)).mpr ha⟩
    · intro hx
      obtain ⟨ha, h0⟩ := a.mem_tangle.1 (TangleSimplex.points_pull_subset e θ a.tangle rfl hx)
      have hb := (hbU x).2 ⟨hx.1.1, ha⟩
      exact ⟨hb, (funext fun i : Fin 2 => congrFun (hψ x hb) i.castSucc).trans h0⟩
  have htangle : b.tangle = a.tangle.pull e θ rfl := by
    refine TangleSimplex.ext' rfl (OrientedTangSimplex.ext_normal (PBordSimplex.ext
      (b.tangle.tangle_I.trans (a.tangle.pull e θ rfl).tangle_I.symm) ?_) ?_)
    · ext ⟨z, x⟩
      obtain rfl : z = 0 := Subsingleton.elim _ _
      exact hmem x
    · rintro ⟨z, x⟩ hx
      obtain rfl : z = 0 := Subsingleton.elim _ _
      have hb := (b.mem_tangle.1 hx).1
      refine (b.tangle_normal hx).trans ?_
      refine Eq.trans ?_ (CellOperator.pullback_normal_tube e θ a.tangle.tangle
        a.tangle.tangle_I ((hmem x).1 hx)).symm
      refine Eq.trans ?_ (a.tangle_normal
        (TangleSimplex.points_pull_subset e θ a.tangle rfl ((hmem x).1 hx))).symm
      refine congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ =>
        planeRows (LinearMap.toMatrix' L.toLinearMap)) (Filter.EventuallyEq.fderiv_eq ?_)
      filter_upwards [(b.picture.tube.isOpen.preimage
        (continuous_id.prodMk continuous_const)).mem_nhds
          (show x.1 ∈ (fun y => (y, x.2)) ⁻¹' b.picture.tube.U from hb)] with y hy
      exact hψ (y, x.2) hy
  refine FramedTangleSimplex.ext' htangle ?_ (funext fun x => ?_)
  · refine ContinuousMap.ext fun s => ?_
    change P.rot (ExtSimplex.map id s) * 1 = P.rot s
    exact (mul_one _).trans (congrArg P.rot (ExtSimplex.map_id s))
  · change b.tangle.points.indicator b.pushedFrame x = (a.tangle.pull e θ rfl).points.indicator
      (a.tangle.points.indicator a.pushedFrame) x
    by_cases hx : x ∈ b.tangle.points
    · rw [indicator_of_mem hx, indicator_of_mem ((hmem x).1 hx),
        indicator_of_mem (TangleSimplex.points_pull_subset e θ a.tangle rfl ((hmem x).1 hx))]
      exact hframe x (b.mem_tangle.1 hx).1
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx ((hmem x).2 h)]

/-- The framed tangles of natural families of pictures into the point. -/
def singularToFramedTangles : singularPresheaf boxParam pointPictures ⟶ framedTangleDiagram where
  app J := singularToSections J ≫
    sectionMap (pictureTangle J.unop.cell) (pictureTangle_proj _)
  naturality {J K} g := by
    ext n σ : 4
    refine SectionFamily.ext' fun p θ η => ?_
    let d := operatorFactor (restrictOperator K.unop.cell θ ≫ g.unop) (g.unop.1.1.comp θ) rfl
    have hf : (restrictOperator J.unop.cell (g.unop.1.1.comp θ)).op ≫ d.op =
        g ≫ (restrictOperator K.unop.cell θ).op :=
      Quiver.Hom.unop_inj (Subtype.ext (Prod.ext rfl rfl))
    have h := (congrArg (fun f : J ⟶ op (show BoxCell from K.unop.cell.restrictParam θ) =>
      SingularSimplex.app σ f (SimplexCategory.Hom.mk η)) hf).symm.trans
      (SingularSimplex.naturality σ d.op
        (restrictOperator J.unop.cell (g.unop.1.1.comp θ)).op (SimplexCategory.Hom.mk η))
    exact (congrArg (fun Q => (⟨θ, Q⟩ : PictureSimplex K.unop.cell p).framedTangle)
      (congrArg Quiver.Hom.unop h)).trans
        (PictureSimplex.framedTangle_pull g.unop θ _)

/-- A tangle in the strand region of a restricted cell is its part there. -/
theorem pullback_restrictOperator (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (σ : OrientedTangSimplex J.len p) (hσ : σ.I = fun i => (J.I i).spatial θ)
    (hM : ∀ x ∈ σ.M, TubeMap.over θ x ∈ J.tubeSpace) :
    OrientedTangSimplex.pullback (CellOperator.tube (J := J.restrictParam θ) (K := J)
      (restrictOperator J θ)) OrderHom.id σ hσ = σ := by
  let e : CellOperator (J.restrictParam θ) J := restrictOperator J θ
  have hover : ∀ x : Total 0 3 p,
      TubeMap.over (J := J.restrictParam θ) OrderHom.id x = x.2 :=
    fun x => Prod.ext rfl (ExtSimplex.map_id x.2.2)
  have hU : ∀ x ∈ σ.M, TubeMap.over (J := J.restrictParam θ) OrderHom.id x ∈ e.tube.U := by
    intro x hx
    rw [hover]
    refine ⟨?_, hM x hx⟩
    have h := σ.subset_box x hx
    rw [hσ] at h
    exact h
  have hmem : ∀ x, x ∈ (OrientedTangSimplex.pullback e.tube OrderHom.id σ hσ).M ↔ x ∈ σ.M :=
    fun x => by
    refine ⟨fun h => ?_, fun h => ⟨hU x h, ?_⟩⟩
    · exact (congrArg (· ∈ σ.M) (e.imagePoint_tube OrderHom.id h.1)).mp h.2
    · exact (congrArg (· ∈ σ.M) (e.imagePoint_tube OrderHom.id (hU x h))).mpr h
  refine OrientedTangSimplex.ext_normal (PBordSimplex.ext ?_ (Set.ext hmem)) fun x hx =>
    e.pullback_normal_tube OrderHom.id σ hσ hx
  rw [hσ]
  exact funext fun i => IntSimplex.spatial_id _

/-- On constant families the framed tangles lie over the preimages of the point. -/
theorem singularUnit_toFramedTangles_forget :
    singularUnit boxParam pointPictures ≫ singularToFramedTangles ≫ framedTangleForget =
      Functor.whiskerLeft BoxCell.toPicture.op
        (elementMap (Picture.forget.op ⋙ OrientedTang.onCells) (op (PictureCell.mk pointCell))
          OrientedTang.onCells.point) := by
  ext J n x : 6
  refine TangleFamily.ext' fun p θ η => ?_
  let P : Picture J.unop.cell pointCell := Quiver.Hom.unop x
  change tubePoint ((CellOperator.tube (J := J.unop.cell.restrictParam θ) (K := J.unop.cell)
      (restrictOperator J.unop.cell θ)).comp P.tube) =
    OrientedTangSimplex.pullback P.tube θ (OrientedTangSimplex.point p) rfl
  refine (OrientedTangSimplex.pullback_comp _ _ OrderHom.id _ _ rfl).trans ?_
  exact pullback_restrictOperator θ _ rfl fun y hy => P.tube.subset hy.1

/-- **Natural families of pictures into the point are framed tangles up to weak equivalence** as
soon as the framed tangles of pictures are a homotopy equivalence over the parameters. -/
theorem isWeakEquivalence_singularToFramedTangles
    (hh : ∀ J : Cell, IsFibreHomotopyEquivalence (pictureProj J) (framedTangleProj J)
      (pictureTangle J)) (J : BoxCellᵒᵖ) :
    HigherCat.IsWeakEquivalence (singularToFramedTangles.app J) := by
  have := isIso_singularToSections J
  exact (HigherCat.isWeakEquivalence_of_isIso (singularToSections J)).comp
    (hh J.unop.cell).isWeakEquivalence_sectionMap

end HigherFusion

end
