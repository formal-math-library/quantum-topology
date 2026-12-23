import Canon.HigherFusion.Ribbon.Proofs.BoxIndex
import Canon.HigherFusion.Ribbon.Proofs.FramedComparison
import Canon.HigherFusion.Ribbon.Proofs.TangleComparison
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance
import Canon.Lemmas.HigherFusion.Ribbon.FramedDiagram
import Canon.Lemmas.HigherFusion.Ribbon.ValuePath

/-!
# Framed tangles in cells and framed tangles with any intervals

As tangles in cells are compared with tangles at their multi-indices, so are framed ones, with the
paths of frames carried along, over the comparison of tangles.  So a space indexed by numbers of
intervals that does not see the frames of tangles with any intervals does not see those of the
tangles in cells.

## Main definitions

* `HigherFusion.aroundFramedDiagram`: families of framed tangles around the cells.
* `HigherFusion.cutFramed`: cutting them down to the cells.

## Main results

* `HigherFusion.isWeakEquivalence_cutFramed`, `HigherFusion.isWeakEquivalence_aroundFramedInclusion`
* `HigherFusion.isWeakEquivalence_precomp_framedTangleForget`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat Set
open TangleGeneral.Labels

noncomputable section

namespace HigherFusion

/-- A square with levelwise weak equivalences `f`, `f'` from `g` to `g'`: transformations into a
diagram of Kan complexes invert `g` as soon as they invert `g'`. -/
theorem isWeakEquivalence_precomp_of_square {D : Type} [SmallCategory D]
    {A B A' B' G : D ⥤ SSet.{0}} {f : A ⟶ A'} {f' : B ⟶ B'} {g : A ⟶ B} {g' : A' ⟶ B'}
    (w : f ≫ g' = g ≫ f') (hf : ∀ d, IsWeakEquivalence (f.app d))
    (hf' : ∀ d, IsWeakEquivalence (f'.app d)) (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    IsWeakEquivalence (coherentNat.precomp g G) ↔ IsWeakEquivalence (coherentNat.precomp g' G) := by
  have hF := coherentNat.isWeakEquivalence_precomp f hf hG
  have hF' := coherentNat.isWeakEquivalence_precomp f' hf' hG
  have e : coherentNat.precomp g' G ≫ coherentNat.precomp f G =
      coherentNat.precomp f' G ≫ coherentNat.precomp g G := by
    rw [← coherentNat.precomp_comp, w, coherentNat.precomp_comp]
  exact ⟨fun h => hF.of_comp_right (e ▸ hF'.comp h), fun h => hF'.of_comp_left (e ▸ h.comp hF)⟩

/-- The map of families over parameters of a map of diagrams. -/
def parameterMap {C : Type} [SmallCategory C] (p : C ⥤ SimplexCategory)
    {X X' : Cᵒᵖ ⥤ SSet.{0}} (f : X ⟶ X') : parameterDiagram p X ⟶ parameterDiagram p X' where
  app J :=
    { app := fun _ => TypeCat.ofHom (ParameterFamily.map (f.app J) OrderHom.id)
      naturality := fun _ _ _ => rfl }
  naturality _ _ g := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    ParameterFamily.ext' fun _ _ _ =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality g) _) _

namespace FramedLabelled

variable {J : Cell} {p q : ℕ}

/-- A framed tangle with the intervals of a restricted cell, as one in the cell. -/
def inCell (θ : Fin (p + 1) →o Fin (J.dim + 1)) (a : FramedLabelled J.len p)
    (h : a.tangle.I = fun i => (J.I i).spatial θ) : FramedTangleSimplex J p :=
  ⟨⟨θ, OrientedTangSimplex.ofLabelled a.tangle, h⟩, a.rot, a.frame, a.isFrame⟩

/-- It depends on the framed tangle alone. -/
theorem inCell_congr {θ : Fin (p + 1) →o Fin (J.dim + 1)} {a b : FramedLabelled J.len p}
    (h : a = b) (ha : a.tangle.I = fun i => (J.I i).spatial θ)
    (hb : b.tangle.I = fun i => (J.I i).spatial θ) : a.inCell θ ha = b.inCell θ hb := by
  subst h
  rfl

/-- A framed tangle in a cell, with its intervals. -/
def ofCell (s : FramedTangleSimplex J p) : FramedLabelled J.len p where
  tangle := s.tangle.toLabelled
  rot := s.rot
  frame := s.frame
  isFrame := by
    rw [show normalAt s.tangle.toLabelled = fun x => s.tangle.normal (0, x) from
      congrArg (fun σ : OrientedTangSimplex J.len p => fun x => σ.normal (0, x))
        (OrientedTangSimplex.ofLabelled_toLabelled s.tangle)]
    exact s.isFrame

/-- Framed tangles in cells restrict. -/
theorem inCell_restrict (α : Fin (q + 1) →o Fin (p + 1)) (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (a : FramedLabelled J.len p) (h : a.tangle.I = fun i => (J.I i).spatial θ)
    {a' : FramedLabelled J.len q} (e : a.spatial α = a')
    (h' : a'.tangle.I = fun i => (J.I i).spatial (θ.comp α)) :
    (a.inCell θ h).restrict α = a'.inCell (θ.comp α) h' := by
  subst e
  refine FramedTangleSimplex.ext' (TangleSimplex.ext' rfl ?_) rfl rfl
  refine OrientedTangSimplex.labelledEquiv.injective
    ((OrientedTangSimplex.toLabelled_spatial α _).trans ?_)
  change _ = OrientedTangSimplex.toLabelled (OrientedTangSimplex.ofLabelled _)
  rw [OrientedTangSimplex.toLabelled_ofLabelled]
  exact congrArg (LabelledSimplex.spatial α) (OrientedTangSimplex.toLabelled_ofLabelled a.tangle)

/-- Framed tangles read from cells restrict. -/
theorem ofCell_restrict (α : Fin (q + 1) →o Fin (p + 1)) {s : FramedTangleSimplex J p}
    {s' : FramedTangleSimplex J q} (e : s.restrict α = s') :
    (ofCell s).spatial α = ofCell s' := by
  subst e
  exact ext' (OrientedTangSimplex.toLabelled_spatial α s.tangle).symm rfl rfl

/-- The intervals of a framed tangle of a cell. -/
theorem ofCell_I {θ : Fin (p + 1) →o Fin (J.dim + 1)} {s : FramedTangleSimplex J p}
    (h : s.param = θ) : (ofCell s).tangle.I = fun i => (J.I i).spatial θ :=
  s.tangle_I.trans (by rw [h])

/-- A framed tangle of a cell is that of its reading. -/
theorem inCell_ofCell {θ : Fin (p + 1) →o Fin (J.dim + 1)} {s : FramedTangleSimplex J p}
    (hs : s.param = θ) {a : FramedLabelled J.len p} (e : a = ofCell s)
    (h : a.tangle.I = fun i => (J.I i).spatial θ) : a.inCell θ h = s := by
  subst hs e
  exact FramedTangleSimplex.ext'
    (TangleSimplex.ext' rfl (OrientedTangSimplex.ofLabelled_toLabelled s.tangle)) rfl rfl

/-- The reading of a framed tangle of a cell is it. -/
theorem ofCell_inCell (θ : Fin (p + 1) →o Fin (J.dim + 1)) (a : FramedLabelled J.len p)
    (h : a.tangle.I = fun i => (J.I i).spatial θ) : ofCell (a.inCell θ h) = a :=
  ext' (OrientedTangSimplex.toLabelled_ofLabelled a.tangle) rfl rfl

end FramedLabelled

/-- The values of framed tangles on the operators of cells. -/
abbrev framedValues : BoxCellᵒᵖ ⥤ SSet.{0} :=
  BoxCell.toIndex.op ⋙ FramedTang

/-- The compatible families over the parameters of a cell of framed tangles. -/
abbrev FramedCellFamily (J : BoxCell) (n : ℕ) : Type :=
  ParameterFamily (framedValues.obj (op J)) J.cell.dim n

namespace FramedCellFamily

variable {J : BoxCell} {n : ℕ}

/-- The framed tangle of a family over a simplex. -/
def value (τ : FramedCellFamily J n) {p : ℕ} (θ : Fin (p + 1) →o Fin (J.cell.dim + 1))
    (η : Fin (p + 1) →o Fin (n + 1)) : FramedLabelled J.cell.len p :=
  τ.1 p θ η

/-- The framed tangles of a family are compatible. -/
theorem value_spatial (τ : FramedCellFamily J n) {p q : ℕ} (α : Fin (q + 1) →o Fin (p + 1))
    (θ : Fin (p + 1) →o Fin (J.cell.dim + 1)) (η : Fin (p + 1) →o Fin (n + 1)) :
    (τ.value θ η).spatial α = τ.value (θ.comp α) (η.comp α) :=
  τ.2 p q α θ η

/-- The family of compatible framed tangles. -/
def ofValue (σ : ∀ p, (Fin (p + 1) →o Fin (J.cell.dim + 1)) → (Fin (p + 1) →o Fin (n + 1)) →
      FramedLabelled J.cell.len p)
    (h : ∀ p q (α : Fin (q + 1) →o Fin (p + 1)) θ η,
      (σ p θ η).spatial α = σ q (θ.comp α) (η.comp α)) : FramedCellFamily J n :=
  ⟨σ, h⟩

end FramedCellFamily

/-- The tangles of families of framed tangles. -/
def framedValuesForget : parameterDiagram boxParam framedValues ⟶
    parameterDiagram boxParam labelledValues :=
  parameterMap boxParam (Functor.whiskerLeft BoxCell.toIndex.op framedToLabelled)

/-- The families of framed tangles with tangles around the cell. -/
def aroundFramedCell (J : BoxCell) :
    ((parameterDiagram boxParam framedValues).obj (op J)).Subcomplex :=
  (aroundCell J).preimage (framedValuesForget.app (op J))

/-- An operator keeps the families of framed tangles around the cells. -/
theorem map_mem_aroundFramedCell {J K : BoxCellᵒᵖ} (e : K ⟶ J) {L : SimplexCategoryᵒᵖ}
    (τ : ((parameterDiagram boxParam framedValues).obj K).obj L)
    (hτ : τ ∈ (aroundFramedCell K.unop).obj L) :
    ((parameterDiagram boxParam framedValues).map e).app L τ ∈
      (aroundFramedCell J.unop).obj L := by
  exact map_mem_aroundCell e ((framedValuesForget.app K).app L τ) hτ

/-- The families of framed tangles around the cells, on operators. -/
def aroundFramedDiagram : BoxCellᵒᵖ ⥤ SSet.{0} where
  obj J := (aroundFramedCell J.unop : SSet.{0})
  map {J K} e := SSet.Subcomplex.lift
    ((aroundFramedCell J.unop).ι ≫ (parameterDiagram boxParam framedValues).map e) (by
      rintro L _ ⟨⟨τ, hτ⟩, rfl⟩
      exact map_mem_aroundFramedCell e τ hτ)
  map_id J := by
    ext L τ : 4
    exact Subtype.ext (congrArg (fun t => t.app L τ.1)
      ((parameterDiagram boxParam framedValues).map_id J) :)
  map_comp e e' := by
    ext L τ : 4
    exact Subtype.ext (congrArg (fun t => t.app L τ.1)
      ((parameterDiagram boxParam framedValues).map_comp e e') :)

/-- The inclusion of the families of framed tangles around the cells. -/
def aroundFramedInclusion : aroundFramedDiagram ⟶ parameterDiagram boxParam framedValues where
  app J := (aroundFramedCell J.unop).ι
  naturality _ _ _ := rfl

/-- Forgetting the frames of the families around the cells. -/
def aroundFramedForget : aroundFramedDiagram ⟶ aroundDiagram where
  app J := SSet.Subcomplex.lift ((aroundFramedCell J.unop).ι ≫ framedValuesForget.app J) (by
    rintro L _ ⟨⟨τ, hτ⟩, rfl⟩
    exact hτ)
  naturality J K e := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun τ => Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app (framedValuesForget.naturality e) L) τ.1)

variable {J : BoxCell} {n : ℕ}

/-- A family of framed tangles around a cell has intervals containing those of the cell. -/
def FramedCellFamily.IsAround (τ : FramedCellFamily J n) : Prop :=
  ∀ p (θ : Fin (p + 1) →o Fin (J.cell.dim + 1)) η i,
    IntervalsWithin ((τ.value θ η).tangle.I i) ((J.cell.I i).spatial θ)

/-- A family of framed tangles around a cell, cut down to it. -/
def cutFramedFamily (τ : FramedCellFamily J n) (h : τ.IsAround) :
    SectionFamily (framedTangleProj J.cell) n :=
  ⟨fun p θ η => ((τ.value θ η).within (fun i => (J.cell.I i).spatial θ) (h p θ η)).inCell θ rfl,
    fun _ _ _ => rfl, fun _ _ α θ η =>
      FramedLabelled.inCell_restrict α θ _ rfl (FramedLabelled.within_compat α
        (τ.value_spatial α θ η) (fun i => (IntSimplex.spatial_comp α θ (J.cell.I i)).symm) _ _)
        rfl⟩

/-- Cutting commutes with the operators. -/
theorem pull_within_inCell {K : BoxCell} (e : J ⟶ K) {p : ℕ}
    (θ : Fin (p + 1) →o Fin (J.cell.dim + 1)) (a : FramedLabelled K.cell.len p)
    (h : ∀ i, IntervalsWithin (a.tangle.I i) ((K.cell.I i).spatial (e.1.1.comp θ)))
    (h' : ∀ i, IntervalsWithin ((a.reindex e.1.2).tangle.I i) ((J.cell.I i).spatial θ)) :
    ((a.within _ h).inCell (e.1.1.comp θ) rfl).pull (J := J.cell) (K := K.cell) e θ rfl =
      ((a.reindex e.1.2).within _ h').inCell θ rfl := by
  have ht := pullback_ofLabelled_labelledWithin e θ a.tangle (a.reindex e.1.2).tangle rfl h h'
  refine FramedTangleSimplex.ext' (TangleSimplex.ext' rfl ht) rfl (funext fun x => ?_)
  let A := curvesOf (a.within _ h).tangle
  let B := curvesOf ((a.reindex e.1.2).within _ h').tangle
  have hA : (((a.within _ h).inCell (e.1.1.comp θ) rfl).toTangleSimplex.pull (J := J.cell)
      (K := K.cell) e θ rfl).points = B :=
    congrArg (fun σ : OrientedTangSimplex J.cell.len p => {x | ((0, x) : Total 0 3 p) ∈ σ.M}) ht
  have hBA : B ⊆ A := hA ▸ TangleSimplex.points_pull_subset (J := J.cell) (K := K.cell) e θ _ rfl
  change Set.indicator _ (A.indicator a.frame) x =
    B.indicator ((curvesOf (a.reindex e.1.2).tangle).indicator a.frame) x
  rw [hA, indicator_indicator, indicator_indicator, inter_eq_left.2 hBA,
    inter_eq_left.2 (show B ⊆ curvesOf (a.reindex e.1.2).tangle from fun y hy => hy.1)]

/-- Families of framed tangles around the cells cut down to them, naturally in the operators. -/
def cutFramed : aroundFramedDiagram ⟶ framedTangleDiagram where
  app J :=
    { app := fun L => TypeCat.ofHom fun τ => cutFramedFamily (J := J.unop) τ.1 τ.2
      naturality := fun L L' φ => by
        ext τ : 3
        exact SectionFamily.ext' fun _ _ _ => rfl }
  naturality J K e := by
    ext L τ : 4
    exact SectionFamily.ext' fun p θ η =>
      (pull_within_inCell e.unop θ (FramedCellFamily.value τ.1 (e.unop.1.1.comp θ) η)
        (τ.2 p (e.unop.1.1.comp θ) η) (map_mem_aroundFramedCell e τ.1 τ.2 p θ η)).symm

/-- Framed tangles in the boxes of a cell, as families around it. -/
def fromFramedCell (J : BoxCell) :
    framedTangleDiagram.obj (op J) ⟶ (aroundFramedCell J : SSet.{0}) where
  app L := TypeCat.ofHom fun σ : SectionFamily (framedTangleProj J.cell) L.unop.len =>
    ⟨FramedCellFamily.ofValue (fun p θ η => FramedLabelled.ofCell (σ.1 p θ η))
      fun p q α θ η => FramedLabelled.ofCell_restrict α (σ.2.2 p q α θ η),
      fun p θ η i => by
        change IntervalsWithin ((FramedLabelled.ofCell (σ.1 p θ η)).tangle.I i) _
        rw [FramedLabelled.ofCell_I (σ.param_eq p θ η)]
        exact intervalsWithin_refl _⟩
  naturality _ _ _ := rfl

/-- Framed tangles in the boxes of a cell are not changed by cutting. -/
theorem cutFramed_fromFramedCell (J : BoxCell) :
    fromFramedCell J ≫ cutFramed.app (op J) = 𝟙 _ := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ => ?_
  change SectionFamily (framedTangleProj J.cell) L.unop.len at σ
  refine SectionFamily.ext' fun p θ η => ?_
  refine FramedLabelled.inCell_ofCell (σ.param_eq p θ η) ?_ _
  exact FramedLabelled.within_of_eq _ _ _ (FramedLabelled.ofCell_I (σ.param_eq p θ η)).symm

/-- Cutting a family around a cell gradually. -/
def cutPath (J : BoxCell) :
    ValuePath (𝟙 (aroundFramedCell J : SSet.{0})) (cutFramed.app (op J) ≫ fromFramedCell J) where
  value _ c τ :=
    ⟨FramedCellFamily.ofValue (fun p θ η => (FramedCellFamily.value τ.1 θ η).within
        (fun i => IntSimplex.conv (c ∘ η) ((FramedCellFamily.value τ.1 θ η).tangle.I i)
          ((J.cell.I i).spatial θ))
        fun i => (intervalsWithin_refl _).conv (τ.2 p θ η i) _) fun p q α θ η =>
        FramedLabelled.within_compat α (FramedCellFamily.value_spatial τ.1 α θ η) (fun i =>
          conv_compat α c η
            (congrArg (fun a => a.tangle.I i) (FramedCellFamily.value_spatial τ.1 α θ η))
            (IntSimplex.spatial_comp α θ _).symm) _ _,
      fun p θ η i => (τ.2 p θ η i).conv_right _⟩
  map_value _ _ _ := Subtype.ext (ParameterFamily.ext' fun _ _ _ => rfl)
  value_zero _ τ := Subtype.ext (ParameterFamily.ext' fun p θ η => FramedLabelled.within_of_eq _ _
    (fun i => (intervalsWithin_refl _).conv (τ.2 p θ η i) _)
    (funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _))
  value_one _ τ := by
    refine Subtype.ext (ParameterFamily.ext' fun p θ η =>
      Eq.trans ?_ (FramedLabelled.ofCell_inCell θ _ rfl).symm)
    exact FramedLabelled.within_congr _
      (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _)
      (fun i => (intervalsWithin_refl _).conv (τ.2 p θ η i) _) (τ.2 p θ η)

/-- **Cutting framed tangles down to the cells is a weak equivalence.** -/
theorem isWeakEquivalence_cutFramed (J : BoxCellᵒᵖ) : IsWeakEquivalence (cutFramed.app J) :=
  isWeakEquivalence_of_homotopyInverse _ (fromFramedCell J.unop) (cutPath J.unop).mk_eq.symm
    (congrArg HomotopyClass.mk (cutFramed_fromFramedCell J.unop))

/-- Framed tangles with any intervals, carried into the boxes of the cell. -/
def toFramedCell (J : BoxCell) :
    (parameterDiagram boxParam framedValues).obj (op J) ⟶ framedTangleDiagram.obj (op J) where
  app L := TypeCat.ofHom fun τ : FramedCellFamily J L.unop.len =>
    ⟨fun _ θ η => ((τ.value θ η).toIntervals
        (fun i => shrunkFamily ((τ.value θ η).tangle.I i)) (fun _ => intervalsWithin_shrunkFamily _)
        (fun _ => isSeparatedFamily_shrunkFamily _) (fun i => (J.cell.I i).spatial θ)
        (isSeparatedFamily_cell J θ)).inCell θ (FramedLabelled.toIntervals_I _ _ _ _ _ _),
      fun _ _ _ => rfl, fun _ _ α θ η =>
        FramedLabelled.inCell_restrict α θ _ _ (FramedLabelled.toIntervals_compat α
          (τ.value_spatial α θ η)
          (fun i => shrunkFamily_compat α
            (congrArg FramedLabelled.tangle (τ.value_spatial α θ η)) i)
          (fun i => (IntSimplex.spatial_comp α θ (J.cell.I i)).symm) _ _ _ _ _ _) _⟩
  naturality _ _ _ := rfl

/-- Shrinking a framed tangle of a cell and moving it back, gradually. -/
def returnPath (J : BoxCell) :
    ValuePath (𝟙 (framedTangleDiagram.obj (op J)))
      ((fromFramedCell J ≫ (aroundFramedCell J).ι) ≫ toFramedCell J) where
  value L c (σ : SectionFamily (framedTangleProj J.cell) L.unop.len) :=
    ⟨fun p θ η => ((FramedLabelled.ofCell (σ.1 p θ η)).toIntervals
      (shrinkPath (c ∘ η) (FramedLabelled.ofCell (σ.1 p θ η)).tangle.I) (within_shrinkPath _ _)
      (fun i => IsSeparatedFamily.conv
        ((congrFun (FramedLabelled.ofCell_I (σ.param_eq p θ η)) i).symm ▸
          isSeparatedFamily_cell J θ i)
        (isSeparatedFamily_shrunkFamily _) _)
      (fun i => (J.cell.I i).spatial θ) (isSeparatedFamily_cell J θ)).inCell θ
        (FramedLabelled.toIntervals_I _ _ _ _ _ _),
      fun _ _ _ => rfl, fun p q α θ η => by
        have e := FramedLabelled.ofCell_restrict α (σ.2.2 p q α θ η)
        exact FramedLabelled.inCell_restrict α θ _ _ (FramedLabelled.toIntervals_compat α e
          (fun i => conv_compat α c η (congrArg (fun a => a.tangle.I i) e)
            (shrunkFamily_compat α (congrArg FramedLabelled.tangle e) i))
          (fun _ => (IntSimplex.spatial_comp _ _ _).symm) _ _ _ _ _ _) _⟩
  map_value _ _ _ := SectionFamily.ext' fun _ _ _ => rfl
  value_zero L σ := by
    change SectionFamily (framedTangleProj J.cell) L.unop.len at σ
    refine SectionFamily.ext' fun p θ η => FramedLabelled.inCell_ofCell (σ.param_eq p θ η) ?_ _
    have hs : shrinkPath (fun _ : Fin (p + 1) => (0 : ℝ))
        (FramedLabelled.ofCell (σ.1 p θ η)).tangle.I =
          (FramedLabelled.ofCell (σ.1 p θ η)).tangle.I :=
      funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _
    refine (FramedLabelled.toIntervals_self _ _ _ _ _
      (hs.trans (FramedLabelled.ofCell_I (σ.param_eq p θ η))).symm _).trans ?_
    exact FramedLabelled.within_of_eq _ _ _ hs
  value_one L σ := SectionFamily.ext' fun p θ η => FramedLabelled.inCell_congr
    (FramedLabelled.toIntervals_congr _
      (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _) rfl _ _ _ _ _ _) _ _

/-- A framed tangle of a cell, shrunk and moved back, is homotopic to itself. -/
theorem mk_fromFramedCell_toFramedCell (J : BoxCell) :
    HomotopyClass.mk ((fromFramedCell J ≫ (aroundFramedCell J).ι) ≫ toFramedCell J) =
      HomotopyClass.mk (𝟙 (framedTangleDiagram.obj (op J))) :=
  (returnPath J).mk_eq.symm

/-- Families of framed tangles shrunk inside themselves. -/
def shrinkFramedCell (J : BoxCell) :
    (parameterDiagram boxParam framedValues).obj (op J) ⟶
      (parameterDiagram boxParam framedValues).obj (op J) where
  app L := TypeCat.ofHom fun τ : FramedCellFamily J L.unop.len =>
    FramedCellFamily.ofValue (fun _ θ η => (τ.value θ η).within
      (fun i => shrunkFamily ((τ.value θ η).tangle.I i)) fun _ => intervalsWithin_shrunkFamily _)
      fun _ _ α θ η => FramedLabelled.within_compat α (τ.value_spatial α θ η)
        (fun i => shrunkFamily_compat α
          (congrArg FramedLabelled.tangle (τ.value_spatial α θ η)) i) _ _
  naturality _ _ _ := rfl

/-- Shrinking a family inside itself gradually. -/
def shrinkingPath (J : BoxCell) :
    ValuePath (𝟙 ((parameterDiagram boxParam framedValues).obj (op J))) (shrinkFramedCell J) where
  value L c (τ : FramedCellFamily J L.unop.len) :=
    FramedCellFamily.ofValue (fun _ θ η => (τ.value θ η).within
      (shrinkPath (c ∘ η) (τ.value θ η).tangle.I) (within_shrinkPath _ _)) fun _ _ α θ η =>
      FramedLabelled.within_compat α (τ.value_spatial α θ η) (fun i =>
        conv_compat α c η (congrArg (fun a => a.tangle.I i) (τ.value_spatial α θ η))
          (shrunkFamily_compat α (congrArg FramedLabelled.tangle (τ.value_spatial α θ η)) i)) _ _
  map_value _ _ _ := ParameterFamily.ext' fun _ _ _ => rfl
  value_zero _ _ := ParameterFamily.ext' fun _ _ _ => FramedLabelled.within_of_eq _ _
    (within_shrinkPath _ _) (funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _)
  value_one _ _ := ParameterFamily.ext' fun _ _ _ => FramedLabelled.within_congr _
    (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _) (within_shrinkPath _ _)
    fun _ => intervalsWithin_shrunkFamily _

/-- Moving a family back from the cell gradually. -/
def backPath (J : BoxCell) :
    ValuePath (toFramedCell J ≫ fromFramedCell J ≫ (aroundFramedCell J).ι)
      (shrinkFramedCell J) where
  value L c (τ : FramedCellFamily J L.unop.len) :=
    FramedCellFamily.ofValue (fun p θ η => (τ.value θ η).toIntervals
      (fun i => shrunkFamily ((τ.value θ η).tangle.I i))
      (fun _ => intervalsWithin_shrunkFamily _) (fun _ => isSeparatedFamily_shrunkFamily _)
      (fun i => IntSimplex.conv (c ∘ η) ((J.cell.I i).spatial θ)
        (shrunkFamily ((τ.value θ η).tangle.I i)))
      fun i => (isSeparatedFamily_cell J θ i).conv (isSeparatedFamily_shrunkFamily _) _)
      fun p q α θ η => FramedLabelled.toIntervals_compat α (τ.value_spatial α θ η)
        (fun i => shrunkFamily_compat α
          (congrArg FramedLabelled.tangle (τ.value_spatial α θ η)) i)
        (fun i => conv_compat α c η (IntSimplex.spatial_comp α θ _).symm
          (shrunkFamily_compat α (congrArg FramedLabelled.tangle (τ.value_spatial α θ η)) i))
        _ _ _ _ _ _
  map_value _ _ _ := ParameterFamily.ext' fun _ _ _ => rfl
  value_zero L τ := by
    refine ParameterFamily.ext' fun p θ η => ?_
    refine Eq.trans ?_ (FramedLabelled.ofCell_inCell θ _ _).symm
    exact FramedLabelled.toIntervals_congr (FramedCellFamily.value τ θ η) rfl
      (funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _) _ _ _ _ _ _
  value_one L τ := ParameterFamily.ext' fun p θ η =>
    FramedLabelled.toIntervals_self (FramedCellFamily.value τ θ η) _ _ _ _
      (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _) _

/-- Any family of framed tangles, moved to a cell and read there, is homotopic to itself. -/
theorem mk_toFramedCell_fromFramedCell (J : BoxCell) :
    HomotopyClass.mk (toFramedCell J ≫ fromFramedCell J ≫ (aroundFramedCell J).ι) =
      HomotopyClass.mk (𝟙 ((parameterDiagram boxParam framedValues).obj (op J))) :=
  (backPath J).mk_eq.trans (shrinkingPath J).mk_eq.symm

/-- **The families of framed tangles around the cells are all, up to homotopy.** -/
theorem isWeakEquivalence_aroundFramedInclusion (J : BoxCellᵒᵖ) :
    IsWeakEquivalence (aroundFramedInclusion.app J) := by
  have h₁ : IsWeakEquivalence (fromFramedCell J.unop) :=
    (isWeakEquivalence_cutFramed J).of_comp_right
      ((cutFramed_fromFramedCell J.unop).symm ▸ isWeakEquivalence_id _)
  exact h₁.of_comp_left (isWeakEquivalence_of_homotopyInverse _ (toFramedCell J.unop)
    (mk_fromFramedCell_toFramedCell J.unop) (mk_toFramedCell_fromFramedCell J.unop))

/-- Cutting commutes with forgetting the frames. -/
theorem cutFramed_forget :
    cutFramed ≫ framedTangleForget = aroundFramedForget ≫ cutDiagram := by
  refine NatTrans.ext (funext fun J => SSet.hom_ext fun L =>
    ConcreteCategory.hom_ext _ _ fun τ => ?_)
  exact TangleFamily.ext' fun _ _ _ => rfl

/-- **A space that does not see the frames of tangles with any intervals does not see those of
tangles in cells.** -/
theorem isWeakEquivalence_precomp_framedTangleForget {Y : NUpleSimplicialSpace.{0} 3}
    (hK : ∀ k, SSet.KanComplex (Y.obj k)) (hS : IsNUpleSegal Y)
    (h₀ : IsWeakEquivalence (CartesianMonoidalCategory.toUnit (Y.obj (op (zeroIndex 3))))) :
    IsWeakEquivalence (coherentNat.precomp framedTangleForget (BoxCell.toIndex.op ⋙ Y)) := by
  let G := BoxCell.toIndex.op ⋙ Y
  have hG : ∀ J, SSet.KanComplex (G.obj J) := fun _ => hK _
  have hR : IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerLeft BoxCell.toIndex.op framedToLabelled) G) := by
    refine (isWeakEquivalence_reindex_toIndex hK (Labelled (normalPlane 2 1))).of_comp_left ?_
    rw [← coherentNat.precomp_reindex]
    exact (isWeakEquivalence_precomp_framedToLabelled hK hS h₀).comp
      (isWeakEquivalence_reindex_toIndex hK FramedTang)
  have hP : IsWeakEquivalence (coherentNat.precomp framedValuesForget G) :=
    (isWeakEquivalence_precomp_of_square
      (f := constFamiliesMap boxParam framedValues)
      (f' := constFamiliesMap boxParam labelledValues)
      (g := Functor.whiskerLeft BoxCell.toIndex.op framedToLabelled) (g' := framedValuesForget)
      (NatTrans.ext (funext fun J => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x =>
        ParameterFamily.ext' fun _ _ _ => rfl))
      (fun _ => isWeakEquivalence_constFamilies _ _)
      (fun _ => isWeakEquivalence_constFamilies _ _) hG).1 hR
  have hA : IsWeakEquivalence (coherentNat.precomp aroundFramedForget G) :=
    (isWeakEquivalence_precomp_of_square (f := aroundFramedInclusion) (f' := aroundInclusion)
      (g := aroundFramedForget) (g' := framedValuesForget) rfl
      isWeakEquivalence_aroundFramedInclusion isWeakEquivalence_aroundInclusion hG).2 hP
  exact (isWeakEquivalence_precomp_of_square cutFramed_forget isWeakEquivalence_cutFramed
    isWeakEquivalence_cutDiagram hG).1 hA

end HigherFusion

end
