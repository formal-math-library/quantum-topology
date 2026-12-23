import Canon.HigherFusion.Ribbon.Proofs.FixedIntervals
import Canon.HigherFusion.Ribbon.Proofs.RibbonOfZigzag
import Canon.Lemmas.HigherFusion.Ribbon.ParameterFamilies
import Canon.Lemmas.HigherFusion.Ribbon.BoxParam
import Canon.Lemmas.HigherFusion.Ribbon.TangleLines

/-!
# The comparison of tangles in cells with tangles at their multi-indices

On the operators of cells, the families of tangles in the boxes of a cell are compared with the
families of tangles with any intervals over the parameters of the cell, through those whose
intervals contain the intervals of the cell.  These are cut down to the cell, naturally in the
operators, and this is a homotopy equivalence, since intervals shrink inside themselves.  Families
with any intervals shrink to separated ones, which a move of the coordinates carries to those of
the cell, so they are equivalent to the families of the cell.  Hence tangles present a ribbon
category.

## Main definitions

* `HigherFusion.aroundDiagram`: the families with intervals around those of the cell.
* `HigherFusion.cutDiagram`: cutting them down to the cell.

## Main results

* `HigherFusion.exists_ribbonCategory_tangles`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat
open TangleGeneral.Labels

noncomputable section

namespace HigherFusion

/-- The values of tangles labelled by frames on the operators of cells. -/
abbrev labelledValues : BoxCellᵒᵖ ⥤ SSet.{0} :=
  BoxCell.toIndex.op ⋙ Labelled (normalPlane 2 1)

/-- Families of intervals between a family and one inside it contain the inner one. -/
theorem IntervalsWithin.conv_right {k l : ℕ} {I J : IntSimplex k l} (h : IntervalsWithin I J)
    (c : Fin (l + 1) → ℝ) : IntervalsWithin (IntSimplex.conv c I J) J := by
  intro j s
  have ht := sub_nonneg.2 (Real.smoothTransition.le_one (ExtSimplex.affine c s))
  constructor
  · change (1 - Real.smoothTransition (ExtSimplex.affine c s)) * I.a j s +
      Real.smoothTransition (ExtSimplex.affine c s) * J.a j s ≤ _
    linarith [mul_le_mul_of_nonneg_left (h j s).1 ht]
  · change _ ≤ (1 - Real.smoothTransition (ExtSimplex.affine c s)) * I.b j s +
      Real.smoothTransition (ExtSimplex.affine c s) * J.b j s
    linarith [mul_le_mul_of_nonneg_left (h j s).2 ht]

/-- Combinations over the second simplex of a product commute with restriction. -/
theorem conv_compat {k l m n : ℕ} (α : Fin (m + 1) →o Fin (l + 1)) (c : Fin (n + 1) → ℝ)
    (η : Fin (l + 1) →o Fin (n + 1)) {I K : IntSimplex k l} {I' K' : IntSimplex k m}
    (eI : I.spatial α = I') (eK : K.spatial α = K') :
    (IntSimplex.conv (c ∘ η) I K).spatial α = IntSimplex.conv (c ∘ η.comp α) I' K' := by
  subst eI eK
  exact IntSimplex.conv_spatial α (c ∘ η) I K

section Compat

variable {k : Fin 3 → ℕ} {l m : ℕ} (α : Fin (m + 1) → Fin (l + 1))
  {σ : LabelledSimplex (normalPlane 2 1) k l} {σ' : LabelledSimplex (normalPlane 2 1) k m}
  {S T : ∀ i, IntSimplex (k i) l} {S' T' : ∀ i, IntSimplex (k i) m}

/-- A family cut down, restricted. -/
theorem labelledWithin_compat (e : σ.spatial α = σ') (eS : ∀ i, (S i).spatial α = S' i)
    (hS : ∀ i, IntervalsWithin (σ.I i) (S i)) (hS' : ∀ i, IntervalsWithin (σ'.I i) (S' i)) :
    (labelledWithin σ S hS).spatial α = labelledWithin σ' S' hS' := by
  subst e
  obtain rfl : (fun i => (S i).spatial α) = S' := funext eS
  exact labelledWithin_spatial α σ S hS _ _ rfl

/-- A family moved to intervals, restricted. -/
theorem toIntervals_compat (e : σ.spatial α = σ') (eS : ∀ i, (S i).spatial α = S' i)
    (eT : ∀ i, (T i).spatial α = T' i) (hS : ∀ i, IntervalsWithin (σ.I i) (S i))
    (hs : ∀ i, IsSeparatedFamily (S i)) (hT : ∀ i, IsSeparatedFamily (T i))
    (hS' : ∀ i, IntervalsWithin (σ'.I i) (S' i)) (hs' : ∀ i, IsSeparatedFamily (S' i))
    (hT' : ∀ i, IsSeparatedFamily (T' i)) :
    (toIntervals σ S hS hs T hT).spatial α = toIntervals σ' S' hS' hs' T' hT' := by
  subst e
  obtain rfl : (fun i => (S i).spatial α) = S' := funext eS
  obtain rfl : (fun i => (T i).spatial α) = T' := funext eT
  exact toIntervals_spatial α σ S hS hs T hT

/-- The shrunk intervals of a restricted family. -/
theorem shrunkFamily_compat (e : σ.spatial α = σ') (i : Fin 3) :
    (shrunkFamily (σ.I i)).spatial α = shrunkFamily (σ'.I i) := by
  subst e
  exact (shrunkFamily_spatial α (σ.I i)).symm

end Compat

/-- The compatible families over the parameters of a cell of tangles with any intervals. -/
abbrev CellFamily (J : BoxCell) (n : ℕ) : Type :=
  ParameterFamily (labelledValues.obj (op J)) J.cell.dim n

namespace CellFamily

variable {J : BoxCell} {n : ℕ}

/-- The tangle of a family over a simplex. -/
def value (τ : CellFamily J n) {p : ℕ} (θ : Fin (p + 1) →o Fin (J.cell.dim + 1))
    (η : Fin (p + 1) →o Fin (n + 1)) : LabelledSimplex (normalPlane 2 1) J.cell.len p :=
  τ.1 p θ η

/-- The tangles of a family are compatible. -/
theorem value_spatial (τ : CellFamily J n) {p q : ℕ} (α : Fin (q + 1) →o Fin (p + 1))
    (θ : Fin (p + 1) →o Fin (J.cell.dim + 1)) (η : Fin (p + 1) →o Fin (n + 1)) :
    (τ.value θ η).spatial α = τ.value (θ.comp α) (η.comp α) :=
  τ.2 p q α θ η

/-- The family of compatible tangles. -/
def ofValue (σ : ∀ p, (Fin (p + 1) →o Fin (J.cell.dim + 1)) → (Fin (p + 1) →o Fin (n + 1)) →
      LabelledSimplex (normalPlane 2 1) J.cell.len p)
    (h : ∀ p q (α : Fin (q + 1) →o Fin (p + 1)) θ η,
      (σ p θ η).spatial α = σ q (θ.comp α) (η.comp α)) : CellFamily J n :=
  ⟨σ, h⟩

/-- The family is one around its cell: its intervals contain those of the cell. -/
def IsAround (τ : CellFamily J n) : Prop :=
  ∀ p (θ : Fin (p + 1) →o Fin (J.cell.dim + 1)) η i,
    IntervalsWithin ((τ.value θ η).I i) ((J.cell.I i).spatial θ)

end CellFamily

/-- The families of labelled tangles over the parameters of a cell with intervals that contain
those of the cell. -/
def aroundCell (J : BoxCell) :
    ((parameterDiagram boxParam labelledValues).obj (op J)).Subcomplex where
  obj L := {τ | CellFamily.IsAround (J := J) (n := L.unop.len) τ}
  map f _ hτ p θ η i := hτ p θ (f.unop.toOrderHom.comp η) i

/-- An operator keeps the families around the cells. -/
theorem map_mem_aroundCell {J K : BoxCellᵒᵖ} (e : K ⟶ J) {L : SimplexCategoryᵒᵖ}
    (τ : ((parameterDiagram boxParam labelledValues).obj K).obj L)
    (hτ : τ ∈ (aroundCell K.unop).obj L) :
    ((parameterDiagram boxParam labelledValues).map e).app L τ ∈ (aroundCell J.unop).obj L := by
  intro p θ η i j s
  have h := hτ p (e.unop.1.1.comp θ) η i (e.unop.1.2 i j) s
  have he := e.unop.2 i j (ExtSimplex.map θ s)
  have hs := ExtSimplex.map_comp θ e.unop.1.1 s
  exact ⟨h.1.trans ((congrArg (fun t => (K.unop.cell.I i).a _ t) hs).trans_le he.1),
    (he.2.trans_eq (congrArg (fun t => (K.unop.cell.I i).b _ t) hs).symm).trans h.2⟩

/-- The families with intervals around those of the cells, on operators. -/
def aroundDiagram : BoxCellᵒᵖ ⥤ SSet.{0} where
  obj J := (aroundCell J.unop : SSet.{0})
  map {J K} e := SSet.Subcomplex.lift
    ((aroundCell J.unop).ι ≫ (parameterDiagram boxParam labelledValues).map e) (by
      rintro L _ ⟨⟨τ, hτ⟩, rfl⟩
      exact map_mem_aroundCell e τ hτ)
  map_id J := by
    ext L τ : 4
    exact Subtype.ext (congrArg (fun t => t.app L τ.1)
      ((parameterDiagram boxParam labelledValues).map_id J) :)
  map_comp e e' := by
    ext L τ : 4
    exact Subtype.ext (congrArg (fun t => t.app L τ.1)
      ((parameterDiagram boxParam labelledValues).map_comp e e') :)

/-- The inclusion of the families around the cells. -/
def aroundInclusion : aroundDiagram ⟶ parameterDiagram boxParam labelledValues where
  app J := (aroundCell J.unop).ι
  naturality _ _ _ := rfl

variable {J : BoxCell} {n : ℕ}

/-- A family around a cell, cut down to it. -/
def cutFamily (τ : CellFamily J n) (h : τ.IsAround) : TangleFamily J.cell n :=
  ⟨fun p θ η => OrientedTangSimplex.ofLabelled
      (labelledWithin (τ.value θ η) (fun i => (J.cell.I i).spatial θ) (h p θ η)),
    fun _ _ _ => rfl, fun p q α θ η => OrientedTangSimplex.labelledEquiv.injective <| by
      refine (OrientedTangSimplex.toLabelled_spatial _ _).trans ?_
      change _ = OrientedTangSimplex.toLabelled _
      rw [OrientedTangSimplex.toLabelled_ofLabelled, OrientedTangSimplex.toLabelled_ofLabelled]
      exact labelledWithin_compat α (τ.value_spatial α θ η)
        (fun i => (IntSimplex.spatial_comp α θ (J.cell.I i)).symm) _ _⟩

/-- The preimage under the inclusion of an operator of tangles cut down to the larger cell is
their cut to the smaller one. -/
theorem pullback_ofLabelled_labelledWithin {K : BoxCell} (e : J ⟶ K) {p : ℕ}
    (θ : Fin (p + 1) →o Fin (J.cell.dim + 1))
    (ρ : LabelledSimplex (normalPlane 2 1) K.cell.len p)
    (ρ' : LabelledSimplex (normalPlane 2 1) J.cell.len p) (hρ' : ρ' = ρ.reindex e.1.2)
    (h : ∀ i, IntervalsWithin (ρ.I i) ((K.cell.I i).spatial (e.1.1.comp θ)))
    (h' : ∀ i, IntervalsWithin (ρ'.I i) ((J.cell.I i).spatial θ)) :
    OrientedTangSimplex.pullback (CellOperator.tube e) θ
        (OrientedTangSimplex.ofLabelled (labelledWithin ρ _ h)) rfl =
      OrientedTangSimplex.ofLabelled (labelledWithin ρ' _ h') := by
  subst hρ'
  let f := CellOperator.tube (J := J.cell) (K := K.cell) e
  let σ := OrientedTangSimplex.ofLabelled (labelledWithin ρ _ h)
  let σ' := OrientedTangSimplex.ofLabelled (labelledWithin (ρ.reindex e.1.2) _ h')
  have himage : ∀ x, TubeMap.over θ x ∈ f.U → TubeMap.imagePoint f θ x = x := fun x hx =>
    Prod.ext (Subsingleton.elim _ _) (Prod.ext (Set.indicator_of_mem hx _) rfl)
  have hM : f.preimage θ σ.M = σ'.M := by
    ext x
    constructor
    · rintro ⟨hU, hx⟩
      rw [himage x hU] at hx
      exact ⟨⟨hx.1, fun i => ⟨((h' i 0 x.2.2).1).trans_lt (hU.1 i).1,
        (hU.1 i).2.trans_le (h' i _ x.2.2).2⟩⟩, hU.1⟩
    · rintro ⟨⟨hxM, -⟩, hxJ⟩
      have hs : ExtSimplex.map e.1.1 (ExtSimplex.map θ x.2.2) =
          ExtSimplex.map (e.1.1.comp θ) x.2.2 := (ExtSimplex.map_comp θ e.1.1 x.2.2).symm
      have hbox : ((x.2.1, ExtSimplex.map e.1.1 (ExtSimplex.map θ x.2.2)) :
          SpacePoint K.cell.dim) ∈ boxFamily K.cell.I :=
        CellOperator.map_box e (x.2.1, ExtSimplex.map θ x.2.2) hxJ
      have hxσ : x ∈ σ.M :=
        ⟨hxM, fun i => ⟨(congrArg (fun t => (K.cell.I i).a 0 t) hs).symm.trans_lt (hbox i).1,
          (hbox i).2.trans_eq (congrArg (fun t => (K.cell.I i).b _ t) hs)⟩⟩
      have hslab : ∀ i : Fin 3, i ≠ 2 →
          ¬ K.cell.InSlab i (x.2.1, ExtSimplex.map e.1.1 (ExtSimplex.map θ x.2.2)) := by
        rintro i hi ⟨j, hj₁, hj₂⟩
        exact not_mem_slab_of_ne_two σ.toPBordSimplex hi hxσ j
          ⟨(congrArg (fun t => (K.cell.I i).a j t) hs).symm.trans_le hj₁,
            hj₂.trans_eq (congrArg (fun t => (K.cell.I i).b j t) hs)⟩
      have hU : TubeMap.over θ x ∈ f.U :=
        ⟨hxJ, hbox, hslab 0 (by decide), hslab 1 (by decide)⟩
      exact ⟨hU, by rwa [himage x hU]⟩
  refine OrientedTangSimplex.ext_normal (PBordSimplex.ext rfl hM) fun x hx => ?_
  have hσ : x ∈ σ.M := himage x hx.1 ▸ hx.2
  refine (OrientedTangSimplex.pullback_normal f θ σ _ hx).trans ?_
  have hJ : spaceJacobian f.ψ (TubeMap.over θ x) = 1 :=
    TubeMap.spaceJacobian_indicator_fst f.isOpen hx.1
  rw [himage x hx.1, hJ, Matrix.toLin'_one]
  refine (ContinuousLinearMap.comp_id _).trans ((dif_pos hσ).trans ?_)
  have hx' : x ∈ σ'.M := (Set.ext_iff.1 hM x).1 hx
  change _ = σ'.normal x
  refine Eq.trans ?_ (dif_pos hx').symm
  rfl

/-- Families around the cells cut down to them, naturally in the operators. -/
def cutDiagram : aroundDiagram ⟶ BoxCell.toPicture.op ⋙ Picture.forget.op ⋙ OrientedTang.onCells
    where
  app J :=
    { app := fun L => TypeCat.ofHom fun τ => cutFamily τ.1 τ.2
      naturality := fun L L' φ => by
        ext τ : 3
        exact TangleFamily.ext' fun _ _ _ => rfl }
  naturality J K e := by
    ext L τ : 4
    exact TangleFamily.ext' fun p θ η =>
      (pullback_ofLabelled_labelledWithin e.unop θ (CellFamily.value τ.1 (e.unop.1.1.comp θ) η) _
        rfl (τ.2 p (e.unop.1.1.comp θ) η) (map_mem_aroundCell e τ.1 τ.2 p θ η)).symm

/-- The families in the boxes of a cell, as families around it. -/
def fromCell (J : BoxCell) : OrientedTang.onCells.obj (op J.cell) ⟶ (aroundCell J : SSet.{0}) where
  app L := TypeCat.ofHom fun σ : TangleFamily J.cell L.unop.len =>
    ⟨CellFamily.ofValue (fun p θ η => (σ.1 p θ η).toLabelled) fun p q α θ η =>
        (OrientedTangSimplex.toLabelled_spatial _ _).symm.trans
          (congrArg OrientedTangSimplex.toLabelled (σ.2.2 p q α θ η)),
      fun p θ η i => by
        change IntervalsWithin ((σ.1 p θ η).I i) _
        rw [σ.2.1 p θ η]
        exact intervalsWithin_refl _⟩
  naturality _ _ _ := rfl

/-- Families in the boxes of a cell are not changed by cutting. -/
theorem cutFamily_fromCell {L : SimplexCategoryᵒᵖ} (σ : TangleFamily J.cell L.unop.len) :
    cutFamily ((fromCell J).app L σ).1 ((fromCell J).app L σ).2 = σ :=
  TangleFamily.ext' fun p θ η => Eq.trans (congrArg OrientedTangSimplex.ofLabelled
    (labelledWithin_of_eq (σ.1 p θ η).toLabelled (fun i => (J.cell.I i).spatial θ)
      (((fromCell J).app L σ).2 p θ η) (σ.2.1 p θ η).symm))
      (OrientedTangSimplex.ofLabelled_toLabelled _)

/-- **Cutting down to the cells is a weak equivalence.** -/
theorem isWeakEquivalence_cutDiagram (J : BoxCellᵒᵖ) :
    IsWeakEquivalence (cutDiagram.app J) := by
  refine isWeakEquivalence_of_homotopyInverse _ (fromCell J.unop) ?_ ?_
  · refine (TangleGeneral.mk_eq_of_vertexValues (X := (aroundCell J.unop : SSet.{0}))
      (Y := (aroundCell J.unop : SSet.{0})) (fun L c τ =>
      ⟨CellFamily.ofValue (fun p θ η => labelledWithin (CellFamily.value τ.1 θ η)
          (fun i => IntSimplex.conv (c ∘ η) ((CellFamily.value τ.1 θ η).I i)
            ((J.unop.cell.I i).spatial θ))
          fun i => (intervalsWithin_refl _).conv (τ.2 p θ η i) _) fun p q α θ η =>
          labelledWithin_compat α (CellFamily.value_spatial τ.1 α θ η) (fun i =>
            conv_compat α c η (congrArg (fun ρ => ρ.I i) (CellFamily.value_spatial τ.1 α θ η))
              (IntSimplex.spatial_comp α θ _).symm) _ _,
        fun p θ η i => (τ.2 p θ η i).conv_right _⟩) ?_ (fun L τ => ?_) fun L τ => ?_).symm
    · intro L L' φ c τ
      exact Subtype.ext (ParameterFamily.ext' fun _ _ _ => rfl)
    · exact Subtype.ext (ParameterFamily.ext' fun p θ η => labelledWithin_of_eq _ _
        (fun i => (intervalsWithin_refl _).conv (τ.2 p θ η i) _)
        (funext fun i => IntSimplex.conv_eq_left (fun _ => rfl) _ _))
    · refine Subtype.ext (ParameterFamily.ext' fun p θ η => Eq.trans ?_
        (OrientedTangSimplex.toLabelled_ofLabelled _).symm)
      exact labelledWithin_congr _ (funext fun i => IntSimplex.conv_eq_right (fun _ => rfl) _ _)
        (fun i => (intervalsWithin_refl _).conv (τ.2 p θ η i) _) (τ.2 p θ η)
  · exact congrArg HomotopyClass.mk (SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ =>
      cutFamily_fromCell σ)

/-- The intervals of a cell over a simplex of its parameters are separated. -/
theorem isSeparatedFamily_cell (J : BoxCell) {p : ℕ}
    (θ : Fin (p + 1) → Fin (J.cell.dim + 1)) (i : Fin 3) :
    IsSeparatedFamily ((J.cell.I i).spatial θ) :=
  IsSeparatedFamily.spatial (fun _ _ h s => J.cell.separated i h s) θ

/-- Families with any intervals, carried into the boxes of the cell. -/
def toCell (J : BoxCell) :
    (parameterDiagram boxParam labelledValues).obj (op J) ⟶ OrientedTang.onCells.obj (op J.cell)
      where
  app L := TypeCat.ofHom fun τ : CellFamily J L.unop.len =>
    ⟨fun p θ η => OrientedTangSimplex.ofLabelled (toIntervals (τ.value θ η)
        (fun i => shrunkFamily ((τ.value θ η).I i)) (fun _ => intervalsWithin_shrunkFamily _)
        (fun _ => isSeparatedFamily_shrunkFamily _) (fun i => (J.cell.I i).spatial θ)
        (isSeparatedFamily_cell J θ)),
      fun p θ η => toIntervals_I _ _ _ _ _ (isSeparatedFamily_cell J θ),
      fun p q α θ η => OrientedTangSimplex.labelledEquiv.injective <| by
        refine (OrientedTangSimplex.toLabelled_spatial _ _).trans ?_
        change _ = OrientedTangSimplex.toLabelled _
        rw [OrientedTangSimplex.toLabelled_ofLabelled, OrientedTangSimplex.toLabelled_ofLabelled]
        exact toIntervals_compat α (τ.value_spatial α θ η)
          (shrunkFamily_compat α (τ.value_spatial α θ η))
          (fun i => (IntSimplex.spatial_comp α θ (J.cell.I i)).symm) _ _ _ _ _ _⟩
  naturality _ _ _ := rfl

/-- A family in the boxes of a cell, shrunk and moved back, is homotopic to itself. -/
theorem mk_fromCell_toCell (J : BoxCell) :
    HomotopyClass.mk ((fromCell J ≫ (aroundCell J).ι) ≫ toCell J) =
      HomotopyClass.mk (𝟙 (OrientedTang.onCells.obj (op J.cell))) := by
  refine (TangleGeneral.mk_eq_of_vertexValues (X := OrientedTang.onCells.obj (op J.cell))
    (Y := OrientedTang.onCells.obj (op J.cell)) (fun L c (σ : TangleFamily J.cell L.unop.len) =>
    ⟨fun p θ η => OrientedTangSimplex.ofLabelled (toIntervals (σ.1 p θ η).toLabelled
      (shrinkPath (c ∘ η) (σ.1 p θ η).I) (within_shrinkPath _ _)
      (fun i => IsSeparatedFamily.conv
        ((congrFun (σ.2.1 p θ η) i).symm ▸ isSeparatedFamily_cell J θ i)
        (isSeparatedFamily_shrunkFamily _) _)
      (fun i => (J.cell.I i).spatial θ) (isSeparatedFamily_cell J θ)),
      fun p θ η => toIntervals_I _ _ _ _ _ (isSeparatedFamily_cell J θ),
      fun p q α θ η => OrientedTangSimplex.labelledEquiv.injective ?_⟩) ?_
    (fun L σ => ?_) fun L σ => ?_).symm
  · refine (OrientedTangSimplex.toLabelled_spatial _ _).trans ?_
    change _ = OrientedTangSimplex.toLabelled _
    rw [OrientedTangSimplex.toLabelled_ofLabelled, OrientedTangSimplex.toLabelled_ofLabelled]
    have e := (OrientedTangSimplex.toLabelled_spatial α (σ.1 p θ η)).symm.trans
      (congrArg OrientedTangSimplex.toLabelled (σ.2.2 p q α θ η))
    exact toIntervals_compat α e
      (fun i => conv_compat α c η (congrArg (fun ρ => ρ.I i) e) (shrunkFamily_compat α e i))
      (fun _ => (IntSimplex.spatial_comp _ _ _).symm) _ _ _ _ _ _
  · intro L L' φ c σ
    exact TangleFamily.ext' fun _ _ _ => rfl
  · refine TangleFamily.ext' fun p θ η => ?_
    have hI : (σ.1 p θ η).toLabelled.I = fun i => (J.cell.I i).spatial θ := σ.2.1 p θ η
    have hs : shrinkPath (fun _ : Fin (p + 1) => (0 : ℝ)) (σ.1 p θ η).I = (σ.1 p θ η).I :=
      funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _
    refine (congrArg OrientedTangSimplex.ofLabelled ?_).trans
      (OrientedTangSimplex.ofLabelled_toLabelled _)
    refine (toIntervals_self _ _ _ _ _ (hs.trans hI).symm _).trans ?_
    exact labelledWithin_of_eq _ _ _ hs
  · exact TangleFamily.ext' fun p θ η => congrArg OrientedTangSimplex.ofLabelled
      (toIntervals_congr (σ.1 p θ η).toLabelled
        (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _) rfl
        (within_shrinkPath _ _)
        (fun i => IsSeparatedFamily.conv
          ((congrFun (σ.2.1 p θ η) i).symm ▸ isSeparatedFamily_cell J θ i)
          (isSeparatedFamily_shrunkFamily _) _)
        (isSeparatedFamily_cell J θ) (fun _ => intervalsWithin_shrunkFamily _)
        (fun _ => isSeparatedFamily_shrunkFamily _) (isSeparatedFamily_cell J θ))

/-- Families shrunk inside themselves. -/
def shrinkCell (J : BoxCell) :
    (parameterDiagram boxParam labelledValues).obj (op J) ⟶
      (parameterDiagram boxParam labelledValues).obj (op J) where
  app L := TypeCat.ofHom fun τ : CellFamily J L.unop.len =>
    CellFamily.ofValue (fun _ θ η => shrunkLabelled (τ.value θ η)) fun _ _ α θ η =>
      (shrunkLabelled_spatial α _).trans (congrArg shrunkLabelled (τ.value_spatial α θ η))
  naturality _ _ _ := rfl

/-- Shrinking is homotopic to the identity. -/
theorem mk_shrinkCell (J : BoxCell) :
    HomotopyClass.mk (shrinkCell J) =
      HomotopyClass.mk (𝟙 ((parameterDiagram boxParam labelledValues).obj (op J))) := by
  refine (TangleGeneral.mk_eq_of_vertexValues
    (X := (parameterDiagram boxParam labelledValues).obj (op J))
    (Y := (parameterDiagram boxParam labelledValues).obj (op J))
    (fun L c (τ : CellFamily J L.unop.len) =>
    CellFamily.ofValue (fun p θ η => labelledWithin (τ.value θ η)
      (shrinkPath (c ∘ η) (τ.value θ η).I) (within_shrinkPath _ _)) fun p q α θ η =>
      labelledWithin_compat α (τ.value_spatial α θ η) (fun i =>
        conv_compat α c η (congrArg (fun ρ => ρ.I i) (τ.value_spatial α θ η))
          (shrunkFamily_compat α (τ.value_spatial α θ η) i)) _ _)
    ?_ (fun L τ => ?_) fun L τ => ?_).symm
  · intro L L' φ c τ
    exact ParameterFamily.ext' fun _ _ _ => rfl
  · exact ParameterFamily.ext' fun p θ η => labelledWithin_of_eq _ _ (within_shrinkPath _ _)
      (funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _)
  · exact ParameterFamily.ext' fun p θ η => labelledWithin_congr _
      (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _) (within_shrinkPath _ _)
      fun _ => intervalsWithin_shrunkFamily _

/-- Any family, moved to a cell and read there, is homotopic to itself. -/
theorem mk_toCell_fromCell (J : BoxCell) :
    HomotopyClass.mk (toCell J ≫ fromCell J ≫ (aroundCell J).ι) =
      HomotopyClass.mk (𝟙 ((parameterDiagram boxParam labelledValues).obj (op J))) := by
  refine Eq.trans ?_ (mk_shrinkCell J)
  refine TangleGeneral.mk_eq_of_vertexValues
    (X := (parameterDiagram boxParam labelledValues).obj (op J))
    (Y := (parameterDiagram boxParam labelledValues).obj (op J))
    (fun L c (τ : CellFamily J L.unop.len) =>
    CellFamily.ofValue (fun p θ η => toIntervals (τ.value θ η)
      (fun i => shrunkFamily ((τ.value θ η).I i))
      (fun _ => intervalsWithin_shrunkFamily _) (fun _ => isSeparatedFamily_shrunkFamily _)
      (fun i => IntSimplex.conv (c ∘ η) ((J.cell.I i).spatial θ)
        (shrunkFamily ((τ.value θ η).I i)))
      fun i => (isSeparatedFamily_cell J θ i).conv (isSeparatedFamily_shrunkFamily _) _)
      fun p q α θ η => toIntervals_compat α (τ.value_spatial α θ η)
        (shrunkFamily_compat α (τ.value_spatial α θ η))
        (fun i => conv_compat α c η (IntSimplex.spatial_comp α θ _).symm
          (shrunkFamily_compat α (τ.value_spatial α θ η) i)) _ _ _ _ _ _)
    ?_ (fun L τ => ?_) fun L τ => ?_
  · intro L L' φ c τ
    exact ParameterFamily.ext' fun _ _ _ => rfl
  · refine ParameterFamily.ext' fun p θ η => ?_
    refine Eq.trans ?_ (OrientedTangSimplex.toLabelled_ofLabelled _).symm
    exact toIntervals_congr (CellFamily.value τ θ η) rfl
      (funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _) _ _ _ _ _ _
  · exact ParameterFamily.ext' fun p θ η => toIntervals_self (CellFamily.value τ θ η) _ _ _ _
      (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _) _

/-- **The families around the cells are all families, up to homotopy.** -/
theorem isWeakEquivalence_aroundInclusion (J : BoxCellᵒᵖ) :
    IsWeakEquivalence (aroundInclusion.app J) := by
  have h₁ : IsWeakEquivalence (fromCell J.unop) :=
    (isWeakEquivalence_cutDiagram J).of_comp_right
      ((isWeakEquivalence_id _).of_homotopyClass_eq (congrArg HomotopyClass.mk
        (SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ =>
          (cutFamily_fromCell σ).symm)))
  exact h₁.of_comp_left (isWeakEquivalence_of_homotopyInverse _ (toCell J.unop)
    (mk_fromCell_toCell J.unop) (mk_toCell_fromCell J.unop))

/-- The values of oriented framed tangles, as constant families of labelled tangles. -/
def tangleValues :
    BoxCell.toIndex.op ⋙ OrientedTang ⟶ parameterDiagram boxParam labelledValues :=
  Functor.whiskerLeft BoxCell.toIndex.op orientedTangIso.hom ≫
    constFamiliesMap boxParam labelledValues

/-- The constant families of tangles are a weak equivalence. -/
theorem isWeakEquivalence_tangleValues (J : BoxCellᵒᵖ) :
    IsWeakEquivalence (tangleValues.app J) :=
  (isWeakEquivalence_of_isIso (orientedTangIso.hom.app _)).comp
    (isWeakEquivalence_constFamilies _ _)

/-- **Oriented framed tangles present a ribbon category**: its values are equivalent to the
diagram of tangles on cells and pictures and its underlying category to the tangles, and its
comparison is the cutting of tangles down to the boxes of the cells. -/
theorem exists_ribbonCategory_tangles :
    ∃ (C : RotatedPictureExtension) (j : Picture.forget.op ⋙ OrientedTang.onCells ⟶ C.G)
      (i : OrientedTang ⟶ C.Y)
      (w : coherentNat (parameterDiagram boxParam labelledValues)
        (BoxCell.toIndex.op ⋙ C.Y) _⦋0⦌),
      (∃ (T : NUpleSimplicialSpace.{0} 3) (c : C.Y ⟶ T),
        Canon.MultiSimplicialSpace.IsInnerCompletion (k := 2) (n := 1) c ∧
          IsDwyerKanEquivalence c ∧ IsKMonoidal 2 0 T ∧ HasAdjoints T) ∧
      (∀ J, IsWeakEquivalence (j.app J)) ∧ (∀ K, IsWeakEquivalence (i.app K)) ∧
        SSet.π₀.mk ((coherentNat.precomp tangleValues (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w) =
          SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerLeft BoxCell.toIndex.op i)) ∧
        SSet.π₀.mk ((coherentNat.precomp (cutDiagram ≫ Functor.whiskerLeft BoxCell.toPicture.op j)
            (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) C.comparison) =
          SSet.π₀.mk ((coherentNat.precomp aroundInclusion
            (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w) :=
  exists_ribbonCategory_of_zigzag _ cutDiagram aroundInclusion tangleValues
    isWeakEquivalence_cutDiagram isWeakEquivalence_aroundInclusion isWeakEquivalence_tangleValues

end HigherFusion

end
