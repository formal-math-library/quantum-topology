import Canon.HigherFusion.Ribbon.Proofs.BeadDiagram
import Canon.HigherFusion.Ribbon.Proofs.FramedCells

/-!
# Tangles with beads in cells and tangles with beads with any intervals

Cuts, selections and moves of the intervals carry colours and heights along, and beads avoid the
intervals throughout.  So the comparison of framed tangles in cells with framed tangles at their
multi-indices lifts to tangles with beads: cutting down the families around the cells and
including them among all families are weak equivalences.

## Main definitions

* `HigherFusion.beadValues`: tangles with beads at the multi-indices of cells.
* `HigherFusion.aroundBeadDiagram`: their families around the cells.
* `HigherFusion.cutBead`: cutting them down to the cells.

## Main results

* `HigherFusion.isWeakEquivalence_cutBead`, `HigherFusion.isWeakEquivalence_aroundBeadInclusion`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat Set
open TangleGeneral.Labels

noncomputable section

namespace HigherFusion

variable {S : Type} {c : ℕ}

namespace BeadLabelled

variable {J : Cell} {p q : ℕ}

/-- A tangle with beads whose intervals are those of a restricted cell, in that cell. -/
def inCell (θ : Fin (p + 1) →o Fin (J.dim + 1)) (a : BeadLabelled S c J.len p)
    (h : a.tangle.I = fun i => (J.I i).spatial θ) : BeadTangleSimplex S c J p :=
  ⟨a.toFramedLabelled.inCell θ h, a.rot_eq, a.colour, a.height, a.isBead⟩

/-- A tangle with beads of a cell, with its intervals. -/
def ofCell (s : BeadTangleSimplex S c J p) : BeadLabelled S c J.len p where
  toFramedLabelled := FramedLabelled.ofCell s.toFramedTangleSimplex
  rot_eq := s.rot_eq
  colour := s.colour
  height := s.height
  isBead := by
    have h := OrientedTangSimplex.ofLabelled_toLabelled s.tangle
    have hM : curvesOf s.tangle.toLabelled = s.toTangleSimplex.points :=
      (congrArg (fun σ : OrientedTangSimplex J.len p => {x | ((0, x) : Total 0 3 p) ∈ σ.M}) h :)
    have hν : normalAt s.tangle.toLabelled = fun x => s.tangle.normal (0, x) :=
      (congrArg (fun σ : OrientedTangSimplex J.len p => fun x => σ.normal (0, x)) h :)
    change IsBeadHeight c (curvesOf s.tangle.toLabelled) (normalAt s.tangle.toLabelled)
      (InIntervals s.tangle.I) s.colour s.height
    rw [hM, hν]
    exact s.isBead

/-- The placement in a cell depends on the tangle with beads alone. -/
theorem inCell_congr {θ : Fin (p + 1) →o Fin (J.dim + 1)} {a b : BeadLabelled S c J.len p}
    (h : a = b) (ha : a.tangle.I = fun i => (J.I i).spatial θ)
    (hb : b.tangle.I = fun i => (J.I i).spatial θ) : a.inCell θ ha = b.inCell θ hb := by
  subst h
  rfl

/-- Placement in cells commutes with restriction. -/
theorem inCell_restrict (α : Fin (q + 1) →o Fin (p + 1)) (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (a : BeadLabelled S c J.len p) (h : a.tangle.I = fun i => (J.I i).spatial θ)
    {a' : BeadLabelled S c J.len q} (e : a.spatial α = a')
    (h' : a'.tangle.I = fun i => (J.I i).spatial (θ.comp α)) :
    (a.inCell θ h).restrict α = a'.inCell (θ.comp α) h' := by
  subst e
  exact BeadTangleSimplex.ext' (FramedLabelled.inCell_restrict α θ a.toFramedLabelled h rfl h')
    rfl rfl

/-- Reading from cells commutes with restriction. -/
theorem ofCell_restrict (α : Fin (q + 1) →o Fin (p + 1)) {s : BeadTangleSimplex S c J p}
    {s' : BeadTangleSimplex S c J q} (e : s.restrict α = s') :
    (ofCell s).spatial α = ofCell s' := by
  subst e
  exact ext' (FramedLabelled.ofCell_restrict α rfl) rfl rfl

/-- The intervals of a tangle with beads of a cell. -/
theorem ofCell_I {θ : Fin (p + 1) →o Fin (J.dim + 1)} {s : BeadTangleSimplex S c J p}
    (h : s.param = θ) : (ofCell s).tangle.I = fun i => (J.I i).spatial θ :=
  FramedLabelled.ofCell_I (s := s.toFramedTangleSimplex) h

/-- A tangle with beads of a cell is the placement of its reading. -/
theorem inCell_ofCell {θ : Fin (p + 1) →o Fin (J.dim + 1)} {s : BeadTangleSimplex S c J p}
    (hs : s.param = θ) {a : BeadLabelled S c J.len p} (e : a = ofCell s)
    (h : a.tangle.I = fun i => (J.I i).spatial θ) : a.inCell θ h = s := by
  subst e
  exact BeadTangleSimplex.ext'
    (FramedLabelled.inCell_ofCell (s := s.toFramedTangleSimplex) hs rfl h) rfl rfl

/-- The reading of a placed tangle with beads is it. -/
theorem ofCell_inCell (θ : Fin (p + 1) →o Fin (J.dim + 1)) (a : BeadLabelled S c J.len p)
    (h : a.tangle.I = fun i => (J.I i).spatial θ) : ofCell (a.inCell θ h) = a :=
  ext' (FramedLabelled.ofCell_inCell θ a.toFramedLabelled h) rfl rfl

end BeadLabelled

variable (S c)

/-- Forgetting colours and heights of tangles with beads with any intervals. -/
def beadToFramed : BeadTang S c ⟶ FramedTang where
  app _ :=
    { app := fun _ => TypeCat.ofHom fun a => a.toFramedLabelled
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- Tangles with beads at the multi-indices of cells, on operators. -/
abbrev beadValues : BoxCellᵒᵖ ⥤ SSet.{0} :=
  BoxCell.toIndex.op ⋙ BeadTang S c

/-- The compatible families of tangles with beads over the parameters of a cell. -/
abbrev BeadCellFamily (J : BoxCell) (n : ℕ) : Type :=
  ParameterFamily ((beadValues S c).obj (op J)) J.cell.dim n

variable {S c}

namespace BeadCellFamily

variable {J : BoxCell} {n : ℕ}

/-- The tangle with beads of a family over a simplex. -/
def value (τ : BeadCellFamily S c J n) {p : ℕ} (θ : Fin (p + 1) →o Fin (J.cell.dim + 1))
    (η : Fin (p + 1) →o Fin (n + 1)) : BeadLabelled S c J.cell.len p :=
  τ.1 p θ η

/-- The tangles with beads of a family are compatible. -/
theorem value_spatial (τ : BeadCellFamily S c J n) {p q : ℕ} (α : Fin (q + 1) →o Fin (p + 1))
    (θ : Fin (p + 1) →o Fin (J.cell.dim + 1)) (η : Fin (p + 1) →o Fin (n + 1)) :
    (τ.value θ η).spatial α = τ.value (θ.comp α) (η.comp α) :=
  τ.2 p q α θ η

/-- The family of compatible tangles with beads. -/
def ofValue (σ : ∀ p, (Fin (p + 1) →o Fin (J.cell.dim + 1)) → (Fin (p + 1) →o Fin (n + 1)) →
      BeadLabelled S c J.cell.len p)
    (h : ∀ p q (α : Fin (q + 1) →o Fin (p + 1)) θ η,
      (σ p θ η).spatial α = σ q (θ.comp α) (η.comp α)) : BeadCellFamily S c J n :=
  ⟨σ, h⟩

end BeadCellFamily

variable (S c)

/-- The framed tangles of families of tangles with beads. -/
def beadValuesForget :
    parameterDiagram boxParam (beadValues S c) ⟶ parameterDiagram boxParam framedValues :=
  parameterMap boxParam (Functor.whiskerLeft BoxCell.toIndex.op (beadToFramed S c))

/-- The families of tangles with beads with framed tangles around the cell. -/
def aroundBeadCell (J : BoxCell) :
    ((parameterDiagram boxParam (beadValues S c)).obj (op J)).Subcomplex :=
  (aroundFramedCell J).preimage ((beadValuesForget S c).app (op J))

/-- Operators keep the families of tangles with beads around the cells. -/
theorem map_mem_aroundBeadCell {J K : BoxCellᵒᵖ} (e : K ⟶ J) {L : SimplexCategoryᵒᵖ}
    (τ : ((parameterDiagram boxParam (beadValues S c)).obj K).obj L)
    (hτ : τ ∈ (aroundBeadCell S c K.unop).obj L) :
    ((parameterDiagram boxParam (beadValues S c)).map e).app L τ ∈
      (aroundBeadCell S c J.unop).obj L := by
  exact map_mem_aroundFramedCell e (((beadValuesForget S c).app K).app L τ) hτ

/-- The families of tangles with beads around the cells, on operators. -/
def aroundBeadDiagram : BoxCellᵒᵖ ⥤ SSet.{0} where
  obj J := (aroundBeadCell S c J.unop : SSet.{0})
  map {J K} e := SSet.Subcomplex.lift
    ((aroundBeadCell S c J.unop).ι ≫ (parameterDiagram boxParam (beadValues S c)).map e) (by
      rintro L _ ⟨⟨τ, hτ⟩, rfl⟩
      exact map_mem_aroundBeadCell S c e τ hτ)
  map_id J := by
    ext L τ : 4
    exact Subtype.ext (congrArg (fun t => t.app L τ.1)
      ((parameterDiagram boxParam (beadValues S c)).map_id J) :)
  map_comp e e' := by
    ext L τ : 4
    exact Subtype.ext (congrArg (fun t => t.app L τ.1)
      ((parameterDiagram boxParam (beadValues S c)).map_comp e e') :)

/-- The inclusion of the families around the cells among all. -/
def aroundBeadInclusion :
    aroundBeadDiagram S c ⟶ parameterDiagram boxParam (beadValues S c) where
  app J := (aroundBeadCell S c J.unop).ι
  naturality _ _ _ := rfl

variable {S c}
variable {J : BoxCell} {n : ℕ}

/-- A family of tangles with beads around a cell: its intervals contain those of the cell. -/
def BeadCellFamily.IsAround (τ : BeadCellFamily S c J n) : Prop :=
  ∀ p (θ : Fin (p + 1) →o Fin (J.cell.dim + 1)) η i,
    IntervalsWithin ((τ.value θ η).tangle.I i) ((J.cell.I i).spatial θ)

/-- A family of tangles with beads around a cell, cut down to it. -/
def cutBeadFamily (τ : BeadCellFamily S c J n) (h : τ.IsAround) :
    SectionFamily (beadTangleProj S c J.cell) n :=
  ⟨fun p θ η => ((τ.value θ η).within (fun i => (J.cell.I i).spatial θ) (h p θ η)).inCell θ rfl,
    fun _ _ _ => rfl, fun _ _ α θ η =>
      BeadLabelled.inCell_restrict α θ _ rfl (BeadLabelled.within_compat α
        (τ.value_spatial α θ η) (fun i => (IntSimplex.spatial_comp α θ (J.cell.I i)).symm) _ _)
        rfl⟩

/-- Cutting commutes with the operators, colours and heights included. -/
theorem pull_bead_within_inCell {K : BoxCell} (e : J ⟶ K) {p : ℕ}
    (θ : Fin (p + 1) →o Fin (J.cell.dim + 1)) (a : BeadLabelled S c K.cell.len p)
    (h : ∀ i, IntervalsWithin (a.tangle.I i) ((K.cell.I i).spatial (e.1.1.comp θ)))
    (h' : ∀ i, IntervalsWithin ((a.reindex e.1.2).tangle.I i) ((J.cell.I i).spatial θ)) :
    ((a.within _ h).inCell (e.1.1.comp θ) rfl).pull (J := J.cell) (K := K.cell) e θ rfl =
      ((a.reindex e.1.2).within _ h').inCell θ rfl := by
  have hf := pull_within_inCell e θ a.toFramedLabelled h h'
  let A := curvesOf (a.within _ h).tangle
  let B := curvesOf ((a.reindex e.1.2).within _ h').tangle
  have hM : (((a.within _ h).inCell (e.1.1.comp θ) rfl).toTangleSimplex.pull (J := J.cell)
      (K := K.cell) e θ rfl).points = B :=
    congrArg (fun s : FramedTangleSimplex J.cell p => s.toTangleSimplex.points) hf
  have hA : B ⊆ A := hM ▸ TangleSimplex.points_pull_subset (J := J.cell) (K := K.cell) e θ _ rfl
  have hR : B ⊆ curvesOf (a.toFramedLabelled.reindex e.1.2).tangle := fun _ hy => hy.1
  refine BeadTangleSimplex.ext' hf ?_ ?_
  · change colourOn _ (colourOn A a.colour) = colourOn B (colourOn _ a.colour)
    rw [hM, colourOn_colourOn hA, colourOn_colourOn hR]
  · change Set.indicator _ (A.indicator a.height) = B.indicator (Set.indicator _ a.height)
    rw [hM, indicator_indicator, indicator_indicator, inter_eq_left.2 hA, inter_eq_left.2 hR]

variable (S c) in
/-- Families of tangles with beads around the cells cut down to them, naturally in the operators. -/
def cutBead : aroundBeadDiagram S c ⟶ beadTangleDiagram S c where
  app J :=
    { app := fun L => TypeCat.ofHom fun τ => cutBeadFamily (J := J.unop) τ.1 τ.2
      naturality := fun L L' φ => by
        ext τ : 3
        exact SectionFamily.ext' fun _ _ _ => rfl }
  naturality J K e := by
    ext L τ : 4
    exact SectionFamily.ext' fun p θ η =>
      (pull_bead_within_inCell e.unop θ (BeadCellFamily.value τ.1 (e.unop.1.1.comp θ) η)
        (τ.2 p (e.unop.1.1.comp θ) η) (map_mem_aroundBeadCell S c e τ.1 τ.2 p θ η)).symm

variable (S c) in
/-- Tangles with beads in the boxes of a cell, as families around it. -/
def fromBeadCell (J : BoxCell) :
    (beadTangleDiagram S c).obj (op J) ⟶ (aroundBeadCell S c J : SSet.{0}) where
  app L := TypeCat.ofHom fun σ : SectionFamily (beadTangleProj S c J.cell) L.unop.len =>
    ⟨BeadCellFamily.ofValue (fun p θ η => BeadLabelled.ofCell (σ.1 p θ η))
      fun p q α θ η => BeadLabelled.ofCell_restrict α (σ.2.2 p q α θ η),
      ((fromFramedCell J).app L (beadFamilyForget σ)).2⟩
  naturality _ _ _ := rfl

/-- Tangles with beads in the boxes of a cell are not changed by cutting. -/
theorem cutBead_fromBeadCell (J : BoxCell) :
    fromBeadCell S c J ≫ (cutBead S c).app (op J) = 𝟙 _ := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ => ?_
  change SectionFamily (beadTangleProj S c J.cell) L.unop.len at σ
  refine SectionFamily.ext' fun p θ η => ?_
  have hs := (beadFamilyForget σ).param_eq p θ η
  refine BeadLabelled.inCell_ofCell hs ?_ _
  exact BeadLabelled.within_of_eq _ _ _ (BeadLabelled.ofCell_I hs).symm

variable (S c) in
/-- Cutting a family with beads around a cell gradually. -/
def cutBeadPath (J : BoxCell) :
    ValuePath (𝟙 (aroundBeadCell S c J : SSet.{0}))
      ((cutBead S c).app (op J) ≫ fromBeadCell S c J) where
  value _ t τ :=
    ⟨BeadCellFamily.ofValue (fun p θ η => (BeadCellFamily.value τ.1 θ η).within
        (fun i => IntSimplex.conv (t ∘ η) ((BeadCellFamily.value τ.1 θ η).tangle.I i)
          ((J.cell.I i).spatial θ))
        fun i => (intervalsWithin_refl _).conv (τ.2 p θ η i) _) fun p q α θ η =>
        BeadLabelled.within_compat α (BeadCellFamily.value_spatial τ.1 α θ η) (fun i =>
          conv_compat α t η
            (congrArg (fun a => a.tangle.I i) (BeadCellFamily.value_spatial τ.1 α θ η))
            (IntSimplex.spatial_comp α θ _).symm) _ _,
      fun p θ η i => (τ.2 p θ η i).conv_right _⟩
  map_value _ _ _ := Subtype.ext (ParameterFamily.ext' fun _ _ _ => rfl)
  value_zero _ τ := Subtype.ext (ParameterFamily.ext' fun p θ η => BeadLabelled.within_of_eq _ _
    (fun i => (intervalsWithin_refl _).conv (τ.2 p θ η i) _)
    (funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _))
  value_one _ τ := by
    refine Subtype.ext (ParameterFamily.ext' fun p θ η =>
      Eq.trans ?_ (BeadLabelled.ofCell_inCell θ _ rfl).symm)
    exact BeadLabelled.within_congr _
      (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _)
      (fun i => (intervalsWithin_refl _).conv (τ.2 p θ η i) _) (τ.2 p θ η)

/-- **Cutting tangles with beads down to the cells is a weak equivalence.** -/
theorem isWeakEquivalence_cutBead (J : BoxCellᵒᵖ) :
    IsWeakEquivalence ((cutBead S c).app J) :=
  isWeakEquivalence_of_homotopyInverse _ (fromBeadCell S c J.unop)
    (cutBeadPath S c J.unop).mk_eq.symm
    (congrArg HomotopyClass.mk (cutBead_fromBeadCell J.unop))

variable (S c) in
/-- Tangles with beads with any intervals, carried into the boxes of the cell. -/
def toBeadCell (J : BoxCell) :
    (parameterDiagram boxParam (beadValues S c)).obj (op J) ⟶
      (beadTangleDiagram S c).obj (op J) where
  app L := TypeCat.ofHom fun τ : BeadCellFamily S c J L.unop.len =>
    ⟨fun _ θ η => ((τ.value θ η).toIntervals
        (fun i => shrunkFamily ((τ.value θ η).tangle.I i)) (fun _ => intervalsWithin_shrunkFamily _)
        (fun _ => isSeparatedFamily_shrunkFamily _) (fun i => (J.cell.I i).spatial θ)
        (isSeparatedFamily_cell J θ)).inCell θ (BeadLabelled.toIntervals_I _ _ _ _ _ _),
      fun _ _ _ => rfl, fun _ _ α θ η =>
        BeadLabelled.inCell_restrict α θ _ _ (BeadLabelled.toIntervals_compat α
          (τ.value_spatial α θ η)
          (fun i => shrunkFamily_compat α
            (congrArg (fun a => a.tangle) (τ.value_spatial α θ η)) i)
          (fun i => (IntSimplex.spatial_comp α θ (J.cell.I i)).symm) _ _ _ _ _ _) _⟩
  naturality _ _ _ := rfl

variable (S c) in
/-- Shrinking a tangle with beads of a cell and moving it back, gradually. -/
def returnBeadPath (J : BoxCell) :
    ValuePath (𝟙 ((beadTangleDiagram S c).obj (op J)))
      ((fromBeadCell S c J ≫ (aroundBeadCell S c J).ι) ≫ toBeadCell S c J) where
  value L t (σ : SectionFamily (beadTangleProj S c J.cell) L.unop.len) :=
    ⟨fun p θ η => ((BeadLabelled.ofCell (σ.1 p θ η)).toIntervals
      (shrinkPath (t ∘ η) (BeadLabelled.ofCell (σ.1 p θ η)).tangle.I) (within_shrinkPath _ _)
      (fun i => IsSeparatedFamily.conv
        ((congrFun (BeadLabelled.ofCell_I ((beadFamilyForget σ).param_eq p θ η)) i).symm ▸
          isSeparatedFamily_cell J θ i)
        (isSeparatedFamily_shrunkFamily _) _)
      (fun i => (J.cell.I i).spatial θ) (isSeparatedFamily_cell J θ)).inCell θ
        (BeadLabelled.toIntervals_I _ _ _ _ _ _),
      fun _ _ _ => rfl, fun p q α θ η => by
        have e := BeadLabelled.ofCell_restrict α (σ.2.2 p q α θ η)
        exact BeadLabelled.inCell_restrict α θ _ _ (BeadLabelled.toIntervals_compat α e
          (fun i => conv_compat α t η (congrArg (fun a => a.tangle.I i) e)
            (shrunkFamily_compat α (congrArg (fun a => a.tangle) e) i))
          (fun _ => (IntSimplex.spatial_comp _ _ _).symm) _ _ _ _ _ _) _⟩
  map_value _ _ _ := SectionFamily.ext' fun _ _ _ => rfl
  value_zero L σ := by
    change SectionFamily (beadTangleProj S c J.cell) L.unop.len at σ
    refine SectionFamily.ext' fun p θ η => ?_
    have hs' := (beadFamilyForget σ).param_eq p θ η
    refine BeadLabelled.inCell_ofCell hs' ?_ _
    have hs : shrinkPath (fun _ : Fin (p + 1) => (0 : ℝ))
        (BeadLabelled.ofCell (σ.1 p θ η)).tangle.I =
          (BeadLabelled.ofCell (σ.1 p θ η)).tangle.I :=
      funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _
    refine (BeadLabelled.toIntervals_self _ _ _ _ _
      (hs.trans (BeadLabelled.ofCell_I hs')).symm _).trans ?_
    exact BeadLabelled.within_of_eq _ _ _ hs
  value_one L σ := SectionFamily.ext' fun p θ η => BeadLabelled.inCell_congr
    (BeadLabelled.toIntervals_congr _
      (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _) rfl _ _ _ _ _ _) _ _

variable (S c) in
/-- Families of tangles with beads shrunk inside themselves. -/
def shrinkBeadCell (J : BoxCell) :
    (parameterDiagram boxParam (beadValues S c)).obj (op J) ⟶
      (parameterDiagram boxParam (beadValues S c)).obj (op J) where
  app L := TypeCat.ofHom fun τ : BeadCellFamily S c J L.unop.len =>
    BeadCellFamily.ofValue (fun _ θ η => (τ.value θ η).within
      (fun i => shrunkFamily ((τ.value θ η).tangle.I i)) fun _ => intervalsWithin_shrunkFamily _)
      fun _ _ α θ η => BeadLabelled.within_compat α (τ.value_spatial α θ η)
        (fun i => shrunkFamily_compat α
          (congrArg (fun a => a.tangle) (τ.value_spatial α θ η)) i) _ _
  naturality _ _ _ := rfl

variable (S c) in
/-- Shrinking a family with beads inside itself gradually. -/
def shrinkingBeadPath (J : BoxCell) :
    ValuePath (𝟙 ((parameterDiagram boxParam (beadValues S c)).obj (op J)))
      (shrinkBeadCell S c J) where
  value L t (τ : BeadCellFamily S c J L.unop.len) :=
    BeadCellFamily.ofValue (fun _ θ η => (τ.value θ η).within
      (shrinkPath (t ∘ η) (τ.value θ η).tangle.I) (within_shrinkPath _ _)) fun _ _ α θ η =>
      BeadLabelled.within_compat α (τ.value_spatial α θ η) (fun i =>
        conv_compat α t η (congrArg (fun a => a.tangle.I i) (τ.value_spatial α θ η))
          (shrunkFamily_compat α (congrArg (fun a => a.tangle) (τ.value_spatial α θ η)) i)) _ _
  map_value _ _ _ := ParameterFamily.ext' fun _ _ _ => rfl
  value_zero _ _ := ParameterFamily.ext' fun _ _ _ => BeadLabelled.within_of_eq _ _
    (within_shrinkPath _ _) (funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _)
  value_one _ _ := ParameterFamily.ext' fun _ _ _ => BeadLabelled.within_congr _
    (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _) (within_shrinkPath _ _)
    fun _ => intervalsWithin_shrunkFamily _

variable (S c) in
/-- Moving a family with beads back from the cell gradually. -/
def backBeadPath (J : BoxCell) :
    ValuePath (toBeadCell S c J ≫ fromBeadCell S c J ≫ (aroundBeadCell S c J).ι)
      (shrinkBeadCell S c J) where
  value L t (τ : BeadCellFamily S c J L.unop.len) :=
    BeadCellFamily.ofValue (fun p θ η => (τ.value θ η).toIntervals
      (fun i => shrunkFamily ((τ.value θ η).tangle.I i))
      (fun _ => intervalsWithin_shrunkFamily _) (fun _ => isSeparatedFamily_shrunkFamily _)
      (fun i => IntSimplex.conv (t ∘ η) ((J.cell.I i).spatial θ)
        (shrunkFamily ((τ.value θ η).tangle.I i)))
      fun i => (isSeparatedFamily_cell J θ i).conv (isSeparatedFamily_shrunkFamily _) _)
      fun p q α θ η => BeadLabelled.toIntervals_compat α (τ.value_spatial α θ η)
        (fun i => shrunkFamily_compat α
          (congrArg (fun a => a.tangle) (τ.value_spatial α θ η)) i)
        (fun i => conv_compat α t η (IntSimplex.spatial_comp α θ _).symm
          (shrunkFamily_compat α (congrArg (fun a => a.tangle) (τ.value_spatial α θ η)) i))
        _ _ _ _ _ _
  map_value _ _ _ := ParameterFamily.ext' fun _ _ _ => rfl
  value_zero L τ := by
    refine ParameterFamily.ext' fun p θ η => ?_
    refine Eq.trans ?_ (BeadLabelled.ofCell_inCell θ _ _).symm
    exact BeadLabelled.toIntervals_congr (BeadCellFamily.value τ θ η) rfl
      (funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _) _ _ _ _ _ _
  value_one L τ := ParameterFamily.ext' fun p θ η =>
    BeadLabelled.toIntervals_self (BeadCellFamily.value τ θ η) _ _ _ _
      (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _) _

/-- **The families of tangles with beads around the cells are all, up to homotopy.** -/
theorem isWeakEquivalence_aroundBeadInclusion (J : BoxCellᵒᵖ) :
    IsWeakEquivalence ((aroundBeadInclusion S c).app J) := by
  have h₁ : IsWeakEquivalence (fromBeadCell S c J.unop) :=
    (isWeakEquivalence_cutBead J).of_comp_right
      ((cutBead_fromBeadCell J.unop).symm ▸ isWeakEquivalence_id _)
  exact h₁.of_comp_left (isWeakEquivalence_of_homotopyInverse _ (toBeadCell S c J.unop)
    (returnBeadPath S c J.unop).mk_eq.symm
    ((backBeadPath S c J.unop).mk_eq.trans (shrinkingBeadPath S c J.unop).mk_eq.symm))

end HigherFusion

end
