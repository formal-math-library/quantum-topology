import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Curves
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscEvaluation
import Canon.FusionFieldTheory.Proofs.Rotation.EmptyFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam

/-!
# The rim of a family of squares

Consider a family of squares of bordisms with a frame of the plane whose top faces are products
of a family of coloured curves and whose bottom and side faces have no point.  The faces give a
family of boundaries of squares of coloured curves: the curves on the top, the empty curves
elsewhere.  The boundaries of the squares are carried to the products of these by moving the
intervals of the empty faces linearly, and nothing else.

## Main definitions

* `FusionFieldTheory.RotationSphere.IsTopFace`: the faces over the last end of the last time.
* `FusionFieldTheory.RotationSphere.RimData`: the squares and curves with the three conditions.
* `FusionFieldTheory.RotationSphere.RimData.boundaryCurves`: the boundaries of coloured curves.
* `FusionFieldTheory.RotationSphere.RimData.rim`: the homotopy of boundaries of squares.

## Main results

* `FusionFieldTheory.RotationSphere.RimData.rim_natural`: it is natural in the index.
* `FusionFieldTheory.RotationSphere.RimData.ι₀_rim`: it starts at the boundaries of the squares.
* `FusionFieldTheory.RotationSphere.RimData.ι₁_rim`: it ends at the products of the curves.
* `FusionFieldTheory.RotationSphere.RimData.boundaryCurves_translate`,
  `FusionFieldTheory.RotationSphere.RimData.rim_translate`: if rotations move one family of
  parameters to another on the curves and squares, they do so on the boundaries and the rim.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  Canon.Bordism
open CobordismLow.Local (Index unitIndex part boundary face vertexMap labelMap)
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open CobordismLow.Slices (Directions colouredFrameType colouredFields forgetLast suspBordism
  suspGrid suspPart total_suspBordism)

noncomputable section

namespace FusionFieldTheory.RotationSphere

open Rotation

variable {d d' : Index 2}

/-- The faces of the square lying over the last end of the last time. -/
def IsTopFace (f : discIndex ⟶ d) : Prop := ∀ j, vertexMap f 1 j = (1 : Fin 2)

/-- A face of a top face is a top face. -/
theorem IsTopFace.comp {f : discIndex ⟶ d} (h : IsTopFace f) (u : d ⟶ d') :
    IsTopFace (f ≫ u) := fun j ↦ by
  rw [CobordismLow.Local.vertexMap_comp]
  exact h _

/-- A proper face of the square which is not a top face is a bottom face, a side face or carries
no label. -/
theorem cases_of_not_isTopFace {f : discIndex ⟶ d}
    (hf : face f ∈ boundary 1 unitIndex) (h : ¬IsTopFace f) :
    (∀ j, vertexMap f 1 j = (0 : Fin 2)) ∨ (∃ i : Fin 2, ∀ j, vertexMap f 0 j = i) ∨
      ∀ γ, labelMap (m := d.1) (a := d.2) f (Fin.succ γ) = 0 := by
  by_contra hc
  simp only [not_or, not_exists] at hc
  obtain ⟨h₀, h₁, h₂⟩ := hc
  obtain ⟨j₁, hj₁⟩ := not_forall.1 h
  obtain ⟨j₀, hj₀⟩ := not_forall.1 h₀
  obtain ⟨γ, hγ⟩ := not_forall.1 h₂
  have key : ∀ x : Fin 2, x ≠ 1 → x = 0 := by decide
  have key' : ∀ x : Fin 2, x ≠ 0 → x = 1 := by decide
  refine hf (Prod.ext (funext fun i ↦ ?_) ?_)
  · refine Finset.eq_univ_of_forall fun x ↦ Finset.mem_image.2 ?_
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · obtain ⟨j, hj⟩ := not_forall.1 (h₁ (1 - x))
      refine ⟨j, Finset.mem_univ _, ?_⟩
      have k : ∀ x y : Fin 2, y ≠ 1 - x → y = x := by decide
      exact k _ _ hj
    · rcases Fin.exists_fin_two.1 ⟨x, rfl⟩ with rfl | rfl
      · exact ⟨j₁, Finset.mem_univ _, key _ hj₁⟩
      · exact ⟨j₀, Finset.mem_univ _, key' _ hj₀⟩
  · refine Finset.eq_univ_of_forall fun β ↦ CobordismLow.Local.mem_labels.2 ?_
    rwa [Subsingleton.elim β γ]

/-- Products of grids commute with reindexing. -/
theorem suspGrid_reindex {k k' : Fin 2 → ℕ} {a b : SimplexCategory}
    (I : IntervalGrid (fun j : Fin 1 ↦ k j.castSucc) b.len)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (suspGrid I).reindex g f = suspGrid (I.reindex (fun j ↦ g j.castSucc) f) :=
  funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- Squares of bordisms with a frame of the plane over parameters, with curves whose products are
their top faces, the other faces being empty. -/
structure RimData (S : SSet.{0}) where
  /-- The squares. -/
  square : S ⟶ (fieldBord (frameType 2 2)).obj discIndex
  /-- The curves. -/
  curve : S ⟶ (colouredFields Directions).obj discIndex
  /-- The top faces are the products of the curves. -/
  top : ∀ {d : Index 2} (f : discIndex ⟶ d), IsTopFace f →
    square ≫ (fieldBord (frameType 2 2)).map f =
      curve ≫ (colouredFields Directions).map f ≫ fieldProduct.app d
  /-- The bottom faces are empty. -/
  bottom : ∀ {d : Index 2} (f : discIndex ⟶ d) (L : SimplexCategoryᵒᵖ) (x : S.obj L),
    (∀ j, vertexMap f 1 j = (0 : Fin 2)) →
      (show StructuredFamily (fieldStructure (frameType 2 2)) _ (fun i ↦ (d.2.unop i).len) L.unop
        from ((fieldBord (frameType 2 2)).map f).app L (square.app L x)).family.total = ∅
  /-- The side faces are empty. -/
  side : ∀ {d : Index 2} (f : discIndex ⟶ d) (L : SimplexCategoryᵒᵖ) (x : S.obj L) (i : Fin 2),
    (∀ j, vertexMap f 0 j = i) →
      (show StructuredFamily (fieldStructure (frameType 2 2)) _ (fun i ↦ (d.2.unop i).len) L.unop
        from ((fieldBord (frameType 2 2)).map f).app L (square.app L x)).family.total = ∅

namespace RimData

variable {S : SSet.{0}} (R : RimData S)

/-- A face of a square. -/
def squareValue (f : discIndex ⟶ d) {L : SimplexCategoryᵒᵖ} (x : S.obj L) :
    StructuredFamily (fieldStructure (frameType 2 2)) (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop :=
  ((fieldBord (frameType 2 2)).map f).app L (R.square.app L x)

/-- A face of the curves. -/
def curveValue (f : discIndex ⟶ d) {L : SimplexCategoryᵒᵖ} (x : S.obj L) :
    StructuredFamily (fieldStructure (colouredFrameType Directions))
      (Bridge.toCanonGamma.obj d.1).card (fun i : Fin 1 ↦ (d.2.unop i.castSucc).len) L.unop :=
  ((colouredFields Directions).map f).app L (R.curve.app L x)

/-- The faces of the squares are natural. -/
theorem squareValue_comp (f : discIndex ⟶ d) (u : d ⟶ d') {L : SimplexCategoryᵒᵖ} (x : S.obj L) :
    R.squareValue (f ≫ u) x = (R.squareValue f x).reindex (Bridge.toCanonGamma.map u.1).toFun
      (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _) :=
  (congrArg (fun t ↦ t.app L (R.square.app L x)) ((fieldBord (frameType 2 2)).map_comp f u)).trans
    (fieldBord_map_apply u _)

/-- The faces of the curves are natural. -/
theorem curveValue_comp (f : discIndex ⟶ d) (u : d ⟶ d') {L : SimplexCategoryᵒᵖ} (x : S.obj L) :
    R.curveValue (f ≫ u) x = (R.curveValue f x).reindex (Bridge.toCanonGamma.map u.1).toFun
      (fun i : Fin 1 ↦ (u.2.unop i.castSucc).toOrderHom) (𝟙 _) :=
  (congrArg (fun t ↦ t.app L (R.curve.app L x))
    ((colouredFields Directions).map_comp f u)).trans (fieldBord_map_apply (forgetLast.map u) _)

/-- The faces of the squares are natural in the parameters. -/
theorem squareValue_map (f : discIndex ⟶ d) {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    (x : S.obj L) :
    R.squareValue f (S.map θ x) =
      (R.squareValue f x).reindex some (fun _ ↦ OrderHom.id) θ.unop :=
  (congrArg (((fieldBord (frameType 2 2)).map f).app L') (NatTrans.naturality_apply R.square θ x)
    ).trans (NatTrans.naturality_apply ((fieldBord (frameType 2 2)).map f) θ _)

/-- The faces of the curves are natural in the parameters. -/
theorem curveValue_map (f : discIndex ⟶ d) {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    (x : S.obj L) :
    R.curveValue f (S.map θ x) =
      (R.curveValue f x).reindex some (fun _ ↦ OrderHom.id) θ.unop :=
  (congrArg (((colouredFields Directions).map f).app L') (NatTrans.naturality_apply R.curve θ x)
    ).trans (NatTrans.naturality_apply ((colouredFields Directions).map f) θ _)

/-- A top face of a square is the product of that of the curves. -/
theorem squareValue_top {f : discIndex ⟶ d} (h : IsTopFace f) {L : SimplexCategoryᵒᵖ}
    (x : S.obj L) : R.squareValue f x = (fieldProduct.app d).app L (R.curveValue f x) :=
  congrArg (fun t : S ⟶ (fieldBord (frameType 2 2)).obj d ↦ t.app L x) (R.top f h)

/-- On a top face the grid is the product grid of the curves. -/
theorem intervals_squareValue_top {f : discIndex ⟶ d} (h : IsTopFace f)
    {L : SimplexCategoryᵒᵖ} (x : S.obj L) :
    (R.squareValue f x).family.intervals = suspGrid (R.curveValue f x).family.intervals := by
  rw [R.squareValue_top h]
  rfl

/-- The proper faces of a square other than the top ones are empty. -/
theorem total_squareValue {f : discIndex ⟶ d} (hf : face f ∈ boundary 1 unitIndex)
    (h : ¬IsTopFace f) {L : SimplexCategoryᵒᵖ} (x : S.obj L) :
    (R.squareValue f x).family.total = ∅ := by
  rcases cases_of_not_isTopFace hf h with h₀ | ⟨i, hi⟩ | h₂
  · exact R.bottom f L x h₀
  · exact R.side f L x i hi
  · refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
    rw [squareValue, fieldBord_map_apply] at hp
    obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hp
    obtain ⟨-, β, hβ, -⟩ := (hβ' : p ∈ reindexPart _ _ _ _ _ β')
    change finSuccEquiv _ (labelMap (m := d.1) (a := d.2) f β.succ) = some β' at hβ
    have h₀ := h₂ β
    cases hβ.symm.trans ((congrArg (finSuccEquiv _) h₀).trans finSuccEquiv_zero)

/-- Where a square is empty over a top face so are the curves. -/
theorem total_curveValue {f : discIndex ⟶ d} (hf : face f ∈ boundary 1 unitIndex)
    (h : ¬IsTopFace f) (u : d ⟶ d') (hu : IsTopFace (f ≫ u)) {L : SimplexCategoryᵒᵖ}
    (x : S.obj L) : (R.curveValue (f ≫ u) x).family.total = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
  have he : (R.squareValue (f ≫ u) x).family.total = ∅ := by
    rw [squareValue_comp]
    exact total_reindex_eq_empty (R.total_squareValue hf h x) _ _ _
  have hq : (((p.1.1, ![p.1.2 0, 1 / 2]), p.2) : Point 2 L.unop.len) ∈
      (suspBordism (k := fun i ↦ (d'.2.unop i).len) (R.curveValue (f ≫ u) x).family).total := by
    rw [total_suspBordism]
    refine ⟨by norm_num, ?_⟩
    have hdrop : CobordismLow.Slices.dropPoint
        (((p.1.1, ![p.1.2 0, 1 / 2]), p.2) : Point 2 L.unop.len) = p :=
      Prod.ext (Prod.ext rfl (funext fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rfl)) rfl
    rw [hdrop]
    exact hp
  have := R.squareValue_top hu x
  rw [this] at he
  exact (he ▸ hq : _ ∈ (∅ : Set (Point 2 L.unop.len)))

open Classical in
/-- A face of the boundary of coloured curves: on top the curves, elsewhere empty. -/
def boundaryValue (f : discIndex ⟶ d) {L : SimplexCategoryᵒᵖ} (x : S.obj L) :
    StructuredFamily (fieldStructure (colouredFrameType Directions))
      (Bridge.toCanonGamma.obj d.1).card (fun i : Fin 1 ↦ (d.2.unop i.castSucc).len) L.unop :=
  if IsTopFace f then R.curveValue f x
  else emptyFamily _ (R.curveValue f x).family.intervals

open Classical in
/-- A face of the rim: on top the product of the curves, elsewhere empty with moving intervals. -/
def rimValue (f : discIndex ⟶ d) {L : SimplexCategoryᵒᵖ} (x : S.obj L)
    (t : (Δ[1] : SSet.{0}).obj L) :
    StructuredFamily (fieldStructure (frameType 2 2)) (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop :=
  if IsTopFace f then (fieldProduct.app d).app L (R.curveValue f x)
  else emptyFamily _ ((R.squareValue f x).family.intervals.combine
    (suspGrid (R.curveValue f x).family.intervals) (edgeParam t))

/-- The boundary of curves on a top face. -/
theorem boundaryValue_top {f : discIndex ⟶ d} (h : IsTopFace f) {L : SimplexCategoryᵒᵖ}
    (x : S.obj L) : R.boundaryValue f x = R.curveValue f x :=
  if_pos h

/-- The boundary of curves elsewhere. -/
theorem boundaryValue_not_top {f : discIndex ⟶ d} (h : ¬IsTopFace f) {L : SimplexCategoryᵒᵖ}
    (x : S.obj L) :
    R.boundaryValue f x = emptyFamily _ (R.curveValue f x).family.intervals :=
  if_neg h

/-- The rim on a top face is the face of the square. -/
theorem rimValue_top {f : discIndex ⟶ d} (h : IsTopFace f) {L : SimplexCategoryᵒᵖ}
    (x : S.obj L) (t : (Δ[1] : SSet.{0}).obj L) : R.rimValue f x t = R.squareValue f x :=
  (if_pos h).trans (R.squareValue_top h x).symm

/-- The rim elsewhere. -/
theorem rimValue_not_top {f : discIndex ⟶ d} (h : ¬IsTopFace f) {L : SimplexCategoryᵒᵖ}
    (x : S.obj L) (t : (Δ[1] : SSet.{0}).obj L) :
    R.rimValue f x t = emptyFamily _ ((R.squareValue f x).family.intervals.combine
      (suspGrid (R.curveValue f x).family.intervals) (edgeParam t)) :=
  if_neg h

/-- The faces of the boundary of curves are natural. -/
theorem boundaryValue_comp {f : discIndex ⟶ d} (hf : face f ∈ boundary 1 unitIndex)
    (u : d ⟶ d') {L : SimplexCategoryᵒᵖ} (x : S.obj L) :
    R.boundaryValue (f ≫ u) x = (R.boundaryValue f x).reindex
      (Bridge.toCanonGamma.map u.1).toFun
      (fun i : Fin 1 ↦ (u.2.unop i.castSucc).toOrderHom) (𝟙 _) := by
  by_cases h : IsTopFace f
  · rw [R.boundaryValue_top (h.comp u), R.boundaryValue_top h]
    exact R.curveValue_comp f u x
  · rw [R.boundaryValue_not_top h, reindex_emptyFamily]
    by_cases hu : IsTopFace (f ≫ u)
    · rw [R.boundaryValue_top hu]
      refine eq_emptyFamily ?_ (R.total_curveValue hf h u hu x)
      rw [curveValue_comp]
      rfl
    · rw [R.boundaryValue_not_top hu, curveValue_comp]
      rfl

/-- The faces of the rim are natural. -/
theorem rimValue_comp {f : discIndex ⟶ d} (hf : face f ∈ boundary 1 unitIndex)
    (u : d ⟶ d') {L : SimplexCategoryᵒᵖ} (x : S.obj L) (t : (Δ[1] : SSet.{0}).obj L) :
    R.rimValue (f ≫ u) x t = (R.rimValue f x t).reindex (Bridge.toCanonGamma.map u.1).toFun
      (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _) := by
  have hmap : (edgeParam t).comp (Canon.TopologicalSimplex.map (𝟙 L.unop)) = edgeParam t := by
    rw [Canon.TopologicalSimplex.map_id]
    exact ContinuousMap.comp_id _
  by_cases h : IsTopFace f
  · rw [R.rimValue_top (h.comp u), R.rimValue_top h]
    exact R.squareValue_comp f u x
  · rw [R.rimValue_not_top h, reindex_emptyFamily, reindex_combine, hmap, suspGrid_reindex]
    have hS : (R.squareValue f x).family.intervals.reindex (fun i ↦ (u.2.unop i).toOrderHom)
        (𝟙 L.unop) = (R.squareValue (f ≫ u) x).family.intervals := by
      rw [squareValue_comp]
      rfl
    have hC : (R.curveValue f x).family.intervals.reindex
        (fun i : Fin 1 ↦ (u.2.unop i.castSucc).toOrderHom) (𝟙 L.unop) =
          (R.curveValue (f ≫ u) x).family.intervals := by
      rw [curveValue_comp]
      rfl
    rw [hS, hC]
    by_cases hu : IsTopFace (f ≫ u)
    · rw [R.rimValue_top hu, ← intervals_squareValue_top _ hu, combine_self]
      refine eq_emptyFamily rfl ?_
      rw [squareValue_comp]
      exact total_reindex_eq_empty (R.total_squareValue hf h x) _ _ _
    · exact R.rimValue_not_top hu x t

/-- The faces of the boundary of curves are natural in the parameters. -/
theorem boundaryValue_map (f : discIndex ⟶ d) {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    (x : S.obj L) :
    R.boundaryValue f (S.map θ x) =
      (R.boundaryValue f x).reindex some (fun _ ↦ OrderHom.id) θ.unop := by
  by_cases h : IsTopFace f
  · rw [R.boundaryValue_top h, R.boundaryValue_top h]
    exact R.curveValue_map f θ x
  · rw [R.boundaryValue_not_top h, R.boundaryValue_not_top h, reindex_emptyFamily,
      curveValue_map]
    rfl

/-- The faces of the rim are natural in the parameters. -/
theorem rimValue_map (f : discIndex ⟶ d) {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    (x : S.obj L) (t : (Δ[1] : SSet.{0}).obj L) :
    R.rimValue f (S.map θ x) ((Δ[1] : SSet.{0}).map θ t) =
      (R.rimValue f x t).reindex some (fun _ ↦ OrderHom.id) θ.unop := by
  by_cases h : IsTopFace f
  · rw [R.rimValue_top h, R.rimValue_top h]
    exact R.squareValue_map f θ x
  · rw [R.rimValue_not_top h, R.rimValue_not_top h, reindex_emptyFamily, reindex_combine,
      suspGrid_reindex, edgeParam_map, squareValue_map, curveValue_map]
    rfl

/-- **The boundaries of squares of coloured curves.** -/
def boundaryCurves (d : Index 2) :
    (part (boundary 1 unitIndex)).toDiagram.obj d ⊗ S ⟶ (colouredFields Directions).obj d where
  app L := ↾fun z ↦ R.boundaryValue z.1.1 z.2
  naturality L L' θ := by
    ext z
    exact R.boundaryValue_map z.1.1 θ z.2

/-- The boundaries are natural in the index. -/
theorem boundaryCurves_natural (d d' : Index 2) (u : d ⟶ d') :
    (part (boundary 1 unitIndex)).toDiagram.map u ▷ S ≫ R.boundaryCurves d' =
      R.boundaryCurves d ≫ (colouredFields Directions).map u := by
  ext L z
  exact (R.boundaryValue_comp z.1.2 u z.2).trans (fieldBord_map_apply (forgetLast.map u) _).symm

/-- **The homotopy of boundaries of squares to products of curves.** -/
def rim (d : Index 2) : (part (boundary 1 unitIndex)).toDiagram.obj d ⊗ (S ⊗ Δ[1]) ⟶
    (fieldBord (frameType 2 2)).obj d where
  app L := ↾fun z ↦ R.rimValue z.1.1 z.2.1 z.2.2
  naturality L L' θ := by
    ext z
    exact R.rimValue_map z.1.1 θ z.2.1 z.2.2

/-- The rim is natural in the index. -/
theorem rim_natural (d d' : Index 2) (u : d ⟶ d') :
    (part (boundary 1 unitIndex)).toDiagram.map u ▷ (S ⊗ Δ[1]) ≫ R.rim d' =
      R.rim d ≫ (fieldBord (frameType 2 2)).map u := by
  ext L z
  exact (R.rimValue_comp z.1.2 u z.2.1 z.2.2).trans (fieldBord_map_apply u _).symm

/-- The rim starts at the boundaries of the squares. -/
theorem ι₀_rim (d : Index 2) :
    (part (boundary 1 unitIndex)).toDiagram.obj d ◁ SSet.ι₀ ≫ R.rim d =
      (part (boundary 1 unitIndex)).ι.app d ▷ S ≫
        (CobordismLow.Local.cellMap R.square).app d := by
  ext L z
  change R.rimValue z.1.1 z.2 ((SSet.ι₀ (X := S)).app L z.2).2 = R.squareValue z.1.1 z.2
  by_cases h : IsTopFace z.1.1
  · exact R.rimValue_top h z.2 _
  · rw [R.rimValue_not_top h, combine_of_zero _ _ (edgeParam_ι₀ z.2)]
    exact (eq_emptyFamily rfl (R.total_squareValue z.1.2 h z.2)).symm

/-- The rim ends at the products of the boundaries of curves. -/
theorem ι₁_rim (d : Index 2) :
    (part (boundary 1 unitIndex)).toDiagram.obj d ◁ SSet.ι₁ ≫ R.rim d =
      R.boundaryCurves d ≫ fieldProduct.app d := by
  ext L z
  change R.rimValue z.1.1 z.2 ((SSet.ι₁ (X := S)).app L z.2).2 =
    (fieldProduct.app d).app L (R.boundaryValue z.1.1 z.2)
  by_cases h : IsTopFace z.1.1
  · rw [R.boundaryValue_top h]
    exact if_pos h
  · rw [R.rimValue_not_top h, R.boundaryValue_not_top h, combine_of_one _ _ (edgeParam_ι₁ z.2)]
    refine (eq_emptyFamily (σ := ((fieldProduct.app d).app L
      (emptyFamily (colouredFrameType Directions) (R.curveValue z.1.1 z.2).family.intervals) :
        StructuredFamily (fieldStructure (frameType 2 2)) (Bridge.toCanonGamma.obj d.1).card
          (fun i ↦ (d.2.unop i).len) L.unop)) rfl
      (Set.eq_empty_of_forall_notMem fun p hp ↦ ?_)).symm
    have hp' : p ∈ (suspBordism (k := fun i ↦ (d.2.unop i).len)
        (emptyFamily (colouredFrameType Directions) (m := (Bridge.toCanonGamma.obj d.1).card)
          (a := L.unop) (R.curveValue z.1.1 z.2).family.intervals).family).total := hp
    rw [total_suspBordism] at hp'
    exact (total_emptyFamily _ ▸ hp'.2 :
      CobordismLow.Slices.dropPoint p ∈ (∅ : Set (Point 1 L.unop.len)))

attribute [local instance] colouredFieldsModObj colouredFieldsIsModHom

/-- **Rotations move the boundaries as they move the curves.** -/
theorem boundaryCurves_translate {L : SimplexCategoryᵒᵖ} (g : TwoDim.planeRotations.obj L)
    (x y : S.obj L)
    (h : smulApp TwoDim.planeRotations ((colouredFields Directions).obj discIndex) g
      (R.curve.app L x) = R.curve.app L y)
    (d : Index 2) (f : ((part (boundary 1 unitIndex)).toDiagram.obj d).obj L) :
    smulApp TwoDim.planeRotations ((colouredFields Directions).obj d) g
        ((R.boundaryCurves d).app L (f, x)) = (R.boundaryCurves d).app L (f, y) := by
  have hmap : smulApp TwoDim.planeRotations ((colouredFields Directions).obj d) g
      (R.curveValue f.1 x) = R.curveValue f.1 y :=
    ((isModHom_iff_smulApp _ _ _ _).1 (colouredFieldsIsModHom discIndex d f.1) L g _).symm.trans
      (congrArg (((colouredFields Directions).map f.1).app L) h)
  change smulApp TwoDim.planeRotations ((colouredFields Directions).obj d) g
      (R.boundaryValue f.1 x) = R.boundaryValue f.1 y
  by_cases hf : IsTopFace f.1
  · rw [R.boundaryValue_top hf, R.boundaryValue_top hf]
    exact hmap
  · rw [R.boundaryValue_not_top hf, R.boundaryValue_not_top hf]
    refine eq_emptyFamily ?_ (total_emptyFamily (D := colouredFrameType Directions) _)
    have hI := congrArg (fun σ : StructuredFamily (fieldStructure (colouredFrameType Directions))
      (Bridge.toCanonGamma.obj d.1).card (fun i : Fin 1 ↦ (d.2.unop i.castSucc).len) L.unop ↦
        σ.family.intervals) hmap
    exact hI

attribute [local instance] TwoDim.planeFramesModObj TwoDim.planeFramesIsModHom

/-- **Rotations move the rim as they move the squares and the curves.** -/
theorem rim_translate {L : SimplexCategoryᵒᵖ} (g : TwoDim.planeRotations.obj L) (x y : S.obj L)
    (hs : smulApp TwoDim.planeRotations ((fieldBord (frameType 2 2)).obj discIndex) g
      (R.square.app L x) = R.square.app L y)
    (hc : smulApp TwoDim.planeRotations ((colouredFields Directions).obj discIndex) g
      (R.curve.app L x) = R.curve.app L y)
    (d : Index 2) (f : ((part (boundary 1 unitIndex)).toDiagram.obj d).obj L)
    (t : (Δ[1] : SSet.{0}).obj L) :
    smulApp TwoDim.planeRotations ((fieldBord (frameType 2 2)).obj d) g
        ((R.rim d).app L (f, (x, t))) = (R.rim d).app L (f, (y, t)) := by
  have hS : smulApp TwoDim.planeRotations ((fieldBord (frameType 2 2)).obj d) g
      (R.squareValue f.1 x) = R.squareValue f.1 y :=
    ((isModHom_iff_smulApp _ _ _ _).1 (TwoDim.planeFramesIsModHom discIndex d f.1) L g _).symm.trans
      (congrArg (((fieldBord (frameType 2 2)).map f.1).app L) hs)
  have hC : smulApp TwoDim.planeRotations ((colouredFields Directions).obj d) g
      (R.curveValue f.1 x) = R.curveValue f.1 y :=
    ((isModHom_iff_smulApp _ _ _ _).1 (colouredFieldsIsModHom discIndex d f.1) L g _).symm.trans
      (congrArg (((colouredFields Directions).map f.1).app L) hc)
  change smulApp TwoDim.planeRotations ((fieldBord (frameType 2 2)).obj d) g
      (R.rimValue f.1 x t) = R.rimValue f.1 y t
  by_cases hf : IsTopFace f.1
  · rw [R.rimValue_top hf, R.rimValue_top hf]
    exact hS
  · rw [R.rimValue_not_top hf, R.rimValue_not_top hf]
    refine eq_emptyFamily ?_ (total_emptyFamily (D := frameType 2 2) _)
    have hI := congrArg₂
      (fun (σ : StructuredFamily (fieldStructure (frameType 2 2))
          (Bridge.toCanonGamma.obj d.1).card (fun i ↦ (d.2.unop i).len) L.unop)
        (τ : StructuredFamily (fieldStructure (colouredFrameType Directions))
          (Bridge.toCanonGamma.obj d.1).card (fun i : Fin 1 ↦ (d.2.unop i.castSucc).len) L.unop) ↦
        σ.family.intervals.combine (suspGrid τ.family.intervals) (edgeParam t)) hS hC
    exact hI

end RimData

end FusionFieldTheory.RotationSphere
