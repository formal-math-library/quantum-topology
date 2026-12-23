import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ThinRow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldInert

/-!
# The row of a pasting

Let `φ` cross two steps in a direction `d` and at most one in the other, and let a lower set of
vertices contain, at the start of the other direction, the vertices up to the first step and, at
its end, those up to the start. Then the folded grids over the thin objects of the bar index are
rows: the cells before the one crossing the first step are inner, the cells up to the second step
are on the fold, the others are left out. So the diagram factors through marked chains.

## Main definitions and results

* `Canon.FlaggedChain.axisGrid d`: the folded grid of a marked chain along the axis `d`.
* `Canon.FoldGrid.barCylinder_comp_ofLower`
-/

open CategoryTheory Opposite Simplicial

namespace Canon

namespace FoldGrid

variable {k : MultiSimplex 2} {U : LowerSet (∀ i, Fin ((k i).len + 1))}

/-- Maps of folded grids are the same if they send cells with the same coordinates to the
same coordinates. -/
theorem hom_heq {X Y X' Y' : FoldGrid} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : ∀ q q', q.1 = q'.1 → (f.toFun q).map Subtype.val = (g.toFun q').map Subtype.val) :
    f ≍ g := by
  subst hX hY
  exact heq_of_eq (Hom.ext (funext fun q ↦ Option.map_injective Subtype.val_injective (h q q rfl)))

/-- Along an active map every cell goes to the cell covering it in both directions. -/
theorem exists_lowerMap_of_isActive {a b : (Over k)ᵒᵖ} (f : a ⟶ b)
    (hf : MultiSimplex.IsActive f.unop.left) (q : (lowerGrid U a.unop).Cell) :
    ∃ t, lowerMap U f q = some t ∧
      ∀ i, SegalGamma.Covers (f.unop.left i) (finPiFinEquiv.symm (cellEdge t) i)
        (finPiFinEquiv.symm (cellEdge q) i) := by
  let β := finPiFinEquiv.symm (cellEdge q)
  have hc : ∀ i, ∃ j, SegalGamma.Covers (f.unop.left i) j (β i) := fun i ↦
    ⟨_, SplitRow.cover_spec (g := (f.unop.left i).toOrderHom) (hf i).2 (hf i).1 (β i).isLt⟩
  have h : ((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map f)).toFun (cellEdge q) =
      some (finPiFinEquiv fun i ↦ (hc i).choose) :=
    (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2 fun i ↦ by
      show SegalGamma.Covers (f.unop.left i)
        (finPiFinEquiv.symm (finPiFinEquiv fun i ↦ (hc i).choose) i) (β i)
      rw [Equiv.symm_apply_apply]
      exact (hc i).choose_spec
  have hmem := low_mem_of_map_eq f h (low_cellEdge_mem q)
  refine ⟨edgeCell _ hmem, Option.map_injective (cellEdge_injective _) ?_, fun i ↦ ?_⟩
  · rw [map_lowerMap, h, Option.map_some, cellEdge_edgeCell]
  · rw [cellEdge_edgeCell, Equiv.symm_apply_apply]
    exact (hc i).choose_spec

end FoldGrid

namespace FlaggedChain

/-- The point at a place on an axis of the quadrant. -/
def axisPoint (d : Fin 2) (i : ℕ) : ℕ × ℕ := if d = 0 then (i, 0) else (0, i)

theorem axisPoint_add (d : Fin 2) (i : ℕ) : (axisPoint d i).1 + (axisPoint d i).2 = i := by
  unfold axisPoint
  split_ifs <;> simp

theorem axisPoint_injective (d : Fin 2) : Function.Injective (axisPoint d) := fun i j h ↦ by
  rw [← axisPoint_add d i, h, axisPoint_add]

theorem axisPoint_le {d : Fin 2} {i j : ℕ} : axisPoint d i ≤ axisPoint d j ↔ i ≤ j := by
  unfold axisPoint
  split_ifs <;> simp [Prod.le_def]

/-- A marked chain as a row of cells along an axis: inner before the marked cell, on the fold from
it on. -/
def axisObj (d : Fin 2) (e : FlaggedChain) : FoldGrid where
  cells := (Finset.range e.len).image (axisPoint d)
  inner := (Finset.range e.flag).image (axisPoint d)
  inner_subset := Finset.image_subset_image fun i hi ↦
    Finset.mem_range.2 ((Finset.mem_range.1 hi).trans e.flag.isLt)
  inner_mono _ hq _ hq' hle := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq'
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2
      (lt_of_le_of_lt (axisPoint_le.1 hle) (Finset.mem_range.1 hj)), rfl⟩
  not_lt_lt _ hq _ hq' _ _ := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq'
    unfold axisPoint
    split_ifs <;> simp

/-- The place of a cell of a row. -/
def axisPlace {d : Fin 2} {e : FlaggedChain} (q : (axisObj d e).Cell) : Fin e.len :=
  ⟨q.1.1 + q.1.2, by
    obtain ⟨i, hi, h⟩ := Finset.mem_image.1 q.2
    rw [← h, axisPoint_add]
    exact Finset.mem_range.1 hi⟩

theorem axisPoint_axisPlace {d : Fin 2} {e : FlaggedChain} (q : (axisObj d e).Cell) :
    axisPoint d (axisPlace q) = q.1 := by
  obtain ⟨i, -, h⟩ := Finset.mem_image.1 q.2
  show axisPoint d (q.1.1 + q.1.2) = q.1
  rw [← h, axisPoint_add]

/-- The cell at a place of a row. -/
def axisCell (d : Fin 2) {e : FlaggedChain} (i : Fin e.len) : (axisObj d e).Cell :=
  ⟨axisPoint d i, Finset.mem_image.2 ⟨i, Finset.mem_range.2 i.isLt, rfl⟩⟩

theorem axisPlace_axisCell (d : Fin 2) {e : FlaggedChain} (i : Fin e.len) :
    axisPlace (axisCell d i) = i :=
  Fin.ext (axisPoint_add d i)

/-- Marked chains as rows of cells along an axis. -/
def axisGrid (d : Fin 2) : FlaggedChain ⥤ FoldGrid where
  obj := axisObj d
  map f :=
    { toFun := fun q ↦ some (axisCell d (f.toOrderHom (axisPlace q)))
      mono_fst := fun q q' t t' h h' hle ↦ by
        obtain rfl := Option.some.inj h
        obtain rfl := Option.some.inj h'
        rw [← axisPoint_axisPlace q, ← axisPoint_axisPlace q'] at hle
        by_cases hd : d = 0
        · subst hd
          exact Fin.le_def.1 (f.toOrderHom.monotone (Fin.le_def.2 hle))
        · simp [axisCell, axisPoint, hd]
      mono_snd := fun q q' t t' h h' hle ↦ by
        obtain rfl := Option.some.inj h
        obtain rfl := Option.some.inj h'
        rw [← axisPoint_axisPlace q, ← axisPoint_axisPlace q'] at hle
        by_cases hd : d = 0
        · simp [axisCell, axisPoint, hd]
        · simp only [axisPoint, hd, if_false] at hle
          simp only [axisCell, axisPoint, hd, if_false]
          exact Fin.le_def.1 (f.toOrderHom.monotone (Fin.le_def.2 hle))
      fold := fun q t h ht ↦ by
        obtain rfl := Option.some.inj h
        obtain ⟨j, hj, e⟩ := Finset.mem_image.1 ht
        rw [← axisPoint_axisPlace q]
        refine Finset.mem_image_of_mem _ (Finset.mem_range.2 (not_le.1 fun hle ↦ ?_))
        have hj' := (axisPoint_injective d e).symm.trans_lt (Finset.mem_range.1 hj)
        rw [← congrArg Fin.val f.map_flag] at hj'
        exact absurd (Fin.le_def.1 (f.toOrderHom.monotone (Fin.le_def.2 hle))) (not_le.2 hj') }
  map_id e := FoldGrid.Hom.ext (funext fun q ↦ congrArg some
    (Subtype.ext (axisPoint_axisPlace q)))
  map_comp f g := FoldGrid.Hom.ext (funext fun q ↦ congrArg (fun i ↦ some (axisCell d
    (g.toOrderHom i))) (axisPlace_axisCell d (f.toOrderHom (axisPlace q))).symm)

end FlaggedChain

namespace FoldGrid

open MultiSimplex SplitRow FlaggedChain

variable {k : MultiSimplex 2} {U : LowerSet (∀ i, Fin ((k i).len + 1))} {φ : one 2 ⟶ k}
  {d d' : Fin 2} (hne : d' ≠ d)

include hne in
theorem eq_or_eq (i : Fin 2) : i = d ∨ i = d' := by omega

include hne in
/-- The coordinates of a cell with one step in the other direction. -/
theorem edgeCoord_eq_axisPoint (v : MultiSimplex 2) (β : Fin (∏ i, (v i).len))
    (h : (v d').len = 1) : edgeCoord v β = axisPoint d (finPiFinEquiv.symm β d).val := by
  have h0 : (finPiFinEquiv.symm β d').val = 0 := by
    have := (finPiFinEquiv.symm β d').isLt
    omega
  fin_cases d <;> fin_cases d' <;> simp_all [edgeCoord, axisPoint] <;>
    exact Prod.ext (by first | rfl | exact h0) (by first | rfl | exact h0)

variable (hd : ((φ d).toOrderHom 1 : ℕ) = ((φ d).toOrderHom 0 : ℕ) + 2)
  (hlow : ∀ v : ∀ i, Fin ((k i).len + 1), v d' = (φ d').toOrderHom 0 →
    start φ d ≤ (v d : ℕ) → (v d : ℕ) ≤ start φ d + 2 → (v ∈ U ↔ (v d : ℕ) ≤ start φ d + 1))
  (hhigh : ∀ v : ∀ i, Fin ((k i).len + 1), v d' = (φ d').toOrderHom 1 →
    start φ d ≤ (v d : ℕ) → (v d : ℕ) ≤ start φ d + 2 → (v ∈ U ↔ (v d : ℕ) ≤ start φ d))

include hd in
theorem rowMap_bounds (X : BarIndex φ) (z : Fin ((X.obj.obj.left d).len + 1)) :
    start φ d ≤ (rowMap (d := d) X z : ℕ) ∧ (rowMap (d := d) X z : ℕ) ≤ start φ d + 2 := by
  refine ⟨?_, ?_⟩
  · rw [← rowMap_zero (d := d) X]
    exact Fin.le_def.1 ((rowMap (d := d) X).monotone (Fin.zero_le z))
  · exact (Fin.le_def.1 ((rowMap (d := d) X).monotone (Fin.le_last z))).trans
      ((rowMap_last X).trans hd).le

include hne hd hlow in
theorem low_mem_iff (X : (IsThin φ d).FullSubcategory)
    (β : Fin (∏ i, (X.obj.unop.obj.obj.left i).len)) :
    low X.obj.unop.obj.obj β ∈ U ↔
      (finPiFinEquiv.symm β d : ℕ) < rowLen (start φ d) (rowMap (d := d) X.obj.unop) := by
  rw [lt_rowLen_iff]
  refine hlow _ (Fin.ext ?_) (rowMap_bounds hd _ _).1 (rowMap_bounds hd _ _).2
  have := (finPiFinEquiv.symm β d').isLt
  have h1 : (X.obj.unop.obj.obj.left d').len = 1 := X.property d' hne
  show ((X.obj.unop.obj.obj.hom d').toOrderHom _ : ℕ) = _
  rw [show (finPiFinEquiv.symm β d').castSucc = 0 from Fin.ext (by simp; omega), value_zero]

include hne hd hhigh in
theorem high_mem_iff (X : (IsThin φ d).FullSubcategory)
    (β : Fin (∏ i, (X.obj.unop.obj.obj.left i).len)) :
    high X.obj.unop.obj.obj β ∈ U ↔
      (finPiFinEquiv.symm β d : ℕ) < rowFlag (start φ d) (rowMap (d := d) X.obj.unop) := by
  rw [lt_rowFlag_iff]
  refine hhigh _ (Fin.ext ?_) (rowMap_bounds hd _ _).1 (rowMap_bounds hd _ _).2
  have := (finPiFinEquiv.symm β d').isLt
  have h1 : (X.obj.unop.obj.obj.left d').len = 1 := X.property d' hne
  show ((X.obj.unop.obj.obj.hom d').toOrderHom _ : ℕ) = _
  rw [show (finPiFinEquiv.symm β d').succ = Fin.last _ from Fin.ext (by simp; omega), value_last]

include hne hd hlow hhigh in
/-- The folded grid of a thin object is its row. -/
theorem lowerGrid_eq_axisObj (X : (IsThin φ d).FullSubcategory) :
    lowerGrid U X.obj.unop.obj.obj = axisObj d (rowOf hd X.obj) := by
  classical
  have h1 : (X.obj.unop.obj.obj.left d').len = 1 := X.property d' hne
  have key : ∀ (P : Fin (∏ i, (X.obj.unop.obj.obj.left i).len) → Prop) (N : ℕ),
      N ≤ (X.obj.unop.obj.obj.left d).len →
      (∀ β, P β ↔ (finPiFinEquiv.symm β d : ℕ) < N) →
      (Finset.univ.filter P).map (edgeCoord _) = (Finset.range N).image (axisPoint d) :=
    fun P N hN hP ↦ by
    ext q
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨_, (hP β).1 hβ, (edgeCoord_eq_axisPoint hne _ β h1).symm⟩
    · rintro ⟨i, hi, rfl⟩
      let w : ∀ j, Fin (X.obj.unop.obj.obj.left j).len := fun j ↦
        if h : j = d then ⟨i, by rw [h]; exact hi.trans_le hN⟩ else
          ⟨0, (eq_or_eq hne j).elim (fun e ↦ absurd e h) fun e ↦ e ▸ h1 ▸ Nat.one_pos⟩
      have hw : (finPiFinEquiv.symm (finPiFinEquiv w) d : ℕ) = i := by
        rw [Equiv.symm_apply_apply]
        simp [w]
      exact ⟨finPiFinEquiv w, (hP _).2 (hw.trans_lt hi),
        (edgeCoord_eq_axisPoint hne _ _ h1).trans (congrArg _ hw)⟩
  exact FoldGrid.ext
    (key _ _ rowLen_le fun β ↦ low_mem_iff hne hd hlow X β)
    (key _ _ ((Finset.card_filter_le _ _).trans (Finset.card_fin _).le) fun β ↦
      high_mem_iff hne hd hhigh X β)

variable (hφ : ((φ d').toOrderHom 1 : ℕ) ≤ ((φ d').toOrderHom 0 : ℕ) + 1)

include hne hd hlow hhigh in
/-- The folded grid of the map itself is one cell on the fold. -/
theorem lowerGrid_eq_point : lowerGrid U (Over.mk φ) = axisObj d FlaggedChain.point := by
  classical
  have : Subsingleton (Fin (∏ i, ((one 2) i).len)) :=
    Fin.subsingleton_iff_le_one.2 (by simp)
  let β₀ : Fin (∏ i, ((Over.mk φ).left i).len) :=
    finPiFinEquiv fun _ ↦ (⟨0, Nat.one_pos⟩ : Fin 1)
  have hβ : ∀ β, β = β₀ := fun β ↦ Subsingleton.elim (α := Fin (∏ i, ((one 2) i).len)) β β₀
  have hl : low (Over.mk φ) β₀ = fun i ↦ (φ i).toOrderHom 0 := funext fun i ↦
    congrArg (φ i).toOrderHom (Fin.ext (by simp [β₀]))
  have hh : high (Over.mk φ) β₀ = fun i ↦ (φ i).toOrderHom 1 := funext fun i ↦
    congrArg (φ i).toOrderHom (Fin.ext (by simp [β₀]))
  have hc : edgeCoord (one 2) β₀ = axisPoint d 0 := by
    rw [edgeCoord_eq_axisPoint hne _ _ rfl]
    simp [β₀]
  refine FoldGrid.ext ?_ ?_
  · have hm : low (Over.mk φ) β₀ ∈ U := by
      rw [hl]
      exact (hlow _ rfl le_rfl (Nat.le_add_right _ _)).2 (Nat.le_add_right _ _)
    show (Finset.univ.filter _).map _ = (Finset.range 1).image _
    rw [Finset.filter_true_of_mem fun β _ ↦ hβ β ▸ hm,
      show (Finset.univ : Finset (Fin (∏ i, ((Over.mk φ).left i).len))) = {β₀} from
        Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun β _ ↦ hβ β⟩]
    simpa using hc
  · have hm : high (Over.mk φ) β₀ ∉ U := by
      rw [hh]
      intro h
      have := (hhigh _ rfl (by rw [hd]; exact Nat.le_add_right _ _) hd.le).1 h
      change ((φ d).toOrderHom 1 : ℕ) ≤ ((φ d).toOrderHom 0 : ℕ) at this
      omega
    show (Finset.univ.filter _).map _ = (Finset.range 0).image _
    rw [Finset.filter_false_of_mem fun β _ h ↦ hm (hβ β ▸ h)]
    simp

/-- The diagram of the bar construction on thin objects, with its cone point. -/
abbrev thinCylinder (φ : one 2 ⟶ k) (d : Fin 2) :
    Fin 2 × (IsThin φ d).FullSubcategory ⥤ (ActiveOver k)ᵒᵖ :=
  (𝟭 (Fin 2)).prod (thinInclusion φ d) ⋙ barCylinder φ

include hne hd hlow hhigh in
/-- **The folded grids of a pasting factor through marked chains.** -/
theorem barCylinder_comp_ofLower :
    thinCylinder φ d ⋙ (wideSubcategoryInclusion (activeOver k)).op ⋙ ofLower U =
      terminalCone (thinInclusion φ d ⋙ toFlagged hd) isTerminalPoint ⋙ axisGrid d := by
  have h0 := fun X ↦ lowerGrid_eq_axisObj hne hd hlow hhigh X
  have h1 := lowerGrid_eq_point hne hd hlow hhigh
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, X⟩ := x
    match i with
    | 0 => exact h0 X
    | 1 => exact h1
  rintro ⟨i, X⟩ ⟨j, Y⟩ f
  obtain ⟨h, g⟩ := f
  refine hom_heq ?_ ?_ _ _ fun q q' hqq ↦ ?_
  · match i with
    | 0 => exact h0 X
    | 1 => exact h1
  · match j with
    | 0 => exact h0 Y
    | 1 => exact h1
  obtain ⟨t, ht, hcov⟩ := exists_lowerMap_of_isActive (U := U)
    ((wideSubcategoryInclusion (activeOver k)).op.map ((thinCylinder φ d).map (h, g)))
    ((thinCylinder φ d).map (h, g)).unop.2 q
  refine (congrArg (Option.map Subtype.val) ht).trans (congrArg some ?_)
  show t.1 = axisPoint d _
  match i, j with
  | 0, 0 =>
    have hX : (X.obj.unop.obj.obj.left d').len = 1 := X.property d' hne
    have hY : (Y.obj.unop.obj.obj.left d').len = 1 := Y.property d' hne
    have hq := edgeCoord_eq_axisPoint hne _ (cellEdge q) hX
    have hi := axisPoint_injective d
      (((axisPoint_axisPlace q').trans hqq.symm).trans ((edgeCoord_cellEdge q).symm.trans hq))
    refine (edgeCoord_cellEdge t).symm.trans ((edgeCoord_eq_axisPoint hne _ _ hY).trans ?_)
    refine congrArg (axisPoint d) ?_
    refine Eq.trans (eq_cover (g := rowStep (d := d) (thinInclusion φ d |>.map g).unop)
      ((thinInclusion φ d |>.map g).unop.hom.2 d).2 ((thinInclusion φ d |>.map g).unop.hom.2 d).1
      (finPiFinEquiv.symm (cellEdge q) d).isLt _ (hcov d).1 (hcov d).2) ?_
    exact congrArg (cover _) hi.symm
  | 0, 1 =>
    refine (edgeCoord_cellEdge t).symm.trans ((edgeCoord_eq_axisPoint hne _ _ rfl).trans ?_)
    refine congrArg (axisPoint d) ?_
    refine (Nat.lt_one_iff.1 (finPiFinEquiv.symm (cellEdge t) d).isLt).trans ?_
    exact (congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ 0)).symm
  | 1, 1 =>
    refine (edgeCoord_cellEdge t).symm.trans ((edgeCoord_eq_axisPoint hne _ _ rfl).trans ?_)
    refine congrArg (axisPoint d) ?_
    refine (Nat.lt_one_iff.1 (finPiFinEquiv.symm (cellEdge t) d).isLt).trans ?_
    exact (congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ 0)).symm
  | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)

end FoldGrid

end Canon
