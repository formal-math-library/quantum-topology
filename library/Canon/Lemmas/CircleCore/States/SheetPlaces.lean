/-
Sheets over a surface with a place in their wells.
-/
import Canon.Lemmas.CircleCore.Labels.CutSheets
import Canon.Lemmas.CircleCore.States.PlanarFaces
import Canon.Lemmas.CircleCore.States.StateValues
import Canon.Lemmas.CircleCore.States.SurfaceValues

/-!
# Places in the wells of sheets

A sheet over a surface has a value, which is a sheet with this surface in its well. If the sheet and
the surface can be cut at a lower level, where they are apart, then there is a place for states in
the well.

## Main definitions

* `AdditionalLemmas.CircleCore.SheetOver.wellSheet`: the value of a sheet over a surface.

## Main results

* `AdditionalLemmas.CircleCore.SheetOver.value_eq`: the values of states in it.
* `AdditionalLemmas.CircleCore.SheetOver.hasPlace`: the place for the states.
-/

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion Set
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section

variable {W Y Z : NUpleSimplicialSpace.{0} 1} {C : Type*}

/-- The map of a point, followed by a map. -/
theorem SimplexFamily.obj_comp (F : SimplexFamily C W Y) (c : C) {p : Y ⟶ Z} {q : W ⟶ Z}
    (h : (F.map fun _ : Fin 1 => c) ≫ p = cylinderPoint W 0 ≫ q) : F.obj c ≫ p = q := by
  ext K : 2
  refine (Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t.app K) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.app K) ?_).trans (Category.id_comp _))
  exact lift_snd _ _

/-- The same for a part that does not depend on the argument. -/
theorem SimplexFamily.obj_comp_eq_constHom (F : SimplexFamily C W Y) (c : C) {p : Y ⟶ Z}
    {t : (Functor.const _).obj (Δ[0] : SSet.{0}) ⟶ Z}
    (h : (F.map fun _ : Fin 1 => c) ≫ p = cylinderParameter W 0 ≫ t) :
    F.obj c ≫ p = constHom (objMap t (SSet.stdSimplex.objEquiv.symm (𝟙 _))) _ := by
  have e : F.obj c ≫ p = AdditionalLemmas.toPoint W ≫ t := by
    ext K : 2
    refine (Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t.app K) h).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t.app K) ?_)
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  exact e.trans ((congrArg (AdditionalLemmas.toPoint W ≫ ·) (eq_constHom_of_point t)).trans
    (comp_constHom _ _))

end

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {b : ℕ}

/-- The value of a sheet with wells. -/
def WellCell.value (hf : IsConstantOnSheets f x) (w : WellCell 1 b 0) {s : Cell R 1 1 b}
    (hs : cellValue f w.base = s) : WellSheet x s where
  floor := cellValue f w.floor
  sheet := cellValue f w.sheet
  part := (face_cellValue_label w.floor _ rfl).trans hs
  fold := (face_cellValue_label w.floor _ rfl).trans
    ((congrArg (cellValue f) w.fold).trans (face_cellValue_level w.sheet _ rfl).symm)
  line := (face_cellValue_label w.floor _ rfl).trans (w.line.cellValue_eq hf)
  top := (face_cellValue_level w.sheet _ rfl).trans (w.top.cellValue_eq hf)
  floorWall v := (face_cellValue_column w.floor v rfl).trans ((w.floor_wall v).cellValue_eq hf)
  sheetWall v := (face_cellValue_column w.sheet v rfl).trans ((w.sheet_wall v).cellValue_eq hf)

namespace SheetOver

variable {s : (Discs.Bord 1 b).Obj} (e : SheetOver s) (h : IsAdapted f x)

/-- The pits of the sheet. -/
abbrev pits : Pits (steps 1 (b + 1)) :=
  e.1.stack.over (e.1.colouring.site (fun _ => 𝟙 ⦋1⦌) e.1.ground)

/-- The sheet as a cell of the framed bordisms. -/
def cell : WellCell 1 b 0 := Stack.cell e.1.colouring.isInside_iUnion fun _ => e.2

/-- **The value of a sheet over a surface.** -/
def wellSheet : WellSheet x (objMap ((gridsHom f).app _) s) :=
  e.cell.value h.sheets (by
    rw [← objMap_cellMap]
    refine (congrArg (objMap · _) (e.1.colouring.cellMap_base h.clusters (by norm_num) _)).trans ?_
    rw [e.1.bordism_eq]
    exact objMap_constHom _ _)

variable (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))

theorem label_wellSheet : (e.wellSheet h).label h₀ = e.label h :=
  labelledWells.hom_ext (SimplexFamily.obj_comp _ _ rfl).symm
    ((congrArg (constHom · _) (objMap_cellMap _).symm).trans
      (SimplexFamily.obj_comp_eq_constHom _ _ (t := cellMap f e.cell.floor) rfl).symm)
    ((congrArg (constHom · _) (objMap_cellMap _).symm).trans
      (SimplexFamily.obj_comp_eq_constHom _ _ (t := cellMap f e.cell.sheet) rfl).symm)

include h₀ in
theorem value_eq : e.value h (𝟭 _) = (e.wellSheet h).value h.target h₀ := by
  rw [value, ← e.label_wellSheet h h₀]
  rfl

end SheetOver

/-- **The place for the states in the well of a sheet.** The sheet and the surface can be cut at a
lower level, where they are apart. -/
theorem SheetOver.hasPlace {s : (Discs.Bord 1 0).Obj} (e : SheetOver s) (h : IsAdapted f x)
    {G : CutGrid 1 2} {G₀ : CutGrid 1 1} {p : ℝ × ℝ → ℝ} {m r : ℝ}
    (hG : e.2.1.1 = cuts G.line (G.select .id (SimplexCategory.δ (0 : Fin 3)).toOrderHom).level)
    (hc : e.1.stack.c 0 = G.level 1) (hG₀ : G.select .id (pick ![0, 1]) = G₀)
    (H : ArePlanar G₀ ![p, e.1.stack.M]) (H' : IsPlanar G e.2.1.2) (hp : ∀ q, m - r * q.1 = p q)
    (h₁ : ∀ q ∉ e.pits.pit, e.2.1.2 q = p q) (h₂ : ∀ q ∈ e.pits.pit, G.level 0 + 1 ≤ e.2.1.2 q)
    (h₃ : ∀ q, G.level 0 + 1 ≤ e.1.stack.M q) :
    (e.wellSheet h).HasPlace (cellValue f H.cell) (cellValue f H'.arePlanar.cell) := by
  subst hG₀
  obtain ⟨hr, -, -, hs, hj⟩ := e.2.2.sheet_eq
  replace hp (q : ℝ × ℝ) : p q = e.pits.position e.2.1.2 - e.pits.slope e.2.1.2 * q.1 := by
    have h (y : ℝ) (hy : e.pits.R < y) :
        m - r * y = e.pits.position e.2.1.2 - e.pits.slope e.2.1.2 * y := by
      have h' : (y, (0 : ℝ)) ∉ e.pits.pit := fun h' =>
        ((le_abs_self y).trans (e.pits.bounded _ h')).not_gt hy
      exact (hp _).trans ((h₁ _ h').symm.trans (hs _ h'))
    have h₁ := h (e.pits.R + 1) (by linarith)
    have h₂ := h (e.pits.R + 2) (by linarith)
    obtain rfl : r = e.pits.slope e.2.1.2 := by linarith
    rw [← hp]
    linarith
  have hl (i : Fin 2) {q : ℝ × ℝ} (hq : q.2 ∈ Ioo (G.line i).1 (G.line i).2) : q ∉ e.pits.pit :=
    e.2.2.notMem (j := i) (by
      rw [hG]
      exact Ioo_subset_Icc_self hq)
  have hk {q : ℝ × ℝ} {t : ℝ} (hq : q ∉ e.pits.pit ∨ t < G.level 0 + 1) :
      e.pits.position e.2.1.2 - e.pits.slope e.2.1.2 * q.1 = t ↔ e.2.1.2 q = t := by
    by_cases h' : q ∈ e.pits.pit
    · have ht := hq.resolve_left (not_not_intro h')
      refine iff_of_false (ht.trans (LE.le.trans_lt ?_ ((hj 0).2 q ?_))).ne'
        (ht.trans_le (h₂ q h')).ne'
      · rw [hG]
        exact add_le_add_left (G.mono_level (Fin.zero_le 1)) 1
      · exact (Stack.over_high_castSucc _ _ 0).symm ▸ (e.1.colouring.site _ e.1.ground).subset h'
    · rw [hs q h']
  constructor
  · exact (face_cellValue_label _ (SegalGamma.segalMorphism 2 0)).trans
      ((congrArg (cellValue f) (H.gamma_segalMorphism 0)).trans (((H.isPlanar 0).isPlain _ hr
        fun q _ _ => Eq.congr_left (hp q).symm).cellValue_eq h.sheets))
  · intro i
    refine (H.face_select _ rfl).trans ((ArePlanar.isPlain_insertion _ _ hr
      (fun q _ _ => Eq.congr_left (hp q).symm) fun q t hq e' => ?_).cellValue_eq h.sheets)
    refine hl i hq.1 (interior_subset (e.1.colouring.isInside_iUnion q ?_))
    exact e'.trans_le (hq.2.2.le.trans_eq (congrArg (· + 1) hc.symm))
  · refine (H.face_select _ rfl).trans ((ArePlanar.isPlain_insertion _ _ hr
      (fun q _ _ => Eq.congr_left (hp q).symm) fun q t hq e' => ?_).cellValue_eq h.sheets)
    exact (h₃ q).not_gt (e'.trans_lt hq.2.2)
  · have hd : (G.select .id (pick ![0, 1])).select .id (SimplexCategory.δ (0 : Fin 2)).toOrderHom =
        (G.select .id (SimplexCategory.δ (0 : Fin 3)).toOrderHom).select .id
          (SimplexCategory.δ (Fin.last 1)).toOrderHom := CutGrid.select_eq_select G
    have H₁ := H.select .id (SimplexCategory.δ (0 : Fin 2)).toOrderHom
    have h₂ := Stack.floor_cell_eq e.1.colouring.isInside_iUnion hG hp (hd ▸ H₁)
    exact (H.face_select _ rfl).trans
      (congrArg (cellValue f) (H₁.eq_of_iff _ rfl h₂ hd fun _ _ _ _ => Iff.rfl))
  · refine fun i => (H'.arePlanar.face_select _ rfl).trans (((H'.select _ _).isPlain
      (e.pits.position e.2.1.2) hr fun q t hq => ?_).cellValue_eq h.sheets)
    exact hk (.inl (hl i hq.1))
  · refine (H'.arePlanar.face_select _ rfl).trans (((H'.select _ _).isPlain
      (e.pits.position e.2.1.2) hr fun q t hq => ?_).cellValue_eq h.sheets)
    exact hk (.inr hq.2.2)
  · exact (H'.arePlanar.face_select _ rfl).trans (congrArg (cellValue f)
      (Stack.sheet_cell_eq e.1.colouring.isInside_iUnion hG (H'.select _ _)).symm)

end AdditionalLemmas.CircleCore

end
