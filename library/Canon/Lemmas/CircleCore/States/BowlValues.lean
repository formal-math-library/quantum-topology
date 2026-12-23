/-
The values of a bowl under a field theory.
-/
import Canon.Lemmas.CircleCore.Geometry.Bowl.Parts
import Canon.Lemmas.CircleCore.Insertion.Bowl
import Canon.Lemmas.CircleCore.States.PlanarFaces

/-!
# The values of a bowl

A field theory sends a bowl that takes up a disc, and all its parts, to cells.

## Main definitions

* `AdditionalLemmas.CircleCore.Bowl.cells`: the values of the bowl and its parts.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set

noncomputable section

namespace AdditionalLemmas.CircleCore.Bowl

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}

theorem abs_along_le {q : ℝ × ℝ} (hq : q.2 ∈ Ioo (lines 1).1 (lines 2).2) : |along q| ≤ 4 := by
  have h₁ : 125 / 256 < q.2 := hq.1
  have h₂ : q.2 < 131 / 256 := hq.2
  rw [along]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The first two lines lie before the surface in the pit and the other ones after it. -/
def innerSides : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk (pick ![0, 0, 1, 1])

/-- The surface in the pit, with all lines. -/
theorem arePlanar_pit : ArePlanar (grid.select .id (pick ![2, 3])) ![cap] :=
  (arePlanar_bowl.isPlanar 1).arePlanar

theorem mem_of_cap_lt {q : ℝ × ℝ} (h : cap q < -189 + 1) : along q ∈ Ioo (-2) 2 :=
  (mem_of_discHeight_le (by rw [cap] at h; linarith)).2

theorem liesBetween_pit : LiesBetween arePlanar_pit.cell fun _ => innerSides := by
  refine arePlanar_pit.liesBetween fun β q hq => ?_
  obtain rfl := Fin.fin_one_eq_zero β
  obtain ⟨h₁, h₂⟩ := mem_of_cap_lt hq.2.2
  rw [along] at h₁ h₂
  refine ⟨⟨by linarith, by linarith⟩, fun j => ?_⟩
  fin_cases j
  · exact ⟨fun _ => show 1 / 4 < q.2 by linarith, fun e => absurd e (by decide)⟩
  · exact ⟨fun _ => show 126 / 256 < q.2 by linarith, fun e => absurd e (by decide)⟩
  · exact ⟨fun e => absurd e (by decide), fun _ => show q.2 < 130 / 256 by linarith⟩
  · exact ⟨fun e => absurd e (by decide), fun _ => show q.2 < 3 / 4 by linarith⟩

/-- The field theory does not see the lines beside the surface in the pit. -/
theorem bowl_disc {M : ℕ} (hf : IsConstantOnClusters f M) (hM : 1 ≤ M) :
    (cellValue f arePlanar_bowl.cell).face (gridFace 1 ![0, 1] ![0, 1, 2, 3] ![0, 1]) =
      (cellValue f arePlanar_pieces.cell).face (gridFace 1 ![0, 0, 1] ![0, 0, 1, 1] ![0, 1]) := by
  let α : ⦋3⦌ ⟶ ⦋3⦌ := SimplexCategory.Hom.mk (pick ![1, 1, 2, 2])
  have h : (cellValue f arePlanar_pit.cell).face (gridFace 1 ![1] ![0, 1, 2, 3] ![0, 1]) =
      (cellValue f arePlanar_pit.cell).face (gridFace 1 ![1] ![1, 1, 2, 2] ![0, 1]) :=
    (face_cellValue_column _ (𝟙 _)).trans ((liesBetween_pit.cellValue_eq hf hM (by
      ext i : 3
      fin_cases i <;> rfl)).trans (face_cellValue_column _ α).symm)
  refine (arePlanar_bowl.face_eq_face arePlanar_pit grid.select_eq_select
    fun j q t _ => ?_).symm.trans (h.trans (arePlanar_pieces.face_eq_face _ grid.select_eq_select
      fun j q t _ => ?_)) <;>
  · fin_cases j
    simp [Fin.exists_fin_succ]

theorem le_cap (q : ℝ × ℝ) : -191 ≤ cap q := by
  rw [cap]
  linarith [le_discHeight q]

/-- The outer lines do not meet surfaces near the middle. -/
theorem notMem_of_abs_along_lt {q : ℝ × ℝ} (h : |along q| < 64) (j : Fin 2) :
    q.2 ∉ Ioo (lines (![0, 3] j)).1 (lines (![0, 3] j)).2 :=
  fun hq => (le_abs_along (Ioo_subset_Icc_self hq)).not_gt h

theorem abs_along_lt_birth {i : Fin 2} {q : ℝ × ℝ} (h : ![bowl, cap] i q < -189 + 1) :
    |along q| < 64 := by
  fin_cases i
  · exact (abs_le_of_bowl_le (h.le.trans (by norm_num))).2.trans_lt (by norm_num)
  · exact (abs_lt.2 (mem_of_cap_lt h)).trans (by norm_num)

theorem abs_along_lt_deep {i : Fin 2} {q : ℝ × ℝ} (h : ![bowl, deepCap] i q < -189 + 1) :
    |along q| < 64 := by
  fin_cases i
  · exact abs_along_lt_birth (i := 0) h
  · exact (abs_lt_of_deepCap_lt h).2

section Unit

variable (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))

include h₀

/-- If the bowl is first, the surface beside it begins at the next level. -/
theorem birth_disc {M : ℕ} (hf : IsConstantOnClusters f M) (hM : 1 ≤ M) : AgreeOff (0, 0, 1)
    ((cellValue f arePlanar_birth.cell).face (gridFace 1 ![0, 1] ![0, 1] ![0, 1, 2]))
      ((cellValue f arePlanar_pieces.cell).face (gridFace 1 ![0, 0, 1] ![0, 1] ![0, 0, 1])) := by
  refine AgreeOff.of_column exists_of_not_crosses_last (grids_zero_ext h₀ _ _) (fun i => ?_) ?_ ?_
  · refine (arePlanar_birth.face_face_eq_unitObj h₀ fun j hj q hq => ?_).trans
      (arePlanar_pieces.face_face_eq_unitObj h₀ fun j hj q hq => ?_).symm
    · exact notMem_of_abs_along_lt (abs_along_lt_birth hq.2.2) (![0, 1] i) hq.1
    · fin_cases j
      · exact absurd rfl hj
      · exact absurd rfl hj
      · exact (abs_along_mem_Icc (j := ![0, 1] i) (Ioo_subset_Icc_self hq.1)).1.not_gt
          (abs_lt.2 (mem_of_cap_lt hq.2.2))
  · refine (arePlanar_birth.face_face_eq_unitObj h₀ fun j hj q hq => ?_).trans
      (arePlanar_pieces.face_face_eq_unitObj h₀ fun j hj q hq => ?_).symm
    · fin_cases j
      · exact absurd rfl hj
      · exact (le_cap q).not_gt ((show cap q < -192 + 1 from hq.2.2).trans_eq (by norm_num))
    · fin_cases j
      · exact absurd rfl hj
      · exact absurd rfl hj
      · exact (le_cap q).not_gt ((show cap q < -192 + 1 from hq.2.2).trans_eq (by norm_num))
  · refine (Cell.face_face _ _ _).trans (Eq.trans ?_ (Cell.face_face _ _ _).symm)
    have h : (cellValue f arePlanar_birth.cell).face (gridFace 2 ![1, 2] ![0, 1] ![1, 2]) =
      (cellValue f arePlanar_bowl.cell).face (gridFace 2 ![1, 2] ![0, 3] ![0, 1]) :=
        arePlanar_birth.face_congr _ grid.select_eq_select
    exact (Cell.face_congr h (gridFace 1 ![0, 1] ![0, 1] ![1])
      (s' := gridFace 1 ![0, 1] ![0, 3] ![1])).trans
        (Cell.face_congr (bowl_disc hf hM) (gridFace 1 ![1] ![0, 3] ![1]))

/-- The order in which the bowl and the surface beside it begin only matters between them. -/
theorem deep_birth : AgreeOff (1, 0, 0)
    ((cellValue f arePlanar_deep.cell).face (gridFace 2 ![1, 2] ![0, 1] ![0, 2]))
      ((cellValue f arePlanar_birth.cell).face (gridFace 2 ![1, 2] ![0, 1] ![0, 2])) := by
  refine AgreeOff.of_column exists_of_not_crosses_zero (Cell.face_face_congr
    (u := gridFace 1 ![1, 0] ![0, 1] ![0, 2]) (u' := gridFace 1 ![1, 0] ![0, 1] ![0, 2]) ?_ (𝟙 _))
      (fun i => ?_) ?_ (Cell.face_face_congr (u := gridFace 2 ![1, 2] ![0, 1] ![2])
        (u' := gridFace 2 ![1, 2] ![0, 1] ![2]) ?_ (𝟙 _))
  · refine (arePlanar_deep.face_eq_face isPlanar_bowl_outer.arePlanar (γ' := ![1]) (α' := ![0, 1])
      (β' := ![0, 3]) (hα' := by decide) (hβ' := by decide) grid.select_eq_select
        fun j q t _ => ?_).symm.trans (arePlanar_birth.face_eq_face _ grid.select_eq_select
          fun j q t _ => ?_) <;>
    · fin_cases j
      simp [Fin.exists_fin_succ]
  · refine (arePlanar_deep.face_face_eq_unitObj h₀ fun j hj q hq => ?_).trans
      (arePlanar_birth.face_face_eq_unitObj h₀ fun j hj q hq => ?_).symm
    · exact notMem_of_abs_along_lt (abs_along_lt_deep hq.2.2) (![0, 1] i) hq.1
    · exact notMem_of_abs_along_lt (abs_along_lt_birth hq.2.2) (![0, 1] i) hq.1
  · refine (arePlanar_deep.face_face_eq_unitObj h₀ fun j hj q hq => ?_).trans
      (arePlanar_birth.face_face_eq_unitObj h₀ fun j hj q hq => ?_).symm
    · refine (show (-208 : ℝ) + 1 ≤ _ from ?_).not_gt hq.2.2
      fin_cases j
      · exact (by norm_num : (-208 : ℝ) + 1 ≤ -204).trans (le_bowl q)
      · exact (by norm_num : (-208 : ℝ) + 1 ≤ -413 / 2).trans (le_deepCap q)
    · refine (show (-208 : ℝ) + 1 ≤ _ from ?_).not_gt hq.2.2
      fin_cases j
      · exact (by norm_num : (-208 : ℝ) + 1 ≤ -204).trans (le_bowl q)
      · exact (by norm_num : (-208 : ℝ) + 1 ≤ -191).trans (le_cap q)
  · refine arePlanar_birth.face_eq_face arePlanar_deep grid.select_eq_select fun j q t hq => ?_
    have h := deepCap_eq_iff (q := q) (show -189 < t from hq.2.1).le
    fin_cases j <;> simp [Fin.exists_fin_succ, h]

/-- The same holds for the whole bowl. -/
theorem top_outer : AgreeOff (0, 0, 0)
    ((cellValue f isPlanar_top.arePlanar.cell).face (gridFace 1 ![1] ![0, 1] ![0, 2, 3]))
      ((cellValue f isPlanar_whole_outer.arePlanar.cell).face
        (gridFace 1 ![1] ![0, 1] ![0, 2, 3])) := by
  refine AgreeOff.of_column exists_of_not_crosses_zero (grids_zero_ext h₀ _ _) (fun i => ?_) ?_
    (Cell.face_face_congr (u := gridFace 1 ![1] ![0, 1] ![2, 3])
      (u' := gridFace 1 ![1] ![0, 1] ![2, 3]) ?_ (𝟙 _))
  · refine (isPlanar_top.arePlanar.face_face_eq_unitObj h₀ fun j hj q hq => ?_).trans
      (isPlanar_whole_outer.arePlanar.face_face_eq_unitObj h₀ fun j hj q hq => ?_).symm
    · obtain rfl := Fin.fin_one_eq_zero j
      refine notMem_of_abs_along_lt (abs_lt_of_top_lt ?_).2 (![0, 1] i) hq.1
      exact (show top q < -172 + 1 from hq.2.2).trans (by norm_num)
    · obtain rfl := Fin.fin_one_eq_zero j
      have h := abs_le_of_whole_le ((show whole q < -172 + 1 from hq.2.2).le.trans (by norm_num))
      exact notMem_of_abs_along_lt (h.2.trans_lt (by norm_num)) (![0, 1] i) hq.1
  · refine (isPlanar_top.arePlanar.face_face_eq_unitObj h₀ fun j hj q hq => ?_).trans
      (isPlanar_whole_outer.arePlanar.face_face_eq_unitObj h₀ fun j hj q hq => ?_).symm
    · obtain rfl := Fin.fin_one_eq_zero j
      exact (lt_top q).not_gt ((show top q < -208 + 1 from hq.2.2).trans_eq (by norm_num))
    · obtain rfl := Fin.fin_one_eq_zero j
      exact (le_whole q).not_gt ((show whole q < -208 + 1 from hq.2.2).trans (by norm_num))
  · refine isPlanar_whole_outer.arePlanar.face_eq_face _ grid.select_eq_select fun j q t hq => ?_
    have h := top_eq_whole_iff (q := q) (t := t) ⟨(show -189 < t from hq.2.1).le,
      (show t < -172 + 1 from hq.2.2).le.trans (by norm_num)⟩
    fin_cases j
    simp [h]

end Unit

/-- **The values of the bowl and its parts** under a field theory that does not see lines beside
clusters. -/
def cells (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) {M : ℕ}
    (hf : IsConstantOnClusters f M) (hM : 1 ≤ M) : BowlCells R where
  pieces := cellValue f arePlanar_pieces.cell
  sides := cellValue f arePlanar_sides.cell
  bowl := cellValue f arePlanar_bowl.cell
  whole := cellValue f isPlanar_whole.arePlanar.cell
  outer := cellValue f isPlanar_whole_outer.arePlanar.cell
  birth := cellValue f arePlanar_birth.cell
  deep := cellValue f arePlanar_deep.cell
  top := cellValue f isPlanar_top.arePlanar.cell
  sides_eq := arePlanar_pieces.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h : side q = t ↔ fall q = t ∨ cap q = t :=
      isBase_fall.add_pit_eq_iff ((show t < -189 + 1 from hq.2.2).le.trans (by norm_num))
    fin_cases j <;> simp [Fin.exists_fin_succ, h]
  bowl_eq := arePlanar_pieces.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h := bowl_eq_iff (abs_along_le hq.1) (show -192 < t from hq.2.1).le
    fin_cases j <;> simp [Fin.exists_fin_succ, h]
  bowl_disc := bowl_disc hf hM
  whole_sides := arePlanar_sides.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h := whole_eq_iff (abs_along_le hq.1) (show -192 < t from hq.2.1).le
    fin_cases j
    simp [Fin.exists_fin_succ, h]
  whole_bowl := arePlanar_bowl.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h : whole q = t ↔ bowl q = t ∨ cap q = t :=
      isBase_bowl.add_pit_eq_iff ((show t < -189 + 1 from hq.2.2).le.trans (by norm_num))
    fin_cases j
    simp [Fin.exists_fin_succ, h]
  outer_whole := isPlanar_whole_outer.arePlanar.face_congr _ grid.select_eq_select
  outer_birth := arePlanar_birth.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h : whole q = t ↔ bowl q = t ∨ cap q = t :=
      isBase_bowl.add_pit_eq_iff ((show t < -189 + 1 from hq.2.2).le.trans (by norm_num))
    fin_cases j
    simp [Fin.exists_fin_succ, h]
  birth_bowl := arePlanar_birth.face_congr _ grid.select_eq_select
  birth_disc := birth_disc h₀ hf hM
  deep_birth := deep_birth h₀
  deep_core := arePlanar_deep.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h : bowl q ≠ t := ((show t < -206 + 1 from hq.2.2).trans_le
      ((by norm_num : (-206 : ℝ) + 1 ≤ -204).trans (le_bowl q))).ne'
    fin_cases j <;> simp [Fin.exists_fin_succ, h]
  top_deep := arePlanar_deep.face_eq_face _ grid.select_eq_select fun j q t hq => by
    have h := top_eq_iff_or (q := q) ((show t < -189 + 1 from hq.2.2).le.trans (by norm_num))
    fin_cases j
    simp [Fin.exists_fin_succ, h]
  top_outer := top_outer h₀

end AdditionalLemmas.CircleCore.Bowl

end
