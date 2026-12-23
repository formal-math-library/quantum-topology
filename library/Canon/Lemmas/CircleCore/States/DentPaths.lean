/-
Transparent parts of a sheet with a dent.
-/
import Canon.Lemmas.CircleCore.States.BowlSurfaces
import Canon.Lemmas.CircleCore.States.DentValues
import Canon.Lemmas.CircleCore.States.PlanarPaths
import Canon.Lemmas.CircleCore.States.TransparentCells

/-!
# Transparent parts of a sheet with a dent

The cuts of the falling side of a dent can be moved together, and above the dent the sheet can be
flattened. So the values of these parts are transparent: what is put in there can be seen from
outside.

## Main results

* `AdditionalLemmas.CircleCore.Dent.isTransparent_fall`
* `AdditionalLemmas.CircleCore.Dent.isTransparent_dent`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  (hR : IsStrictTarget R) {a b : ℕ}

namespace Dent

/-! ### The falling side -/

section Fall

variable {α α' : Fin (a + 1) →o Fin 4} {β β' : Fin (b + 1) →o Fin 4}

theorem line_mem (h : 1 ≤ α 0 ∧ α (Fin.last a) ≤ 2) (j) :
    (grid.select α β).line j ∈ Ici (134 / 256 : ℝ) ×ˢ Iic (149 / 256 : ℝ) :=
  ⟨(grid.mono (h.1.trans (α.monotone (Fin.zero_le j)))).1,
    (grid.mono ((α.monotone (Fin.le_last j)).trans h.2)).2⟩

theorem level_mem (h : 1 ≤ β 0) (j) : (grid.select α β).level j ∈ Icc (0 : ℝ) 342 :=
  ⟨grid.mono_level (h.trans (β.monotone (Fin.zero_le j))), grid.mono_level (Fin.le_last (β j))⟩

/-- The cuts of the falling side can be moved. -/
theorem exists_edge_fall (h : 1 ≤ α 0 ∧ α (Fin.last a) ≤ 2 ∧ 1 ≤ β 0)
    (h' : 1 ≤ α' 0 ∧ α' (Fin.last a) ≤ 2 ∧ 1 ≤ β' 0)
    (H : IsPlanar (grid.select α β) (part 1 dent))
    (H' : IsPlanar (grid.select α' β') (part 1 dent)) :
    Nonempty (SSet.Edge (cellValue f H.arePlanar.cell) (cellValue f H'.arePlanar.cell)) := by
  refine exists_edge_of_isPlanar (B := 1) (fun G g hl hv hg => ?_) H H'
  obtain rfl : g = part 1 dent := by rwa [segment_same] at hg
  have hl (j) := ((convex_Ici _).prod (convex_Iic _)).segment_subset (line_mem ⟨h.1, h.2.1⟩ j)
    (line_mem ⟨h'.1, h'.2.1⟩ j) (hl j)
  have hv (j) := (convex_Icc _ _).segment_subset (level_mem h.2.2 j) (level_mem h'.2.2 j) (hv j)
  have hG : IsMiddle G := ⟨(hv 0).1, fun {q} hq => by
    have h₁ : 134 / 256 < q.2 := (hl 0).1.trans_lt hq.1
    have h₂ : q.2 < 149 / 256 := hq.2.trans_le (hl (Fin.last a)).2
    rw [Bowl.along]
    exact abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨hG.isPlanar_fall (hv _).2, fun q hq => abs_fst_le_of_dent ?_⟩
  rw [(hG.of_mem_box hasSides_dent abs_one hq).2]
  exact ⟨by linarith [(hv 0).1, hq.2.1], by linarith [(hv (Fin.last b)).2, hq.2.2]⟩

include hR in
/-- **The falling side is transparent.** -/
theorem isTransparent_fall (h : 1 ≤ α 0 ∧ α (Fin.last a) ≤ 2 ∧ 1 ≤ β 0)
    (H : IsPlanar (grid.select α β) (part 1 dent)) (π : Fin 1 × Fin a × Fin b) :
    IsTransparent π (cellValue f H.arePlanar.cell) := by
  have H' {a b : ℕ} : IsPlanar (grid.select (OrderHom.const (Fin (a + 1)) 2)
      (OrderHom.const (Fin (b + 1)) 1)) (part 1 dent) :=
    (isMiddle_select _ _ (by simp)).isPlanar_fall (grid.mono_level (Fin.le_last 1))
  obtain ⟨γ⟩ := exists_edge_fall (f := f) h (by simp) H H'
  have e := (H' (a := 0) (b := 0)).arePlanar.face_eq_of_select (f := f) H'.arePlanar
    (gridFace 1 ![1] (fun _ : Fin (a + 1) => 0) (fun _ : Fin (b + 1) => 0) monotone_const
      monotone_const) rfl (SegalGamma.hom_ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  exact isTransparent_of_point hR (e ▸ γ) π

end Fall

/-! ### The sheet with the dent -/

section Mix

variable {g : ℝ × ℝ → ℝ} (hg : g ∈ segment ℝ dent plain) {q : ℝ × ℝ}

include hg

/-- Surfaces between the sheet with the dent and the plain sheet differ from it in the dent. -/
theorem eq_plain_of_mem (h : 19 / 16 ≤ circleHeight q) :
    g q = plain q ∧ fderiv ℝ g q = fderiv ℝ plain q := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hg
  have h₁ : fderiv ℝ dent q = fderiv ℝ plain q := by
    rw [(hasFDerivAt_dent q).fderiv, slope_of_ge h, weight_of_ge h, zero_smul, zero_add, one_smul]
  have h₂ := ((contDiff_dent.differentiable (by simp) q).hasFDerivAt.const_smul s).add
    ((contDiff_plain.differentiable (by simp) q).hasFDerivAt.const_smul t)
  refine ⟨?_, h₂.fderiv.trans ?_⟩
  · change s * dent q + t * plain q = plain q
    rw [dent_of_ge h, ← add_mul, hst, one_mul]
  · rw [h₁, ← add_smul, hst, one_smul]

/-- In the dent they are high above the lowest and below the highest level. -/
theorem mem_of_mem (h : circleHeight q ≤ 19 / 16) : g q ∈ Icc (-1) 340 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hg
  have h₁ := plain_mem h
  have h₂ := dent_mem h
  have h₃ : -1 ≤ circleHeight q := by
    rw [Bowl.circleHeight_eq]
    nlinarith [sq_nonneg (Bowl.across q), sq_nonneg (Bowl.along q)]
  refine (convex_Icc (-1 : ℝ) 340).segment_subset ⟨h₃.trans h₂.1, h₂.2.trans h₁.2.le⟩
    ⟨by linarith [h₁.1], h₁.2.le⟩ ⟨s, t, hs, ht, hst, rfl⟩

end Mix

variable {α : Fin (a + 1) →o Fin 4} {β β' : Fin (b + 1) →o Fin 4}

/-- Lines outside the dent, and lines in the middle at high levels. -/
def IsHigh (α : Fin (a + 1) →o Fin 4) (β : Fin (b + 1) →o Fin 4) : Prop :=
  (∀ j, α j = 0 ∨ α j = 3 ∨ (α j = 1 ∧ 2 ≤ β 0)) ∧ ∀ j, β j ≠ 1

/-- The levels above the dent. -/
def raise (β : Fin (b + 1) →o Fin 4) : Fin (b + 1) →o Fin 4 where
  toFun j := if β j = 0 then 0 else 3
  monotone' i j h := by
    have h₁ := β.monotone h
    dsimp only
    split_ifs with h₂ h₃ h₃
    exacts [le_rfl, Fin.zero_le _, (h₂ (Fin.le_zero_iff.1 (h₁.trans_eq h₃))).elim, le_rfl]

/-- The levels can be moved above the dent. -/
theorem exists_edge_raise (h : IsHigh α β) (H : IsPlanar (grid.select α β) dent)
    (H' : IsPlanar (grid.select α (raise β)) dent) :
    Nonempty (SSet.Edge (cellValue f H.arePlanar.cell) (cellValue f H'.arePlanar.cell)) := by
  refine exists_edge_of_isPlanar (B := 1) (fun G g hl hv hg => ?_) H H'
  obtain rfl : g = dent := by rwa [segment_same] at hg
  have hl (j) : G.line j = lines (α j) := by simpa using hl j
  have hv (j) : if β j = 0 then G.level j = -3 else G.level j ∈ Icc 16 342 := by
    have h₁ : G.level j ∈ segment ℝ (levels (β j)) (levels (if β j = 0 then 0 else 3)) := hv j
    split_ifs at h₁ ⊢ with h₂
    · rwa [h₂, segment_same] at h₁
    · have h₃ : 2 ≤ β j := by have := h.2 j; omega
      exact (convex_Icc _ _).segment_subset
        ⟨grid.mono_level h₃, grid.mono_level (Fin.le_last (β j))⟩
        ⟨grid.mono_level (by decide), le_rfl⟩ h₁
  have hv' (j) : -3 ≤ G.level j ∧ G.level j ≤ 342 := by
    have h₁ := hv j
    split_ifs at h₁
    · norm_num [h₁]
    · exact ⟨h₁.1.trans' (by norm_num), h₁.2⟩
  refine ⟨isPlanar_dent (hv' 0).1 (hv' _).2 (fun j q hq => ?_) fun j => ?_, fun q hq =>
    abs_fst_le_of_dent ⟨(hv' 0).1.trans hq.2.1.le, hq.2.2.le.trans (by
      linarith [(hv' (Fin.last b)).2])⟩⟩
  · rw [hl] at hq
    have hq {i} (e : α j = i) := abs_along_mem (j := i) (e ▸ hq)
    rcases h.1 j with h₁ | h₁ | h₁
    · exact .inl (hq h₁)
    · exact .inl (hq h₁)
    · have h₂ := hv 0
      rw [if_neg (by omega)] at h₂
      exact .inr (.inr ⟨(hq h₁.1).2.trans (by norm_num), h₂.1⟩)
  · have h₁ := hv j
    split_ifs at h₁
    · exact .inl (by norm_num [h₁])
    · exact .inr (.inr h₁.1)

theorem level_raise (j) :
    (grid.select α (raise β)).level j = if β j = 0 then -3 else 342 :=
  apply_ite levels _ _ _

/-- Above the dent the sheet can be flattened. -/
theorem exists_edge_plain (h : IsHigh α β) (H : IsPlanar (grid.select α (raise β)) dent)
    (H' : IsPlanar (grid.select α (raise β)) plain) :
    Nonempty (SSet.Edge (cellValue f H.arePlanar.cell) (cellValue f H'.arePlanar.cell)) := by
  refine exists_edge_of_isPlanar (B := 1) (fun G g hl hv hg => ?_) H H'
  obtain rfl : G = grid.select α (raise β) := CutGrid.ext (funext fun j => by simpa using hl j)
    (funext fun j => by simpa using hv j)
  have hb {q : ℝ × ℝ} (hq : (q, g q) ∈ (grid.select α (raise β)).box) : g q ∈ Icc (-3) 343 :=
    ⟨(grid.mono_level (Fin.zero_le _)).trans hq.2.1.le, hq.2.2.le.trans (by
      rw [level_raise]
      split_ifs <;> norm_num)⟩
  have hx {q : ℝ × ℝ} (hq : (q, g q) ∈ (grid.select α (raise β)).box) : |q.1| ≤ 1 := by
    rcases le_total (circleHeight q) (19 / 16) with h₁ | h₁
    · exact abs_fst_le (.inl h₁)
    · exact abs_fst_le (.inr ((eq_plain_of_mem hg h₁).1 ▸ hb hq))
  have hd {q : ℝ × ℝ} (h₁ : ¬ circleHeight q ≤ 19 / 16) : fderiv ℝ g q (1, 0) ≠ 0 := by
    rw [(eq_plain_of_mem hg (not_le.1 h₁).le).2, fderiv_plain]
    norm_num
  refine ⟨⟨?_, ⟨1, fun q => hx⟩, fun j q hq hj => hd fun h₁ => ?_,
    fun j q hq hj => ⟨(1, 0), hd fun h₁ => ?_⟩⟩, fun q => hx⟩
  · obtain ⟨s, t, -, -, -, rfl⟩ := hg
    exact (contDiff_dent.const_smul s).add (contDiff_plain.const_smul t)
  · have hj : q.2 ∈ Icc (lines (α j)).1 (lines (α j)).2 := hj
    have hj {i} (e : α j = i) := abs_along_mem (j := i) (e ▸ hj)
    have h₂ := (abs_lt h₁).2
    rcases h.1 j with h₃ | h₃ | h₃
    · exact h₂.not_ge ((hj h₃).trans' (by norm_num))
    · exact h₂.not_ge ((hj h₃).trans' (by norm_num))
    · have h₄ := hq.2.1
      rw [level_raise, if_neg (by omega)] at h₄
      linarith [(mem_of_mem hg h₁).2]
  · rw [level_raise] at hj
    have h₂ := mem_of_mem hg h₁
    split_ifs at hj
    · linarith [hj.2, h₂.1]
    · linarith [hj.1, h₂.2]

variable {x : (R.obj (1 : ℕ)).Obj}

include hR in
/-- **The sheet with the dent is transparent** above the dent. -/
theorem isTransparent_dent (hf : IsConstantOnSheets f x) (h : IsHigh α β)
    (H : IsPlanar (grid.select α β) dent) (π : Fin 1 × Fin a × Fin b) :
    IsTransparent π (cellValue f H.arePlanar.cell) := by
  have H₁ : IsPlanar (grid.select α (raise β)) dent := isPlanar_select _ _ fun j =>
    (h.1 j).imp_right fun h₁ => h₁.imp_right fun h₁ => .inr ⟨h₁.1, by
      change 2 ≤ if β 0 = 0 then (0 : Fin 4) else 3
      rw [if_neg (by omega)]
      decide⟩
  have H₂ : IsPlanar (grid.select α (raise β)) plain :=
    isPlanar_plain (grid.mono_level (Fin.zero_le _)) (grid.mono_level (Fin.le_last (raise β _)))
  obtain ⟨γ₁⟩ := exists_edge_raise (f := f) h H H₁
  obtain ⟨γ₂⟩ := exists_edge_plain (f := f) h H₁ H₂
  have e := (H₂.isPlain 172 (r := 1024) (by norm_num) fun q t _ => Eq.congr_left (by
    rw [plain, Bowl.across]
    ring)).cellValue_eq hf
  rw [e] at γ₂
  refine (isTransparent_iff_of_edge hR γ₁).2 (isTransparent_of_point hR
    (z := lineObj x (𝟙 _) (op ⦋0⦌) (op ⦋0⦌)) ?_ π)
  have e' := map_lineObj x (r := 𝟙 _) (r' := 𝟙 _) (gridFace (a := 0) (b := 0) 1 ![1]
    (fun _ : Fin (a + 1) => 0) (fun _ : Fin (b + 1) => 0) monotone_const monotone_const)
    (SegalGamma.hom_ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rwa [← e'] at γ₂

/-! ### The parts -/

variable {a' b' : ℕ}

include hR in
/-- Parts of the falling side. -/
theorem isTransparent_face_fall {α : Fin (a + 1) →o Fin 4} {β : Fin (b + 1) →o Fin 4}
    (H : ArePlanar (grid.select α β) ![part 1 dent, part (-1) dent])
    (h : 1 ≤ α 0 ∧ α (Fin.last a) ≤ 2 ∧ 1 ≤ β 0) {α' : Fin (a' + 1) → Fin (a + 1)}
    {β' : Fin (b' + 1) → Fin (b + 1)} (hα : Monotone α') (hβ : Monotone β')
    (π : Fin 1 × Fin a' × Fin b') :
    IsTransparent π ((cellValue f H.cell).face (gridFace 1 ![1, 0] α' β' hα hβ)) := by
  let α₁ := α.comp ⟨α', hα⟩
  let β₁ := β.comp ⟨β', hβ⟩
  have H' : IsPlanar (grid.select α₁ β₁) (part 1 dent) := (H.isPlanar 0).select ⟨α', hα⟩ ⟨β', hβ⟩
  have h' : 1 ≤ α₁ 0 ∧ α₁ (Fin.last a') ≤ 2 ∧ 1 ≤ β₁ 0 :=
    ⟨h.1.trans (α.monotone (Fin.zero_le _)), (α.monotone (Fin.le_last _)).trans h.2.1,
      h.2.2.trans (β.monotone (Fin.zero_le _))⟩
  rw [H.face_eq H'.arePlanar rfl fun j q t _ => by
    fin_cases j
    simp [Fin.exists_fin_succ]]
  exact isTransparent_fall hR h' H' π

include hR in
/-- Parts of the sheet with the dent. -/
theorem isTransparent_face_dent (hf : IsConstantOnSheets f x) {α : Fin (a + 1) →o Fin 4}
    {β : Fin (b + 1) →o Fin 4} (H : ArePlanar (grid.select α β) ![dent])
    {α' : Fin (a' + 1) → Fin (a + 1)} {β' : Fin (b' + 1) → Fin (b + 1)} (hα : Monotone α')
    (hβ : Monotone β') (h : IsHigh (α.comp ⟨α', hα⟩) (β.comp ⟨β', hβ⟩))
    (π : Fin 1 × Fin a' × Fin b') :
    IsTransparent π ((cellValue f H.cell).face (gridFace 1 ![1] α' β' hα hβ)) := by
  rw [H.face_eq_of_select ((H.isPlanar 0).select ⟨α', hα⟩ ⟨β', hβ⟩).arePlanar _ rfl
    (SegalGamma.hom_ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))]
  exact isTransparent_dent hR hf h ((H.isPlanar 0).select ⟨α', hα⟩ ⟨β', hβ⟩) π

section Cells

include hR

theorem isTransparent_edge_zero : IsTransparent (0, 0, 0)
    ((cells f).edge.face (gridFace 1 ![1, 0] ![0, 0] ![0, 0, 1])) :=
  isTransparent_face_fall hR arePlanar_edge (by decide) _ _ _

theorem isTransparent_edge_one : IsTransparent (0, 0, 1)
    ((cells f).edge.face (gridFace 1 ![1, 0] ![0, 0] ![0, 1, 1])) :=
  isTransparent_face_fall hR arePlanar_edge (by decide) _ _ _

theorem isTransparent_arc_one : IsTransparent (0, 1, 0)
    ((cells f).arc.face (gridFace 1 ![1, 0] ![0, 1, 1] ![0, 0])) :=
  isTransparent_face_fall hR arePlanar_arc (by decide) _ _ _

theorem isTransparent_arc_zero : IsTransparent (0, 0, 0)
    ((cells f).arc.face (gridFace 1 ![1, 0] ![0, 0, 1] ![0, 0])) :=
  isTransparent_face_fall hR arePlanar_arc (by decide) _ _ _

variable (hf : IsConstantOnSheets f x)

include hf

theorem isTransparent_upper : IsTransparent (0, 1, 0)
    ((cells f).upper.face (gridFace 1 ![1] ![0, 1, 1, 3] ![0, 0])) :=
  isTransparent_face_dent hR hf arePlanar_upper _ _ ⟨by decide, by decide⟩ _

theorem isTransparent_total : IsTransparent (0, 0, 1)
    ((cells f).total.face (gridFace 1 ![1] ![0, 1] ![0, 2, 2, 3])) :=
  isTransparent_face_dent hR hf arePlanar_total _ _ ⟨by decide, by decide⟩ _

end Cells

end Dent

end AdditionalLemmas.CircleCore

end
