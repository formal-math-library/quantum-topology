import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellGlue
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellIndex

/-!
# Steps of the cells with two indices

A cell of the walking right module with at least one segment and one step is the same as its
steps, and every family of steps that fit together occurs.

## Main definitions

* `HigherFusion.gridOf w`: a cell at an index given by two numbers, as a grid of words.
* `HigherFusion.stepLen v r`: the length of a row of a step.

## Main results

* `HigherFusion.eq_of_stepAt_eq`
* `HigherFusion.exists_cell_of_steps`
-/

noncomputable section

open CategoryTheory Simplicial Opposite

namespace HigherFusion

/-- A cell at the index `(a, b)` as a grid of words. -/
abbrev gridOf {a b : ℕ} (w : rightModuleCells₂.obj (op (biIndex a b))) : MonadModulesCell a b :=
  w.1

/-- The length of a row of a step. -/
abbrev stepLen (v : MonadModulesCell 1 1) (r : Fin 2) : ℕ :=
  v.len r 0 1 (Fin.zero_le _)

/-- The map of a step on natural numbers, `0` outside the word. -/
def stepFun (v : MonadModulesCell 1 1) (x : ℕ) : ℕ :=
  if h : x < stepLen v 0 then v.map 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) ⟨x, h⟩ else 0

/-- The map of a step lands in its second word. -/
theorem stepFun_lt {v : MonadModulesCell 1 1} {x : ℕ} (hx : x < stepLen v 0) :
    stepFun v x < stepLen v 1 := by
  rw [stepFun, dif_pos hx]
  exact Fin.isLt _

/-- The map of a step is monotone. -/
theorem stepFun_mono {v : MonadModulesCell 1 1} {x y : ℕ} (hxy : x ≤ y) (hy : y < stepLen v 0) :
    stepFun v x ≤ stepFun v y := by
  rw [stepFun, stepFun, dif_pos hy, dif_pos (hxy.trans_lt hy)]
  exact Fin.le_def.1 ((v.map 0 1 _ 0 1 _).monotone (Fin.le_def.2 hxy))

/-- A step into the module object has a marked letter in both rows. -/
theorem stepLen_pos {v : MonadModulesCell 1 1} (h₀ : v.obj 0 = 1) (h₁ : v.obj 1 = 2) (r : Fin 2) :
    0 < stepLen v r :=
  v.last_pos r 0 1 _ (by rw [h₀]; decide) h₁

/-- The map of a step keeps the marked letter last. -/
theorem stepFun_last {v : MonadModulesCell 1 1} (h₀ : v.obj 0 = 1) (h₁ : v.obj 1 = 2) :
    stepFun v (stepLen v 0 - 1) + 1 = stepLen v 1 := by
  have h := stepLen_pos h₀ h₁ 0
  have h' : stepLen v 0 - 1 < stepLen v 0 := by omega
  rw [stepFun, dif_pos h']
  exact v.map_last 0 1 _ 0 1 _ _ (by rw [h₀]; decide) h₁
    (Nat.sub_add_cancel h)

/-- A step at the module object has empty words. -/
theorem stepLen_eq_zero {v : MonadModulesCell 1 1} (h₀ : v.obj 0 = 2)
    (r : Fin 2) : stepLen v r = 0 := by
  refine v.len_idle r 0 1 _ (by rw [h₀]; decide) (h₀.trans ?_)
  have h := v.obj_monotone (Fin.zero_le (1 : Fin 2))
  rw [h₀] at h
  revert h
  generalize v.obj 1 = o
  revert o
  decide

/-- The objects of a cell of the right module are `1` and `2`. -/
theorem gridOf_obj_ne_zero {a b : ℕ} (w : rightModuleCells₂.obj (op (biIndex a b)))
    (i : Fin (a + 1)) : (gridOf w).obj i ≠ 0 :=
  w.2 i

/-- The step of a grid at a segment and a row. -/
def stepOf {a b : ℕ} (w : MonadModulesCell a b) (i : Fin a) (r : Fin b) : MonadModulesCell 1 1 :=
  MonadModulesCell.restrict (a := ⦋a⦌) (b := ⦋b⦌) (a' := ⦋1⦌) (b' := ⦋1⦌)
    (SimplexCategory.mkOfSucc i)
    (SimplexCategory.mkOfSucc r) w

/-- The map of a cell over a segment between two rows is that of its step. -/
theorem map_eq_stepFun {a b : ℕ} (w : MonadModulesCell a b) (i : Fin a) (r : Fin b)
    (x : Fin (w.len r.castSucc i.castSucc i.succ (Fin.castSucc_le_succ i))) :
    (w.map r.castSucc r.succ (Fin.castSucc_le_succ r) i.castSucc i.succ (Fin.castSucc_le_succ i) x :
      ℕ) = stepFun (stepOf w i r) x := by
  rw [stepFun, dif_pos (show (x : ℕ) < stepLen (stepOf w i r) 0 from x.isLt)]
  rfl

/-- Two grids with the same objects, the same words and the same steps are equal. -/
theorem grid_eq_of_successive {a b : ℕ} {w w' : MonadModulesCell a b} (ho : w.obj = w'.obj)
    (hl : ∀ r (i : Fin a), w.len r i.castSucc i.succ (Fin.castSucc_le_succ i) =
      w'.len r i.castSucc i.succ (Fin.castSucc_le_succ i))
    (hs : ∀ i r, stepOf w i r = stepOf w' i r) : w = w' :=
  MonadModulesCell.ext_of_successive ho hl fun r i x y e => by
    rw [map_eq_stepFun, map_eq_stepFun, hs i r, e]

/-- A grid with a segment and a step is determined by its steps. -/
theorem grid_eq_of_stepOf_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {w w' : MonadModulesCell a b}
    (hs : ∀ i r, stepOf w i r = stepOf w' i r) : w = w' := by
  obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  refine grid_eq_of_successive (funext fun i => ?_) (fun r i => ?_) hs
  · induction i using Fin.lastCases with
    | last => exact congrArg (fun v : MonadModulesCell 1 1 => v.obj 1) (hs (Fin.last a) 0)
    | cast i => exact congrArg (fun v : MonadModulesCell 1 1 => v.obj 0) (hs i 0)
  · induction r using Fin.lastCases with
    | last => exact congrArg (fun v => stepLen v 1) (hs i (Fin.last b))
    | cast r => exact congrArg (fun v => stepLen v 0) (hs i r)

/-- **A cell with a segment and a step is determined by its steps.** -/
theorem eq_of_stepAt_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {w w' : rightModuleCells₂.obj (op (biIndex a b))}
    (hs : ∀ i r, rightModuleCells₂.map (stepAt (K := biIndex a b) i r).op w =
      rightModuleCells₂.map (stepAt (K := biIndex a b) i r).op w') : w = w' :=
  Subtype.ext (grid_eq_of_stepOf_eq ha hb fun i r => congrArg Subtype.val (hs i r))

/-- **Objects, words and steps that fit together form a grid.** -/
theorem exists_grid_of_data {a b : ℕ} (o : Fin (a + 1) → Fin 3) (ho : ∀ i, o i ≠ 0)
    (hmono : ∀ i : Fin a, o i.castSucc ≤ o i.succ) (L : Fin a → Fin (b + 1) → ℕ)
    (hpos : ∀ i r, o i.castSucc = 1 → o i.succ = 2 → 0 < L i r)
    (hidle : ∀ i r, o i.castSucc = 2 → L i r = 0)
    (st : Fin a → Fin b → MonadModulesCell 1 1) (h₀ : ∀ i r, (st i r).obj 0 = o i.castSucc)
    (h₁ : ∀ i r, (st i r).obj 1 = o i.succ)
    (hl₀ : ∀ i r, stepLen (st i r) 0 = L i r.castSucc)
    (hl₁ : ∀ i r, stepLen (st i r) 1 = L i r.succ) :
    ∃ w : MonadModulesCell a b, w.obj = o ∧
      (∀ r i, w.len r i.castSucc i.succ (Fin.castSucc_le_succ i) = L i r) ∧
      ∀ i r, stepOf w i r = st i r := by
  let O : ℕ → Fin 3 := fun i => if h : i < a + 1 then o ⟨i, h⟩ else 1
  have hO : ∀ i : Fin (a + 1), O i = o i := fun i => dif_pos i.isLt
  let l : ℕ → ℕ → ℕ := fun i r => if h : i < a ∧ r < b + 1 then L ⟨i, h.1⟩ ⟨r, h.2⟩ else 0
  have hl : ∀ (i : Fin a) (r : Fin (b + 1)), l i r = L i r := fun i r => dif_pos ⟨i.isLt, r.isLt⟩
  let f : ℕ → ℕ → ℕ → ℕ := fun i r =>
    if h : i < a ∧ r < b then stepFun (st ⟨i, h.1⟩ ⟨r, h.2⟩) else id
  have hf : ∀ (i : Fin a) (r : Fin b), f i r = stepFun (st i r) := fun i r =>
    dif_pos ⟨i.isLt, r.isLt⟩
  have hlc : ∀ (i : Fin a) (r : Fin b),
      l i r = stepLen (st i r) 0 ∧ l i (r + 1) = stepLen (st i r) 1 := fun i r =>
    ⟨(hl i r.castSucc).trans (hl₀ i r).symm, (hl i r.succ).trans (hl₁ i r).symm⟩
  let S : StepData a b :=
    { obj := O
      obj_ne_zero := fun i hi => (hO ⟨i, by omega⟩).trans_ne (ho _)
      obj_le := fun i hi =>
        le_of_eq_of_le (hO (Fin.castSucc ⟨i, hi⟩))
          ((hmono ⟨i, hi⟩).trans_eq (hO (Fin.succ ⟨i, hi⟩)).symm)
      len := l
      map := f
      map_lt := fun i hi r hr x hx => by
        rw [(hlc ⟨i, hi⟩ ⟨r, hr⟩).2, hf ⟨i, hi⟩ ⟨r, hr⟩]
        exact stepFun_lt (hx.trans_eq (hlc ⟨i, hi⟩ ⟨r, hr⟩).1)
      map_mono := fun i hi r hr x y hxy hy => by
        rw [hf ⟨i, hi⟩ ⟨r, hr⟩]
        exact stepFun_mono hxy (hy.trans_eq (hlc ⟨i, hi⟩ ⟨r, hr⟩).1)
      len_pos := fun i hi r hr e₁ e₂ => (hpos ⟨i, hi⟩ ⟨r, by omega⟩
        ((hO (Fin.castSucc ⟨i, hi⟩)).symm.trans e₁)
        ((hO (Fin.succ ⟨i, hi⟩)).symm.trans e₂)).trans_eq (hl ⟨i, hi⟩ ⟨r, by omega⟩).symm
      map_last := fun i hi r hr e₁ e₂ => by
        rw [hf ⟨i, hi⟩ ⟨r, hr⟩, (hlc ⟨i, hi⟩ ⟨r, hr⟩).1, (hlc ⟨i, hi⟩ ⟨r, hr⟩).2]
        exact stepFun_last
          ((h₀ ⟨i, hi⟩ ⟨r, hr⟩).trans ((hO (Fin.castSucc ⟨i, hi⟩)).symm.trans e₁))
          ((h₁ ⟨i, hi⟩ ⟨r, hr⟩).trans ((hO (Fin.succ ⟨i, hi⟩)).symm.trans e₂))
      len_idle := fun i hi r hr e₂ => (hl ⟨i, hi⟩ ⟨r, by omega⟩).trans
        (hidle _ _ ((hO (Fin.castSucc ⟨i, hi⟩)).symm.trans e₂)) }
  have hlw : ∀ r i, S.cell.len r i.castSucc i.succ (Fin.castSucc_le_succ i) = L i r :=
    fun r i => (S.cell_len r i _).trans (hl i r)
  refine ⟨S.cell, funext hO, hlw, fun i r => ?_⟩
  refine MonadModulesCell.ext_of_successive (funext fun k => ?_) (fun k m => ?_) fun k m x y e => ?_
  · fin_cases k
    exacts [(hO i.castSucc).trans (h₀ i r).symm, (hO i.succ).trans (h₁ i r).symm]
  · obtain rfl : m = 0 := Subsingleton.elim _ _
    fin_cases k
    exacts [(hlw r.castSucc i).trans (hl₀ i r).symm, (hlw r.succ i).trans (hl₁ i r).symm]
  · obtain rfl : m = 0 := Subsingleton.elim _ _
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine (S.cell_map r i (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ i) x).trans ?_
    change f i r x = _
    rw [hf, e, stepFun, dif_pos (show (y : ℕ) < stepLen (st i r) 0 from y.isLt)]
    rfl

/-- **Steps that fit together form a cell.** -/
theorem exists_cell_of_steps {a b : ℕ} (hb : 0 < b)
    (st : Fin a → Fin b → rightModuleCells₂.obj (op (biIndex 1 1))) (o : Fin (a + 1) → Fin 3)
    (ho : ∀ i, o i ≠ 0) (h₀ : ∀ i r, (gridOf (st i r)).obj 0 = o i.castSucc)
    (h₁ : ∀ i r, (gridOf (st i r)).obj 1 = o i.succ)
    (hrow : ∀ i (r s : Fin b), (r : ℕ) + 1 = s →
      stepLen (gridOf (st i r)) 1 = stepLen (gridOf (st i s)) 0) :
    ∃ w : rightModuleCells₂.obj (op (biIndex a b)), (gridOf w).obj = o ∧
      ∀ i r, rightModuleCells₂.map (stepAt (K := biIndex a b) i r).op w = st i r := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  let g i r := gridOf (st i r)
  let L : Fin a → Fin (b + 2) → ℕ := fun i =>
    Fin.lastCases (stepLen (g i (Fin.last b)) 1) fun r => stepLen (g i r) 0
  have hL : ∀ i r, ∃ r' k, L i r = stepLen (g i r') k := fun i r => by
    induction r using Fin.lastCases with
    | last => exact ⟨Fin.last b, 1, Fin.lastCases_last⟩
    | cast r => exact ⟨r, 0, Fin.lastCases_castSucc _⟩
  obtain ⟨w, hw, -, hs⟩ := exists_grid_of_data o ho
    (fun i => (h₀ i 0).symm.trans_le (((g i 0).obj_monotone (Fin.zero_le _)).trans_eq (h₁ i 0)))
    L
    (fun i r e₁ e₂ => by
      obtain ⟨r', k, e⟩ := hL i r
      rw [e]
      exact stepLen_pos ((h₀ i r').trans e₁) ((h₁ i r').trans e₂) k)
    (fun i r e => by
      obtain ⟨r', k, e'⟩ := hL i r
      rw [e']
      exact stepLen_eq_zero ((h₀ i r').trans e) k)
    g h₀ h₁ (fun i r => by simp [L]) fun i r => by
      induction r using Fin.lastCases with
      | last => simp [L]
      | cast r =>
        refine (hrow i r.castSucc r.succ (by simp)).trans ?_
        rw [show r.castSucc.succ = r.succ.castSucc from rfl]
        simp only [L, g, Fin.lastCases_castSucc]
  exact ⟨⟨w, fun i => by rw [hw]; exact ho i⟩, hw, fun i r => Subtype.ext (hs i r)⟩

end HigherFusion
