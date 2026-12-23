import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Letters
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.MiddleCuts
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.StandardRowsPrimed

/-!
# The middle cut of the member at minus one

On the rows cut at zero the triangle between the lower side of the middle row, zero and the upper
side over the vertices of the second handle refines the target of that handle, and the triangle
between the lowest row, the lower side and zero over the two ends refines the target of the row
before it.  The first triangle has a degenerate side beside the handle and the empty word after
the letter at zero, and the long side of the second is degenerate up to components.

## Main definitions

* `CobordismGeneral.Exchange.primedCuts`: the sheet of the member at `-1` with rows cut at zero.
* `CobordismGeneral.Exchange.primedCutTriangle`, `primedCutCurve`: the two triangles.

## Main results

* `CobordismGeneral.Exchange.edgeOf_primedCutTriangle`, `π₀_mk_primedCutTriangle_column`,
  `π₀_mk_primedCutTriangle_fst`: the first triangle.
* `CobordismGeneral.Exchange.edgeOf_primedCutCurve_start`, `edgeOf_primedCutCurve_finish`,
  `π₀_mk_primedCutCurve_long`: the second.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge
open CobordismLow CobordismGeneral.Generation CobordismGeneral.Sites
open CobordismGeneral.Sites.ExchangePlane
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (lastThree)

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c : ℕ} {hc : c ≤ j + 1} {B₀ : FramingSpace (c + 2) (j + 3)}

/-- **Over every strip the critical values at the parameter minus one avoid the positive
window.** -/
theorem time_cutRow_neg {y : ℕ} {a b : ℝ} (hb : b ∈ Icc (cutRows.lo y) (cutRows.hi y))
    (h : slope (-1) a b = 0) : time (-1) a b < 1 / 20000 ∨ 1 / 10000 < time (-1) a b := by
  obtain ⟨h₁, h₂⟩ := critical_mirror h
  exact (time_cutRow hb h₁).imp (fun e ↦ by linarith) fun e ↦ by linarith

/-- The upper strip of the last time. -/
theorem lastStrips_upper (u : Fin 1) :
    1 / 20000 ≤ lastStrips.lo ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom u) ∧
      lastStrips.hi ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom u) ≤ 1 / 10000 :=
  ⟨(lastStrips_bounds _).2.2.2.1 le_rfl, (lastStrips_bounds _).2.1⟩

/-- At the ends the values are on their sides of the upper window. -/
theorem sides_ends {s x y : ℝ} (hs : |s| ≤ 1) (hy : |y| ≤ 2) (i : Fin 2)
    (h₀ : i = 0 → x ≤ -(7 / 2)) (h₁ : i = 1 → 7 / 2 ≤ x) :
    if exchangeAbove ((between (m := 3) 0 3).toOrderHom i : ℕ)
      then max (1 / 10000) (-(1 / 20000)) < sheared s x y
      else sheared s x y < min (1 / 20000) (1 / 20000) := by
  fin_cases i
  · have := one_le_sheared_of_le hs hy (h₀ rfl)
    change if true = true then _ else _
    simp only [if_true]
    exact max_lt (by linarith) (by linarith)
  · have := sheared_le_neg_one_of_le hs hy (h₁ rfl)
    change if false = true then _ else _
    simp only [Bool.false_eq_true, if_false]
    exact lt_min (by linarith) (by linarith)

variable (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0) {Z : Local.Diagram (j + 3)}
  (yv : (criticalSub (n := j + 2) (CriticalData.IsInFiltration (c + 2))).toDiagram ⟶ Z)

variable (hc B₀) in
/-- **The sheet of the member at `-1` with the rows cut at zero.** -/
abbrev primedCuts : Sheet (exchangeObjects hc B₀) PUnit.{1} 3 3 1 :=
  exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit (-1 : ℝ)) fun _ ↦ abs_neg_one_le

/-- Its intervals. -/
theorem primedCuts_intervals (v w : Fin 4) :
    let S := primedCuts hc B₀
    (S.cutLo v PUnit.unit = ![-(9 / 2), -(7 / 16), -(1 / 1024), 7 / 2] v ∧
      S.cutHi v PUnit.unit = ![-(7 / 2), -(13 / 32), 1 / 1024, 9 / 2] v) ∧
    (S.rowLo w PUnit.unit = cutRows.lo w ∧ S.rowHi w PUnit.unit = cutRows.hi w) ∧
    S.timeLo 1 PUnit.unit = 1 / 20000 ∧ S.timeHi 1 PUnit.unit = 1 / 10000 := by
  intro S
  obtain ⟨⟨a₁, a₂⟩, hr, e₁, e₂⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := cutRows)
    (σ := ContinuousMap.const PUnit.{1} (-1 : ℝ)) (hσ := fun _ ↦ abs_neg_one_le) PUnit.unit v w 1
  refine ⟨⟨a₁.trans ?_, a₂.trans ?_⟩, hr, e₁.trans ?_, e₂.trans ?_⟩
  · fin_cases v <;> simp [leftCuts, Strips.four]
  · fin_cases v <;> simp [leftCuts, Strips.four]
  · simp [lastStrips, Strips.two]
  · simp [lastStrips, Strips.two]

include hB

/-- The middle row between the left end and zero, and zero and the upper side, over the second
handle. -/
theorem isPiece_primedCutTriangle :
    (primedCuts hc B₀).IsPiece (SimplexCategory.δ (2 : Fin 4))
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
  refine isPiece_of_signs hB cutRows_mem (1 / 20000) (1 / 10000) lastStrips_upper
    (fun i p x y hx hx' hy hy' ↦ ?_) fun w p x y _ _ hy hy' hs hl ↦ ?_
  · have b₀ := ((cutRows_bounds _).2.2.2.2.1 (show 1 ≤ ((1 : Fin 4) : ℕ) from le_rfl)).trans hy
    have b₁ := hy'.trans (cutRows_bounds _).2.1
    have hy₂ : |y| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hl : ∀ i : Fin 3, (![-(9 / 2), -(7 / 16), -(1 / 1024), 7 / 2] : Fin 4 → ℝ)
        ((SimplexCategory.δ (2 : Fin 4)).toOrderHom i) = ![-(9 / 2), -(7 / 16), 7 / 2] i :=
      fun i ↦ by fin_cases i <;> rfl
    have hr : ∀ i : Fin 3, (![-(7 / 2), -(13 / 32), 1 / 1024, 9 / 2] : Fin 4 → ℝ)
        ((SimplexCategory.δ (2 : Fin 4)).toOrderHom i) = ![-(7 / 2), -(13 / 32), 9 / 2] i :=
      fun i ↦ by fin_cases i <;> rfl
    obtain ⟨⟨c₀, c₁⟩, -⟩ := primedCuts_intervals (hc := hc) (B₀ := B₀)
      ((SimplexCategory.δ (2 : Fin 4)).toOrderHom i) 0
    replace hx := (c₀.trans (hl i)).symm.trans_le hx
    replace hx' := hx'.trans_eq (c₁.trans (hr i))
    fin_cases i <;> norm_num at hx hx'
    · have := one_le_sheared_of_le (s := -1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      change if true = true then max _ _ < sheared (-1) x y else _
      simp only [if_true]
      exact max_lt (by linarith) (by linarith)
    · have := lt_sheared_right (a := -x) (b := y) ⟨by linarith, by linarith⟩ (by linarith)
        (by linarith)
      change if false = true then _ else sheared (-1) x y < _
      simp only [Bool.false_eq_true, if_false]
      have := sheared_mirror x y
      exact lt_min (by linarith) (by linarith)
    · have := sheared_le_neg_one_of_le (s := -1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      change if false = true then _ else sheared (-1) x y < _
      simp only [Bool.false_eq_true, if_false]
      exact lt_min (by linarith) (by linarith)
  · change slope (-1) (x - 3 / 16 * -1 * y) y = 0 at hs
    change time (-1) (x - 3 / 16 * -1 * y) y ∈ _ at hl
    rcases time_cutRow_neg ⟨hy, hy'⟩ hs with e | e <;> linarith [hl.1, hl.2]

/-- The lowest row, the lower side of the middle one and zero over the two ends. -/
theorem isPiece_primedCutCurve :
    (primedCuts hc B₀).IsPiece (between (m := 3) 0 3)
      (SimplexCategory.mkOfLeComp (n := 3) 0 1 2 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
  refine isPiece_of_signs hB cutRows_mem (1 / 20000) (1 / 10000) lastStrips_upper
    (fun i p x y hx hx' hy hy' ↦ ?_) fun w p x y _ _ hy hy' hs hl ↦ ?_
  · exact sides_ends (abs_neg_one_le) (abs_le.2 ⟨(cutRows_mem _).1.trans hy,
      hy'.trans (cutRows_mem _).2⟩) i
      (fun e ↦ by subst e; exact hx'.trans_eq (exchangeSheet_end p).1.2)
      fun e ↦ by subst e; exact (exchangeSheet_end p).2.1.symm.trans_le hx
  · change slope (-1) (x - 3 / 16 * -1 * y) y = 0 at hs
    change time (-1) (x - 3 / 16 * -1 * y) y ∈ _ at hl
    rcases time_cutRow_neg ⟨hy, hy'⟩ hs with e | e <;> linarith [hl.1, hl.2]

/-- **The lowest row and zero, between the ends, slide to one another**: at the parameter zero
they do, and over each the parameter moves to zero. -/
theorem π₀_mk_primedCuts_middle {b : ℕ} {g g₁ : ⦋b⦌ ⟶ ⦋3⦌}
    (hg : ∀ w, g.toOrderHom w = 0 ∨ g.toOrderHom w = 2)
    (hg₁ : ∀ w, g₁.toOrderHom w = 0 ∨ g₁.toOrderHom w = 2)
    (h : (primedCuts hc B₀).IsPiece (between (m := 3) 0 3) g (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    (h₁ : (primedCuts hc B₀).IsPiece (between (m := 3) 0 3) g₁ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    {mk : Fin 2 → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv
      (exchangeAbove ((between (m := 3) 0 3).toOrderHom i : ℕ)) = mk i) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point yv h₁ PUnit.unit hmk) := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let σ : C(unitInterval, ℝ) := ⟨fun t ↦ -(t : ℝ), by fun_prop⟩
  have hσ : ∀ t, |σ t| ≤ 1 := fun t ↦ abs_le.2
    ⟨neg_le_neg t.2.2, by change -(t : ℝ) ≤ 1; linarith [t.2.1]⟩
  have hhi : ∀ {g : ⦋b⦌ ⟶ ⦋3⦌} (_ : ∀ w, g.toOrderHom w = 0 ∨ g.toOrderHom w = 2) (w),
      cutRows.hi (g.toOrderHom w) ≤ 1 / 512 := fun {g} hg w ↦
    (cutRows_bounds _).2.2.2.1 (by rcases hg w with e | e <;> rw [e] <;> decide)
  have hpiece : ∀ {g : ⦋b⦌ ⟶ ⦋3⦌} (_ : ∀ w, g.toOrderHom w = 0 ∨ g.toOrderHom w = 2),
      (exchangeSheet hc B₀ cutRows σ hσ).IsPiece (between (m := 3) 0 3) g
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := fun {g} hg ↦ by
    refine isPiece_of_signs hB cutRows_mem (1 / 20000) (1 / 10000) lastStrips_upper
      (fun i p x y hx hx' hy hy' ↦ sides_ends (hσ p)
        (abs_le.2 ⟨(cutRows_mem _).1.trans hy, hy'.trans (cutRows_mem _).2⟩) i
        (fun e ↦ by subst e; exact hx'.trans_eq (exchangeSheet_end p).1.2)
        fun e ↦ by subst e; exact (exchangeSheet_end p).2.1.symm.trans_le hx)
      fun w p x y _ _ hy hy' hs hl ↦ ?_
    rcases hg w with e | e <;> rw [e] at hy hy'
    · exact absurd hs (slope_neg_of_le (hσ p) (hy'.trans ((cutRows_bounds _).2.2.1 rfl))).ne
    · exact lt_irrefl _ (hl.1.trans (time_middle_critical_lt (neg_nonpos.2 p.2.1)
        (hy'.trans ((cutRows_bounds _).2.2.2.1 le_rfl))
        (Or.inr (((cutRows_bounds _).2.2.2.2.2 le_rfl).trans hy)) hs))
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hzero : ∀ {g : ⦋b⦌ ⟶ ⦋3⦌} (_ : ∀ w, g.toOrderHom w = 0 ∨ g.toOrderHom w = 2),
      (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (0 : ℝ)) fun _ ↦ h0).IsPiece
        (between (m := 3) 0 3) g (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := fun {g} hg ↦ by
    refine isPiece_of_signs hB cutRows_mem (1 / 20000) (1 / 10000) lastStrips_upper
      (fun i p x y hx hx' hy hy' ↦ sides_ends h0
        (abs_le.2 ⟨(cutRows_mem _).1.trans hy, hy'.trans (cutRows_mem _).2⟩) i
        (fun e ↦ by subst e; exact hx'.trans_eq (exchangeSheet_end p).1.2)
        fun e ↦ by subst e; exact (exchangeSheet_end p).2.1.symm.trans_le hx)
      fun w p x y _ _ hy hy' hs hl ↦ ?_
    exact lt_irrefl _ (hl.1.trans
      (time_middle_critical_lt le_rfl (hy'.trans (hhi hg w)) (Or.inl rfl) hs))
  have hmove : ∀ {g : ⦋b⦌ ⟶ ⦋3⦌} (hg : ∀ w, g.toOrderHom w = 0 ∨ g.toOrderHom w = 2)
      (h : (primedCuts hc B₀).IsPiece (between (m := 3) 0 3) g
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)),
      SSet.π₀.mk (Sheet.point yv (hzero hg) PUnit.unit hmk) =
        SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) := fun {g} hg h ↦
    π₀_mk_point_path yv (ContinuousMap.id unitInterval) (by simp [σ]) (by simp [σ]) (hpiece hg)
      (hzero hg) h hmk
  rw [← hmove hg h, ← hmove hg₁ h₁]
  refine π₀_mk_point_slide yv hB cutRows_mem (hzero hg) (hzero hg₁) ![-(9 / 2), 7 / 2]
    ![-(7 / 2), 9 / 2] (fun _ ↦ -2) (fun _ ↦ 1 / 512) (1 / 20000) (1 / 10000) (fun i v hv ↦ ?_)
    (fun i v hv ↦ ?_) (fun i v hv ↦ ?_) (fun i x y hx hx' hy hy' ↦ ?_)
    (fun i x y _ _ _ hy' hs hl ↦ lt_irrefl _
      (hl.1.trans (time_middle_critical_lt le_rfl hy' (Or.inl rfl) hs)))
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ ↦ rfl) hmk hmk
  · obtain ⟨⟨e₁, e₂⟩, -⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := cutRows)
      (σ := ContinuousMap.const PUnit.{1} (0 : ℝ)) (hσ := fun _ ↦ h0) PUnit.unit v 0 0
    rw [e₁, e₂]
    fin_cases i <;> fin_cases v <;> first
      | (exact absurd hv (by decide))
      | (simp [leftCuts, rightCuts, Strips.four]; norm_num)
  · obtain ⟨-, ⟨e₁, e₂⟩, -⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := cutRows)
      (σ := ContinuousMap.const PUnit.{1} (0 : ℝ)) (hσ := fun _ ↦ h0) PUnit.unit 0 v 0
    rw [e₁, e₂]
    rcases hv with rfl | rfl
    exacts [⟨(cutRows_mem _).1, hhi hg i⟩, ⟨(cutRows_mem _).1, hhi hg₁ i⟩]
  · obtain ⟨-, -, e₁, e₂⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := cutRows)
      (σ := ContinuousMap.const PUnit.{1} (0 : ℝ)) (hσ := fun _ ↦ h0) PUnit.unit 0 0 v
    rw [e₁, e₂]
    rcases hv with rfl | rfl <;> exact lastStrips_upper i
  · exact sides_ends h0 (abs_le.2 ⟨hy, hy'.trans (by norm_num)⟩) i
      (fun e ↦ by subst e; simpa using hx') fun e ↦ by subst e; simpa using hx

variable (hW : IsTripleSegal (diagramTriple (lastThree j ⋙ Z)))
  {o : Bool → Objects (diagramTriple (lastThree j ⋙ Z))}
  (ho : ∀ s, (exchangeObjects hc B₀).object yv s = o s)

/-- **The triangle at zero on the target of the second handle.** -/
def primedCutTriangle :
    levelPoint ((chainFibre (diagramTriple (lastThree j ⋙ Z))).obj
      (pairShape hW (o true) (o false) (o false)).shape) 2 :=
  Sheet.point yv (isPiece_primedCutTriangle hB) PUnit.unit (object_primedHandle yv ho)

/-- **The triangle at zero on the target of the row before the second handle.** -/
def primedCutCurve :
    levelPoint ((chainFibre (diagramTriple (lastThree j ⋙ Z))).obj
      (edgeShape (o true) (o false))) 2 :=
  Sheet.point yv (isPiece_primedCutCurve hB) PUnit.unit (object_ends yv ho)

section Rows

variable {a : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape (o true) (o false))}
  {b : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape (o false) (o false))}
  {d : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape (o true) (o false))}
  (w : CompObj (isSegalFamily_chainFibre hW) (pairShape hW (o true) (o false) (o false)) a b d)

/-- **The long side of the triangle is the target of the second handle.** -/
theorem edgeOf_primedCutTriangle :
    edgeOf _ (primedCutTriangle hB yv hW ho) 0 2 =
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (primedRows hB yv hW ho w).handle := by
  have hh := isPiece_primedHandle (hc := hc) (j := j) hB
  have h := (isPiece_primedCutTriangle (hc := hc) (j := j) hB).of_comp (𝟙 _)
    (SimplexCategory.mkOfLe (n := 2) 0 2 (by decide)) (𝟙 _) (Category.id_comp _)
    (show _ = SimplexCategory.mkOfLe (n := 3) 1 3 (by decide) by decide) (Category.id_comp _)
  have h' := hh.of_comp (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (Category.id_comp _)
    (Category.id_comp _) (Category.comp_id _)
  refine ((Sheet.faceAt_point yv (isPiece_primedCutTriangle hB) _ _
    (SimplexCategory.mkOfLe (n := 2) 0 2 (by decide))
    ((isPiece_primedCutTriangle hB).of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
      (Category.id_comp _))).trans (Sheet.point_congr yv _ _ _ h rfl (by decide) rfl
        (object_primedHandle yv ho))).trans ?_
  refine (point_exchangeSheet_eq yv h h' (ContinuousMap.id _) PUnit.unit (fun _ ↦ rfl) (fun v ↦ ?_)
    (object_primedHandle yv ho)).trans
    ((Sheet.rowAt_point yv hh _ _ _ (hh.of_comp (𝟙 _) (𝟙 _) _ (Category.id_comp _)
      (Category.id_comp _) rfl)).trans (Sheet.point_congr yv _ _ _ h' rfl rfl (Category.comp_id _)
        (object_primedHandle yv ho))).symm
  fin_cases v <;> norm_num [exchangeRows, cutRows, Strips.four] <;> exact ⟨rfl, rfl⟩

/-- **The short first side of the second triangle is the target of the row before the handle.** -/
theorem edgeOf_primedCutCurve_start :
    edgeOf _ (primedCutCurve hB yv ho) 0 1 = rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (faceAt (between (m := 3) 0 1) (primedRows hB yv hW ho w).member) := by
  have hw := isPiece_primedWhole (hc := hc) (j := j) hB
  have h := (isPiece_primedCutCurve (hc := hc) (j := j) hB).of_comp (𝟙 _)
    (SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) (𝟙 _) (Category.id_comp _)
    (show _ = between (m := 3) 0 1 by decide) (Category.id_comp _)
  have h₁ := hw.of_comp (𝟙 _) (between (m := 3) 0 1) (𝟙 _) (Category.id_comp _)
    (Category.comp_id _) (Category.id_comp _)
  have h' := h₁.of_comp (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (Category.id_comp _)
    (Category.id_comp _) (Category.comp_id _)
  refine ((Sheet.faceAt_point yv (isPiece_primedCutCurve hB) _ _
    (SimplexCategory.mkOfLe (n := 2) 0 1 (by decide))
    ((isPiece_primedCutCurve hB).of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
      (Category.id_comp _))).trans (Sheet.point_congr yv _ _ _ h rfl (by decide) rfl
        (object_ends yv ho))).trans ?_
  refine (point_exchangeSheet_eq yv h h' (ContinuousMap.id _) PUnit.unit (fun _ ↦ rfl) (fun v ↦ ?_)
    (object_ends yv ho)).trans
    ((congrArg (rowAt _) ((Sheet.faceAt_point yv hw _ _ _ (hw.of_comp (𝟙 _) _ (𝟙 _)
      (Category.id_comp _) rfl (Category.id_comp _))).trans (Sheet.point_congr yv _ _ _ h₁ rfl
        (Category.comp_id _) rfl (object_ends yv ho)))).trans
      ((Sheet.rowAt_point yv h₁ _ _ _ (h₁.of_comp (𝟙 _) (𝟙 _) _ (Category.id_comp _)
        (Category.id_comp _) rfl)).trans (Sheet.point_congr yv _ _ _ h' rfl rfl (Category.comp_id _)
          (object_ends yv ho)))).symm
  fin_cases v <;> norm_num [exchangeRows, cutRows, Strips.four] <;> exact ⟨rfl, rfl⟩

end Rows

/-- **The other short side is the first side of the first triangle, composed.** -/
theorem edgeOf_primedCutCurve_finish :
    edgeOf _ (primedCutCurve hB yv ho) 1 2 =
      imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map
        (pairShape hW (o true) (o false) (o false)).compMap)
        (edgeOf _ (primedCutTriangle hB yv hW ho) 0 1) := by
  have h := (isPiece_primedCutCurve (hc := hc) (j := j) hB).of_comp (𝟙 _)
    (SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)) (𝟙 _) (Category.id_comp _)
    (show _ = between (m := 3) 1 2 by decide) (Category.id_comp _)
  have h' := (isPiece_primedCutTriangle (hc := hc) (j := j) hB).of_comp (𝟙 _)
    (SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) (𝟙 _) (Category.id_comp _)
    (show _ = between (m := 3) 1 2 by decide) (Category.id_comp _)
  have e : ChainShape.Hom.index (pairShape hW (o true) (o false) (o false)).compMap ≫
      SimplexCategory.δ (2 : Fin 4) = between (m := 3) 0 3 := by
    ext i; fin_cases i <;> rfl
  refine ((Sheet.faceAt_point yv (isPiece_primedCutCurve hB) _ _
    (SimplexCategory.mkOfLe (n := 2) 1 2 (by decide))
    ((isPiece_primedCutCurve hB).of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
      (Category.id_comp _))).trans (Sheet.point_congr yv _ _ _ h rfl (by decide) rfl
        (object_ends yv ho))).trans ?_
  refine ((congrArg (imageAt _) ((Sheet.faceAt_point yv (isPiece_primedCutTriangle hB) _ _
    (SimplexCategory.mkOfLe (n := 2) 0 1 (by decide))
    ((isPiece_primedCutTriangle hB).of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
      (Category.id_comp _))).trans (Sheet.point_congr yv _ _ _ h' rfl (by decide) rfl
        (object_primedHandle yv ho)))).trans
      ((Sheet.imageAt_point yv h' _ _ _ (e ▸ h) (e ▸ object_ends yv ho)).trans
        (Sheet.point_congr yv _ _ _ h e rfl rfl (object_ends yv ho)))).symm

/-- **The long side of the second triangle is degenerate** up to components. -/
theorem π₀_mk_primedCutCurve_long :
    ∃ a₂ : levelPoint ((chainFibre (diagramTriple (lastThree j ⋙ Z))).obj
        (edgeShape (o true) (o false))) 0,
      SSet.π₀.mk (edgeOf _ (primedCutCurve hB yv ho) 0 2) =
        SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₂) := by
  have h := (isPiece_primedCutCurve (hc := hc) (j := j) hB).of_comp (𝟙 _)
    (SimplexCategory.mkOfLe (n := 2) 0 2 (by decide)) (𝟙 _) (Category.id_comp _)
    (show _ = between (m := 3) 0 2 by decide) (Category.id_comp _)
  have hv := h.of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (Category.id_comp _)
    (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 by decide) (Category.id_comp _)
  have h' := hv.of_comp (𝟙 _) (SimplexCategory.σ (0 : Fin 1)) (𝟙 _) (Category.id_comp _) rfl
    (Category.id_comp _)
  refine ⟨Sheet.point yv hv PUnit.unit (object_ends yv ho), ?_⟩
  refine (congrArg SSet.π₀.mk ((Sheet.faceAt_point yv (isPiece_primedCutCurve hB) _ _
    (SimplexCategory.mkOfLe (n := 2) 0 2 (by decide))
    ((isPiece_primedCutCurve hB).of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
      (Category.id_comp _))).trans (Sheet.point_congr yv _ _ _ h rfl (by decide) rfl
        (object_ends yv ho)))).trans ?_
  refine (π₀_mk_primedCuts_middle hB yv ?_ ?_ h h' (object_ends yv ho)).trans
    (congrArg SSet.π₀.mk (Sheet.faceAt_point yv hv _ _ _ h').symm)
  · intro v; fin_cases v <;> simp <;> decide
  · intro v; exact Or.inl rfl

/-- **The side of the triangle beside the handle is degenerate** up to components. -/
theorem π₀_mk_primedCutTriangle_fst :
    ∃ a₁ : levelPoint ((chainFibre (diagramTriple (lastThree j ⋙ Z))).obj
        (edgeShape (o true) (o false))) 0,
      SSet.π₀.mk (imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map
        (pairShape hW (o true) (o false) (o false)).fstMap)
        (edgeOf _ (primedCutTriangle hB yv hW ho) 0 1)) =
        SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₁) := by
  have h' := (isPiece_primedCutTriangle (hc := hc) (j := j) hB).of_comp (𝟙 _)
    (SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) (𝟙 _) (Category.id_comp _)
    (show _ = between (m := 3) 1 2 by decide) (Category.id_comp _)
  have h : (primedCuts hc B₀).IsPiece (between (m := 3) 0 1) (between (m := 3) 1 2)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
    h'.of_comp (between (m := 2) 0 1) (𝟙 _) (𝟙 _) (by decide) (Category.id_comp _)
      (Category.id_comp _)
  have hv := h.of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (Category.id_comp _)
    (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 1 by decide) (Category.id_comp _)
  have hmk : ∀ i : Fin 2, (exchangeObjects hc B₀).object yv
      (exchangeAbove ((between (m := 3) 0 1).toOrderHom i : ℕ)) = ![o true, o false] i := fun i ↦ by
    rw [ho]
    fin_cases i <;> rfl
  have e : ChainShape.Hom.index (pairShape hW (o true) (o false) (o false)).fstMap ≫
      SimplexCategory.δ (2 : Fin 4) = between (m := 3) 0 1 := by
    ext i; fin_cases i <;> rfl
  refine ⟨Sheet.point yv hv PUnit.unit hmk, ?_⟩
  refine (congrArg SSet.π₀.mk ((congrArg (imageAt _) ((Sheet.faceAt_point yv
    (isPiece_primedCutTriangle hB) _ _ (SimplexCategory.mkOfLe (n := 2) 0 1 (by decide))
    ((isPiece_primedCutTriangle hB).of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
      (Category.id_comp _))).trans (Sheet.point_congr yv _ _ _ h' rfl (by decide) rfl
        (object_primedHandle yv ho)))).trans
      ((Sheet.imageAt_point yv h' _ _ _ (e ▸ h) (e ▸ hmk)).trans
        (Sheet.point_congr yv _ _ _ h e rfl rfl hmk)))).trans ?_
  refine π₀_mk_eq_faceAt_of_const yv hv fun h₁ ↦ π₀_mk_point_slide yv hB cutRows_mem h h₁
    ![-(9 / 2), -(7 / 16)] ![-(7 / 2), -(13 / 32)] (fun _ ↦ -(1 / 16)) (fun _ ↦ 1 / 512)
    (1 / 20000) (1 / 10000) (fun i v hi ↦ ?_) (fun i v hi ↦ ?_) (fun i v hi ↦ ?_)
    (fun i x y hx hx' hy hy' ↦ ?_) (fun i x y _ hx' hy _ hs hl ↦ ?_)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ ↦ rfl) hmk hmk
  · obtain ⟨⟨e₁, e₂⟩, -⟩ := primedCuts_intervals (hc := hc) (B₀ := B₀) v 0
    rw [e₁, e₂]
    fin_cases i <;> fin_cases v <;> first | (exact absurd hi (by decide)) | norm_num
  · obtain ⟨-, ⟨e₁, e₂⟩, -⟩ := primedCuts_intervals (hc := hc) (B₀ := B₀) 0 v
    rw [e₁, e₂]
    have hv' : 1 ≤ (v : ℕ) ∧ (v : ℕ) ≤ 2 := by
      fin_cases i <;> fin_cases v <;> first | (exact absurd hi (by decide)) | decide
    exact ⟨(cutRows_bounds _).2.2.2.2.1 hv'.1, (cutRows_bounds _).2.2.2.1 hv'.2⟩
  · obtain rfl : v = 1 := by rcases hi with e | e <;> exact e
    exact ⟨(primedCuts_intervals 0 0).2.2.1.ge, (primedCuts_intervals 0 0).2.2.2.le⟩
  · have hy₂ : |y| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    fin_cases i <;> norm_num at hx hx'
    · have := one_le_sheared_of_le (s := -1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      change if true = true then max _ _ < sheared (-1) x y else _
      simp only [if_true]
      exact max_lt (by linarith) (by linarith)
    · have := lt_sheared_right (a := -x) (b := y) ⟨by linarith, by linarith⟩ (by linarith)
        (by linarith)
      change if false = true then _ else sheared (-1) x y < _
      simp only [Bool.false_eq_true, if_false]
      exact lt_min (by linarith [sheared_mirror x y]) (by linarith [sheared_mirror x y])
  · change x ≤ -(13 / 32) at hx'
    have : sheared (-1) x y ≤ 0 := time_nonpos_of_slope (by linarith) hy hs
    linarith [hl.1]

omit hW in
/-- Over zero the cuts right of the lower side slide to the right end. -/
theorem π₀_mk_primedCuts_slide {a : ℕ} {f f₁ : ⦋a⦌ ⟶ ⦋3⦌}
    (hf : ∀ i, f.toOrderHom i = 0 ∧ f₁.toOrderHom i = 0 ∨
      (f.toOrderHom i = 1 ∨ f.toOrderHom i = 3) ∧ f₁.toOrderHom i = 3)
    (h : (primedCuts hc B₀).IsPiece f (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    (h₁ : (primedCuts hc B₀).IsPiece f₁ (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f.toOrderHom i : ℕ)) = mk i)
    (hmk₁ : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f₁.toOrderHom i : ℕ)) = mk i) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point yv h₁ PUnit.unit hmk₁) := by
  have hw : ∀ i, exchangeAbove (f.toOrderHom i : ℕ) = exchangeAbove (f₁.toOrderHom i : ℕ) :=
    fun i ↦ by rcases hf i with ⟨e, e'⟩ | ⟨e | e, e'⟩ <;> simp [e, e', exchangeAbove]
  refine π₀_mk_point_slide yv hB cutRows_mem h h₁
    (fun i ↦ if f.toOrderHom i = 0 then -(9 / 2) else -(7 / 16))
    (fun i ↦ if f.toOrderHom i = 0 then -(7 / 2) else 9 / 2) (fun _ ↦ -(1 / 512))
    (fun _ ↦ 1 / 512) (1 / 20000) (1 / 10000) (fun i v hi ↦ ?_) (fun i v hi ↦ ?_)
    (fun i v hi ↦ ?_) (fun i x y hx hx' hy hy' ↦ ?_)
    (fun i x y _ _ hy hy' hs hl ↦ lt_irrefl _
      (hl.1.trans (time_middle_critical_lt (by norm_num) hy' (Or.inr hy) hs)))
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hw hmk hmk₁
  · obtain ⟨⟨e₁, e₂⟩, -⟩ := primedCuts_intervals (hc := hc) (B₀ := B₀) v 0
    rw [e₁, e₂]
    rcases hf i with ⟨e, e'⟩ | ⟨e | e, e'⟩ <;> rw [e, e'] at hi <;> rcases hi with rfl | rfl <;>
      simp [e]
    all_goals norm_num
  · obtain rfl : v = 2 := by rcases hi with e | e <;> exact e
    obtain ⟨-, ⟨e₁, e₂⟩, -⟩ := primedCuts_intervals (hc := hc) (B₀ := B₀) 0 2
    rw [e₁, e₂]
    exact ⟨(cutRows_bounds _).2.2.2.2.2 le_rfl, (cutRows_bounds _).2.2.2.1 le_rfl⟩
  · obtain rfl : v = 1 := by rcases hi with e | e <;> exact e
    exact ⟨(primedCuts_intervals 0 0).2.2.1.ge, (primedCuts_intervals 0 0).2.2.2.le⟩
  · have hy₂ : |y| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rcases hf i with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e] at hx' ⊢
      simp only [if_true] at hx'
      have := one_le_sheared_of_le (s := -1) (a := x) (b := y) (by simp) hy₂ hx'
      change if true = true then max _ _ < sheared (-1) x y else _
      simp only [if_true]
      exact max_lt (by linarith) (by linarith)
    · have e₀ : f.toOrderHom i ≠ 0 := by rcases e with e | e <;> rw [e] <;> decide
      simp only [e₀, if_false] at hx
      rw [show exchangeAbove (f.toOrderHom i : ℕ) = false by
        rcases e with e | e <;> rw [e] <;> rfl, if_neg (by decide)]
      have := sheared_middle_lt (a := x) hx (abs_le.2 ⟨hy, hy'⟩)
      exact lt_min this this

omit hW ho in
/-- **The middle column of the triangle** is the letter from above followed by the empty word. -/
theorem π₀_mk_primedCutTriangle_column
    {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj (lastThree j ⋙ Z))}
    {T : WordPoints (diagramTriple (lastThree j ⋙ Z)) (exchangeMark hc B₀ yv)}
    (hT : HasExchangeLetters hB yv hZ T) :
    SSet.π₀.mk (columnAt 1 (primedCutTriangle hB yv (isTripleSegal_diagramTriple hZ)
        (o := exchangeMark hc B₀ yv) fun _ ↦ rfl)) =
      SSet.π₀.mk (rowAt (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) ((exchangeWords hZ T).pair
        isAlternating_true_false (IsAlternating.zero false) rfl).pair.mark) := by
  have h := isPiece_primedCutTriangle (hc := hc) (j := j) hB
  have h₁ := h.of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (𝟙 _) (Category.id_comp _)
    (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 2 by decide) (Category.id_comp _)
  have h₀ := h.of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (𝟙 _) (Category.id_comp _) rfl
    (Category.id_comp _)
  refine π₀_mk_column_eq hZ _ 0 ?_
  refine (congrArg SSet.π₀.mk ((congrArg (rowAt _) (Sheet.faceAt_point yv h _ _ _ h₀)).trans
    ((Sheet.rowAt_point yv h₀ _ _ _ (h₀.of_comp (𝟙 _) (𝟙 _) _ (Category.id_comp _)
      (Category.id_comp _) rfl)).trans (Sheet.point_congr yv _ _ _ h₁ rfl (by decide) (by decide)
        (object_primedHandle yv fun _ ↦ rfl))))).trans ?_
  refine ((exchangeWords hZ T).pair isAlternating_true_false (IsAlternating.zero false)
    rfl).π₀_mk_eq_of_parts ?_ ?_
  · -- the letter: to the right end, to the lowest row, then to the member at one
    have h₂ : (primedCuts hc B₀).IsPiece (between (m := 3) 0 3)
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
      h₁.of_comp (between (m := 2) 0 2) (𝟙 _) (𝟙 _) (by decide) (Category.id_comp _)
        (Category.id_comp _)
    have h₃ := (isPiece_primedCutCurve (hc := hc) (j := j) hB).of_comp (𝟙 _)
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (𝟙 _) (Category.id_comp _)
      (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 by decide) (Category.id_comp _)
    have hm : ∀ u : Fin 2, (primedSheet hc B₀).IsPiece (between (m := 3) 0 3)
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ u) := fun u ↦
      (isPiece_primedWhole hB).of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ u) (Category.id_comp _) (Category.comp_id _)
        (Category.comp_id _)
    have hmk : ∀ i : Fin 2, (exchangeObjects hc B₀).object yv
        (exchangeAbove ((between (m := 3) 0 3).toOrderHom i : ℕ)) =
          ![exchangeMark hc B₀ yv true, exchangeMark hc B₀ yv false] i :=
      object_ends yv fun _ ↦ rfl
    refine (congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₁ _ _ _ (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl
      (Category.id_comp _) (Category.id_comp _)) (fun i ↦ by fin_cases i <;> rfl))).trans ?_
    refine Eq.trans ?_ (hT isAlternating_false_true isAlternating_true_false).2.symm
    refine (π₀_mk_primedCuts_slide hB yv (fun i ↦ ?_) _ h₂ _ hmk).trans ?_
    · fin_cases i
      exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Or.inl rfl, rfl⟩]
    refine (π₀_mk_primedCuts_middle hB yv (fun _ ↦ Or.inr rfl) (fun _ ↦ Or.inl rfl) h₂ h₃
      hmk).trans ?_
    refine (congrArg SSet.π₀.mk (point_exchangeSheet_eq yv h₃ (hm 1) (ContinuousMap.id _)
      PUnit.unit (fun _ ↦ rfl) (fun _ ↦ ⟨by norm_num [exchangeRows, cutRows, Strips.four],
        by norm_num [exchangeRows, cutRows, Strips.four]⟩) hmk)).trans ?_
    refine (π₀_mk_point_slide_full yv hB (Or.inr rfl) (hm 1) (hm 0)
      (fun v hv ↦ absurd hv (by revert v; decide)) (Or.inl rfl)
      (Or.inr (Or.inr (Or.inl (by decide)))) hmk).trans ?_
    exact π₀_mk_point_ends yv (isPiece_pathSheet hB _ _ _ (Or.inr ⟨fun _ ↦ rfl, fun i ↦ by
      rw [Set.mem_Icc]; fin_cases i <;> decide⟩)) (hm 0) (isPiece_letterLeft hB) hmk
  · -- right of the cut only the right end remains
    have h₂ : (primedCuts hc B₀).IsPiece (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3)
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
      h₁.of_comp (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (𝟙 _) (𝟙 _) (by decide) (Category.id_comp _)
        (Category.id_comp _)
    have h₃ := h₂.of_comp (ChainShape.Hom.index (degenerateShape (exchangeMark hc B₀ yv false)))
      (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _)
    refine (congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₁ _ _ _ (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl
      (Category.id_comp _) (Category.id_comp _)) (fun i ↦ by fin_cases i <;> rfl))).trans ?_
    refine (π₀_mk_primedCuts_slide hB yv (fun i ↦ ?_) _ h₃ _ (fun i ↦ by
      fin_cases i <;> rfl)).trans ?_
    · fin_cases i
      exacts [Or.inr ⟨Or.inl rfl, rfl⟩, Or.inr ⟨Or.inr rfl, rfl⟩]
    refine (congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₂ _ (fun i ↦ by fin_cases i; rfl)
      (degenerateShape (exchangeMark hc B₀ yv false)) h₃ _).symm).trans ?_
    exact π₀_mk_degenerate_eq_empty hZ T false _

end CobordismGeneral.Exchange
