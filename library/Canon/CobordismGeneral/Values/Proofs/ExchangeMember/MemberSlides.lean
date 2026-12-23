import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.MemberPieces
import Canon.Lemmas.CobordismGeneral.Sites.ExchangeSlides

/-!
# Slides between the parts of a member of the exchange

The intervals of a slide between two parts of a member lie in the hull of theirs.  When the signs
of the values and of the critical values hold on that hull, the slide is admissible, so the points
of the two parts are in one component.

## Main results

* `CobordismGeneral.Exchange.memberSheet_one`, `memberSheet_neg_one`: the intervals at the ends.
* `CobordismGeneral.Exchange.π₀_mk_point_slide`: parts whose hull has the signs.
* `CobordismGeneral.Exchange.π₀_mk_point_slide_full`: slides avoiding all windows.
* `CobordismGeneral.Exchange.π₀_mk_idle_left`, `π₀_mk_idle_right`: the idle rows of the handles.
* `CobordismGeneral.Exchange.π₀_mk_start_left`, `π₀_mk_start_right`: the cuts over the lowest row.
-/

open CategoryTheory Simplicial Set Canon Canon.Bordism
open CobordismLow CobordismGeneral.Generation CobordismGeneral.Sites
open CobordismGeneral.Sites.ExchangePlane
open CobordismGeneral.Values (lastThree)
open CobordismLow.DimensionTwo.DualPart
open HigherCat HigherCat.Bridge

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c : ℕ} {hc : c ≤ j + 1} {B₀ : FramingSpace (c + 2) (j + 3)}

/-- The intervals of the member at `1`. -/
theorem memberSheet_one (hε : |(1 : ℝ)| ≤ 1) (v w : Fin 4) (u : Fin 2) :
    let S := memberSheet hc B₀ 1 hε
    (S.cutLo v PUnit.unit = ![-(9 / 2), -(1 / 1024), 13 / 32, 7 / 2] v ∧
      S.cutHi v PUnit.unit = ![-(7 / 2), 1 / 1024, 7 / 16, 9 / 2] v) ∧
    (S.rowLo w PUnit.unit = ![-2, -(1 / 16), 1 / 32, 1] w ∧
      S.rowHi w PUnit.unit = ![-1, -(1 / 32), 1 / 16, 2] w) ∧
    S.timeLo u PUnit.unit = ![-(1 / 10000), 1 / 20000] u ∧
      S.timeHi u PUnit.unit = ![-(1 / 20000), 1 / 10000] u := by
  intro S
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, e₁, e₂⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀)
    (Bs := exchangeRows) (σ := ContinuousMap.const PUnit.{1} (1 : ℝ)) (hσ := fun _ ↦ hε)
    PUnit.unit v w u
  rw [a₁, a₂, b₁, b₂, e₁, e₂]
  refine ⟨?_, ?_, ?_⟩
  · fin_cases v <;> simp [rightCuts, Strips.four]
  · fin_cases w <;> simp [exchangeRows, Strips.four]
  · fin_cases u <;> simp [lastStrips, Strips.two]

/-- The intervals of the member at `-1`. -/
theorem memberSheet_neg_one (hε : |(-1 : ℝ)| ≤ 1) (v w : Fin 4) (u : Fin 2) :
    let S := memberSheet hc B₀ (-1) hε
    (S.cutLo v PUnit.unit = ![-(9 / 2), -(7 / 16), -(1 / 1024), 7 / 2] v ∧
      S.cutHi v PUnit.unit = ![-(7 / 2), -(13 / 32), 1 / 1024, 9 / 2] v) ∧
    (S.rowLo w PUnit.unit = ![-2, -(1 / 16), 1 / 32, 1] w ∧
      S.rowHi w PUnit.unit = ![-1, -(1 / 32), 1 / 16, 2] w) ∧
    S.timeLo u PUnit.unit = ![-(1 / 10000), 1 / 20000] u ∧
      S.timeHi u PUnit.unit = ![-(1 / 20000), 1 / 10000] u := by
  intro S
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, e₁, e₂⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀)
    (Bs := exchangeRows) (σ := ContinuousMap.const PUnit.{1} (-1 : ℝ)) (hσ := fun _ ↦ hε)
    PUnit.unit v w u
  rw [a₁, a₂, b₁, b₂, e₁, e₂]
  refine ⟨?_, ?_, ?_⟩
  · fin_cases v <;> simp [leftCuts, Strips.four]
  · fin_cases w <;> simp [exchangeRows, Strips.four]
  · fin_cases u <;> simp [lastStrips, Strips.two]

/-- The bounds of the four strips of the rows. -/
theorem exchangeRows_mem (w : ℕ) : -2 ≤ exchangeRows.lo w ∧ exchangeRows.hi w ≤ 2 :=
  ⟨(exchangeRows_bounds w).1, (exchangeRows_bounds w).2.1⟩

variable {ε : ℝ} {hε : |ε| ≤ 1} {Z : Local.Diagram (j + 3)}
  (yv : (criticalSub (CriticalData.IsInFiltration (c + 2))).toDiagram ⟶ Z)

/-- **Slides with signs on the hull.** -/
theorem π₀_mk_point_slide (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0) {Bs : Strips}
    {hσ : ∀ p, |ContinuousMap.const PUnit.{1} ε p| ≤ 1}
    (hBs : ∀ y, -2 ≤ Bs.lo y ∧ Bs.hi y ≤ 2) {a b e : ℕ}
    {f f₁ : ⦋a⦌ ⟶ ⦋3⦌} {g g₁ : ⦋b⦌ ⟶ ⦋3⦌} {k k₁ : ⦋e⦌ ⟶ ⦋1⦌}
    (h : (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} ε) hσ).IsPiece f g k)
    (h₁ : (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} ε) hσ).IsPiece f₁ g₁ k₁)
    (X₀ X₁ : Fin (a + 1) → ℝ) (Y₀ Y₁ : Fin (b + 1) → ℝ) (T₀ T₁ : ℝ)
    (hX : ∀ (i : Fin (a + 1)) v, v = f.toOrderHom i ∨ v = f₁.toOrderHom i →
      X₀ i ≤ (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} ε) hσ).cutLo v PUnit.unit ∧
        (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} ε) hσ).cutHi v PUnit.unit ≤ X₁ i)
    (hY : ∀ (i : Fin (b + 1)) v, v = g.toOrderHom i ∨ v = g₁.toOrderHom i →
      Y₀ i ≤ (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} ε) hσ).rowLo v PUnit.unit ∧
        (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} ε) hσ).rowHi v PUnit.unit ≤ Y₁ i)
    (hT : ∀ (i : Fin (e + 1)) v, v = k.toOrderHom i ∨ v = k₁.toOrderHom i →
      T₀ ≤ (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} ε) hσ).timeLo v PUnit.unit ∧
        (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} ε) hσ).timeHi v PUnit.unit ≤ T₁)
    (hside : ∀ (i : Fin (a + 1)) x y, X₀ i ≤ x → x ≤ X₁ i → Y₀ 0 ≤ y → y ≤ Y₁ (Fin.last b) →
      if exchangeAbove (f.toOrderHom i : ℕ) then max T₁ (-(1 / 20000)) < sheared ε x y
      else sheared ε x y < min T₀ (1 / 20000))
    (hsecond : ∀ (i : Fin (b + 1)) x y, X₀ 0 ≤ x → x ≤ X₁ (Fin.last a) → Y₀ i ≤ y → y ≤ Y₁ i →
      slope ε (x - 3 / 16 * ε * y) y = 0 → sheared ε x y ∉ Ioo T₀ T₁)
    (hzero : 0 ≤ X₀ 0 ∨ X₁ (Fin.last a) ≤ 0 ∨ 0 ≤ Y₀ 0 ∨ Y₁ (Fin.last b) ≤ 0 ∨ k = k₁)
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hw : ∀ i, exchangeAbove (f.toOrderHom i : ℕ) = exchangeAbove (f₁.toOrderHom i : ℕ))
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f.toOrderHom i : ℕ)) = mk i)
    (hmk₁ : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f₁.toOrderHom i : ℕ)) = mk i) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point yv h₁ PUnit.unit hmk₁) := by
  have : ContractibleSpace PUnit.{1} := inferInstance
  have hlo : ∀ {L l l' : ℝ} (t : unitInterval), L ≤ l → L ≤ l' →
      L ≤ (1 - (t : ℝ)) * l + t * l' :=
    fun t h h' ↦ by nlinarith [t.2.1, t.2.2]
  have hhi : ∀ {L l l' : ℝ} (t : unitInterval), l ≤ L → l' ≤ L →
      (1 - (t : ℝ)) * l + t * l' ≤ L :=
    fun t h h' ↦ by nlinarith [t.2.1, t.2.2]
  set S := exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} ε) hσ
  set M := S.mix f f₁ g g₁ k k₁
  have bX : ∀ i p, X₀ i ≤ M.cutLo i p ∧ M.cutHi i p ≤ X₁ i := fun i p ↦ by
    rw [(S.cut_mix f g k f₁ g₁ k₁ p i).1, (S.cut_mix f g k f₁ g₁ k₁ p i).2]
    exact ⟨hlo p.2 (hX i _ (Or.inl rfl)).1 (hX i _ (Or.inr rfl)).1,
      hhi p.2 (hX i _ (Or.inl rfl)).2 (hX i _ (Or.inr rfl)).2⟩
  have bY : ∀ i p, Y₀ i ≤ M.rowLo i p ∧ M.rowHi i p ≤ Y₁ i := fun i p ↦ by
    rw [(S.row_mix f g k f₁ g₁ k₁ p i).1, (S.row_mix f g k f₁ g₁ k₁ p i).2]
    exact ⟨hlo p.2 (hY i _ (Or.inl rfl)).1 (hY i _ (Or.inr rfl)).1,
      hhi p.2 (hY i _ (Or.inl rfl)).2 (hY i _ (Or.inr rfl)).2⟩
  have bT : ∀ i p, T₀ ≤ M.timeLo i p ∧ M.timeHi i p ≤ T₁ := fun i p ↦ by
    rw [(S.time_mix f g k f₁ g₁ k₁ p i).1, (S.time_mix f g k f₁ g₁ k₁ p i).2]
    exact ⟨hlo p.2 (hT i _ (Or.inl rfl)).1 (hT i _ (Or.inr rfl)).1,
      hhi p.2 (hT i _ (Or.inl rfl)).2 (hT i _ (Or.inr rfl)).2⟩
  have hm : M.IsPiece (𝟙 _) (𝟙 _) (𝟙 _) := by
    refine ((isExchange_exchangeSheet hBs _ hσ).mix f g k f₁ g₁ k₁).isPiece
      hB (fun i ↦ ?_) (fun i p x y hx hx' hy hy' hs hl ↦ ?_) fun i p hx hx' hy hy' hl ↦ ?_
    · change ∃ w : ℝ, if exchangeAbove (f.toOrderHom i : ℕ) then _ else _
      rcases Bool.eq_false_or_eq_true (exchangeAbove (f.toOrderHom i : ℕ)) with hb | hb <;>
        simp only [hb, Bool.false_eq_true, if_false, if_true]
      · refine ⟨max T₁ (-(1 / 20000)), le_max_right _ _,
          fun p ↦ (bT _ p).2.trans (le_max_left _ _), fun p x y hx hx' hy hy' ↦ ?_⟩
        simpa [hb] using hside i x y ((bX i p).1.trans hx) (hx'.trans (bX i p).2)
          ((bY 0 p).1.trans hy) (hy'.trans (bY _ p).2)
      · refine ⟨min T₀ (1 / 20000), min_le_right _ _,
          fun p ↦ (min_le_left _ _).trans (bT _ p).1, fun p x y hx hx' hy hy' ↦ ?_⟩
        simpa [hb] using hside i x y ((bX i p).1.trans hx) (hx'.trans (bX i p).2)
          ((bY 0 p).1.trans hy) (hy'.trans (bY _ p).2)
    · exact hsecond i x y ((bX _ p).1.trans hx.le) (hx'.le.trans (bX _ p).2)
        ((bY i p).1.trans hy) (hy'.trans (bY i p).2) hs
        ⟨(bT _ p).1.trans_lt hl.1, hl.2.trans_le (bT _ p).2⟩
    · rcases hzero with h0 | h0 | h0 | h0 | rfl
      · exact absurd ((bX _ p).1.trans_lt hx) (not_lt.2 h0)
      · exact absurd (hx'.trans_le (bX _ p).2) (not_lt.2 h0)
      · exact absurd ((bY _ p).1.trans_lt hy) (not_lt.2 h0)
      · exact absurd (hy'.trans_le (bY _ p).2) (not_lt.2 h0)
      · obtain ⟨e₁, e₂⟩ := S.time_mix f g k f₁ g₁ k p i
        obtain ⟨-, -, l₁, l₂⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := Bs)
          (σ := ContinuousMap.const PUnit.{1} ε) (hσ := hσ) PUnit.unit 0 0 (k.toOrderHom i)
        rw [show S.timeLo (k.toOrderHom i) p.1 = _ from l₁] at e₁
        rw [show S.timeHi (k.toOrderHom i) p.1 = _ from l₂] at e₂
        exact (lastStrips_bounds (k.toOrderHom i : ℕ)).2.2.1
          ⟨(le_of_eq (by rw [← sub_eq_zero]; ring)).trans (e₁.ge.trans hl.1),
            hl.2.trans (e₂.le.trans (le_of_eq (by ring)))⟩
  exact Sheet.π₀_mk_point_mix yv h PUnit.unit hmk hm h₁ hmk₁ hw

/-- A part at a parameter whose vertices in the middle direction are one vertex repeated is a
degenerate face of the point there. -/
theorem π₀_mk_eq_faceAt_of_const {Bs : Strips}
    {hσ : ∀ p, |ContinuousMap.const PUnit.{1} ε p| ≤ 1} {a e : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌}
    {g : ⦋1⦌ ⟶ ⦋3⦌} {k : ⦋e⦌ ⟶ ⦋1⦌}
    {v : Fin 4} {h : (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} ε) hσ).IsPiece f g k}
    (hv : (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} ε) hσ).IsPiece f
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ v) k)
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    {hmk : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f.toOrderHom i : ℕ)) = mk i}
    (heq : ∀ h' : (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} ε) hσ).IsPiece f
        (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋3⦌ v) k,
      SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) =
        SSet.π₀.mk (Sheet.point yv h' PUnit.unit hmk)) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) = SSet.π₀.mk
      (faceAt (SimplexCategory.σ (0 : Fin 1)) (Sheet.point yv hv PUnit.unit hmk)) := by
  have h' : (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} ε) hσ).IsPiece f
      (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋3⦌ v) k := by
    simpa only [Category.id_comp] using hv.comp (𝟙 _) (SimplexCategory.σ (0 : Fin 1)) (𝟙 _)
  exact (heq h').trans (congrArg SSet.π₀.mk (Sheet.faceAt_point yv hv PUnit.unit hmk _ h').symm)

/-- The outer bounds of the cuts on either side of the middle. -/
theorem cut_end_bounds {v : Fin 4} :
    (ε = 1 ∧ v ≤ 1 → (memberSheet hc B₀ ε hε).cutHi v PUnit.unit ≤ 1 / 1024) ∧
      (ε = -1 ∧ 2 ≤ v → -(1 / 1024) ≤ (memberSheet hc B₀ ε hε).cutLo v PUnit.unit) ∧
      (ε = 1 ∧ 2 ≤ v → 0 ≤ (memberSheet hc B₀ ε hε).cutLo v PUnit.unit) ∧
      (ε = -1 ∧ v ≤ 1 → (memberSheet hc B₀ ε hε).cutHi v PUnit.unit ≤ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨rfl, hv⟩
  · rw [(memberSheet_one hε v 0 0).1.2]
    fin_cases v <;> first | (exact absurd hv (by decide)) | norm_num
  · rw [(memberSheet_neg_one hε v 0 0).1.1]
    fin_cases v <;> first | (exact absurd hv (by decide)) | norm_num
  · rw [(memberSheet_one hε v 0 0).1.1]
    fin_cases v <;> first | (exact absurd hv (by decide)) | norm_num
  · rw [(memberSheet_neg_one hε v 0 0).1.2]
    fin_cases v <;> first | (exact absurd hv (by decide)) | norm_num

/-- Over a cut the values lie beyond both windows of the last time, when for the two middle cuts
the second coordinate is not far below zero or not near it. -/
theorem side_of_cut (h' : ε = 1 ∨ ε = -1) {v : Fin 4} {x y : ℝ} (hy₂ : |y| ≤ 2)
    (hx : (memberSheet hc B₀ ε hε).cutLo v PUnit.unit ≤ x)
    (hx' : x ≤ (memberSheet hc B₀ ε hε).cutHi v PUnit.unit)
    (hside : (v = 1 ∨ v = 2) → (ε = 1 ∧ v = 2 ∨ ε = -1 ∧ v = 1) ∧ -(1 / 16) ≤ y ∨
      (ε = 1 ∧ v = 1 ∨ ε = -1 ∧ v = 2) ∧ 1 / 32 ≤ |y|) :
    if exchangeAbove (v : ℕ) then max (1 / 10000) (-(1 / 20000)) < sheared ε x y
    else sheared ε x y < min (-(1 / 10000)) (1 / 20000) := by
  obtain ⟨hy₀, hy₁⟩ := abs_le.1 hy₂
  rcases h' with rfl | rfl
  · obtain ⟨⟨c₀, c₁⟩, -⟩ := memberSheet_one (hc := hc) (B₀ := B₀) hε v 0 0
    rw [c₀] at hx
    rw [c₁] at hx'
    fin_cases v <;> simp [exchangeAbove] at hx hx' hside ⊢ <;> norm_num at hx hx' hside ⊢
    · have := one_le_sheared_of_le (s := 1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      constructor <;> linarith
    · have hy₃ : 1 / 32 ≤ |y| := hside
      have := sheared_centre_lt (a := x) (abs_le.2 ⟨by linarith, by linarith⟩) hy₃ hy₂
      constructor <;> linarith
    · have := lt_sheared_right (a := x) (b := y) ⟨by linarith, by linarith⟩ (by linarith) hy₁
      constructor <;> linarith
    · have := sheared_le_neg_one_of_le (s := 1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      constructor <;> linarith
  · obtain ⟨⟨c₀, c₁⟩, -⟩ := memberSheet_neg_one (hc := hc) (B₀ := B₀) hε v 0 0
    rw [c₀] at hx
    rw [c₁] at hx'
    fin_cases v <;> simp [exchangeAbove] at hx hx' hside ⊢ <;> norm_num at hx hx' hside ⊢
    · have := one_le_sheared_of_le (s := -1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      constructor <;> linarith
    · have := lt_sheared_right (a := -x) (b := y) ⟨by linarith, by linarith⟩ (by linarith) hy₁
      have := sheared_mirror x y
      constructor <;> linarith
    · have := sheared_centre_lt (a := -x) (abs_le.2 ⟨by linarith, by linarith⟩) hside hy₂
      have := sheared_mirror x y
      constructor <;> linarith
    · have := sheared_le_neg_one_of_le (s := -1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      constructor <;> linarith

variable (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0)

include hB

/-- **Slides over rows where the values and the critical values avoid all windows.** The vertices
of the first direction stay; each cut is usable over the whole slide, the rows stay, or lie over the
middle one, or below it left of the middle cut, and zero is off the span unless the strips of the
last time stay. -/
theorem π₀_mk_point_slide_full (h' : ε = 1 ∨ ε = -1) {a b e : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌}
    {g g₁ : ⦋b⦌ ⟶ ⦋3⦌} {k k₁ : ⦋e⦌ ⟶ ⦋1⦌} (h : (memberSheet hc B₀ ε hε).IsPiece f g k)
    (h₁ : (memberSheet hc B₀ ε hε).IsPiece f g₁ k₁)
    (hcut : ∀ i, (f.toOrderHom i = 1 ∨ f.toOrderHom i = 2) →
      ((ε = 1 ∧ f.toOrderHom i = 2 ∨ ε = -1 ∧ f.toOrderHom i = 1) ∧
        1 ≤ g.toOrderHom 0 ∧ 1 ≤ g₁.toOrderHom 0) ∨
      (ε = 1 ∧ f.toOrderHom i = 1 ∨ ε = -1 ∧ f.toOrderHom i = 2) ∧
        ((g.toOrderHom (Fin.last b) ≤ 1 ∧ g₁.toOrderHom (Fin.last b) ≤ 1) ∨
          2 ≤ g.toOrderHom 0 ∧ 2 ≤ g₁.toOrderHom 0))
    (hcrit : g = g₁ ∨ (2 ≤ g.toOrderHom 0 ∧ 2 ≤ g₁.toOrderHom 0) ∨
      (g.toOrderHom (Fin.last b) ≤ 1 ∧ g₁.toOrderHom (Fin.last b) ≤ 1) ∧
        (ε = 1 ∧ f.toOrderHom (Fin.last a) ≤ 1 ∨ ε = -1 ∧ 2 ≤ f.toOrderHom 0))
    (hzero : k = k₁ ∨ (2 ≤ g.toOrderHom 0 ∧ 2 ≤ g₁.toOrderHom 0) ∨
      (g.toOrderHom (Fin.last b) ≤ 1 ∧ g₁.toOrderHom (Fin.last b) ≤ 1) ∨
        (ε = 1 ∧ 2 ≤ f.toOrderHom 0 ∨ ε = -1 ∧ f.toOrderHom (Fin.last a) ≤ 1))
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f.toOrderHom i : ℕ)) = mk i) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point yv h₁ PUnit.unit hmk) := by
  set S := memberSheet hc B₀ ε hε
  have hrow : ∀ v : Fin 4,
      S.rowLo v PUnit.unit = exchangeRows.lo v ∧ S.rowHi v PUnit.unit = exchangeRows.hi v :=
    fun v ↦ (exchangeSheet_intervals PUnit.unit 0 v 0).2.1
  have htime : ∀ v, -(1 / 10000) ≤ S.timeLo v PUnit.unit ∧ S.timeHi v PUnit.unit ≤ 1 / 10000 :=
    fun v ↦ (isExchange_exchangeSheet exchangeRows_mem _ fun _ ↦ hε).time v PUnit.unit
  -- the signs of the strips of rows
  have hlow : ∀ {v : Fin 4}, v ≤ 1 → exchangeRows.hi v ≤ -(1 / 32) := fun hv ↦
    (exchangeRows_bounds _).2.2.1 (Fin.le_def.1 hv)
  have hhigh : ∀ {v : Fin 4}, 2 ≤ v → 1 / 32 ≤ exchangeRows.lo v := fun hv ↦
    (exchangeRows_bounds _).2.2.2.2.2.1 (Fin.le_def.1 hv)
  have hmid : ∀ {v : Fin 4}, 1 ≤ v → -(1 / 16) ≤ exchangeRows.lo v := fun hv ↦
    (exchangeRows_bounds _).2.2.2.1 (Fin.le_def.1 hv)
  refine π₀_mk_point_slide yv hB exchangeRows_mem h h₁
    (fun i ↦ S.cutLo (f.toOrderHom i) PUnit.unit) (fun i ↦ S.cutHi (f.toOrderHom i) PUnit.unit)
    (fun i ↦ min (exchangeRows.lo (g.toOrderHom i)) (exchangeRows.lo (g₁.toOrderHom i)))
    (fun i ↦ max (exchangeRows.hi (g.toOrderHom i)) (exchangeRows.hi (g₁.toOrderHom i)))
    (-(1 / 10000)) (1 / 10000) (fun i v hv ↦ by rcases hv with rfl | rfl <;> exact ⟨le_rfl, le_rfl⟩)
    (fun i v hv ↦ ?_) (fun _ v _ ↦ htime v) (fun i x y hx hx' hy hy' ↦ ?_)
    (fun i x y hx hx' hy hy' hs ↦ ?_) ?_ (fun _ ↦ rfl) hmk hmk
  · rw [(hrow v).1, (hrow v).2]
    rcases hv with rfl | rfl
    exacts [⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩]
  · have hy₀ : -2 ≤ y := le_trans (le_min (exchangeRows_bounds _).1 (exchangeRows_bounds _).1) hy
    have hy₁ : y ≤ 2 :=
      hy'.trans (max_le (exchangeRows_bounds _).2.1 (exchangeRows_bounds _).2.1)
    have hy₂ : |y| ≤ 2 := abs_le.2 ⟨hy₀, hy₁⟩
    have hc' := hcut i
    generalize f.toOrderHom i = v at hx hx' hc' ⊢
    have hside : (v = 1 ∨ v = 2) → (ε = 1 ∧ v = 2 ∨ ε = -1 ∧ v = 1) ∧ -(1 / 16) ≤ y ∨
        (ε = 1 ∧ v = 1 ∨ ε = -1 ∧ v = 2) ∧ 1 / 32 ≤ |y| := fun hv ↦ by
      rcases hc' hv with ⟨e', e₀, e₁⟩ | ⟨e', ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩⟩
      · exact Or.inl ⟨e', (le_min (hmid e₀) (hmid e₁)).trans hy⟩
      · exact Or.inr ⟨e', le_abs.2 (Or.inr (by linarith [hy'.trans (max_le (hlow e₀) (hlow e₁))]))⟩
      · exact Or.inr ⟨e', le_abs.2 (Or.inl ((le_min (hhigh e₀) (hhigh e₁)).trans hy))⟩
    exact side_of_cut h' hy₂ hx hx' hside
  · have hlo := le_min (exchangeRows_bounds (g.toOrderHom i : ℕ)).1
      (exchangeRows_bounds (g₁.toOrderHom i : ℕ)).1
    rcases hcrit with rfl | ⟨e₀, e₁⟩ | ⟨⟨e₀, e₁⟩, he⟩
    · simp only [min_self, max_self] at hy hy'
      refine fun hl ↦ absurd (abs_le.2 ⟨hl.1.le, hl.2.le⟩) (not_le.2 ?_)
      rcases mem_exchangeRows (y := (g.toOrderHom i : ℕ)) ⟨hy, hy'⟩ with e' | ⟨-, e₁, e₂⟩
      · rcases le_abs.1 e' with e' | e'
        · exact lt_abs_time_outer (by rcases h' with rfl | rfl <;> simp) e' hs
        · exact absurd hs (slope_neg_of_le (by rcases h' with rfl | rfl <;> simp)
            (by linarith)).ne
      · exact lt_abs_time_inner h' e₁ e₂ hs
    · refine fun hl ↦ absurd (abs_le.2 ⟨hl.1.le, hl.2.le⟩) (not_le.2 ?_)
      exact lt_abs_time_upper h' (((le_min (hhigh (e₀.trans
          (g.toOrderHom.monotone (Fin.zero_le i))))
        (hhigh (e₁.trans (g₁.toOrderHom.monotone (Fin.zero_le i)))))).trans hy) hs
    · have hy₁ : y ≤ -(1 / 32) := hy'.trans
        (max_le (hlow ((g.toOrderHom.monotone (Fin.le_last i)).trans e₀))
          (hlow ((g₁.toOrderHom.monotone (Fin.le_last i)).trans e₁)))
      rcases he with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
      · have := hx'.trans (cut_end_bounds.1 ⟨rfl, hv⟩)
        have h2 := time_critical_lt (a := x - 3 / 16 * 1 * y) (b := y) (by linarith) hy₁ hs
        exact fun hl ↦ by
          have := hl.1
          simp only [sheared] at this
          linarith
      · have := (cut_end_bounds.2.1 ⟨rfl, hv⟩).trans hx
        obtain ⟨hs', hv'⟩ := critical_mirror hs
        have h2 := time_critical_lt (b := y) (by linarith) hy₁ hs'
        exact fun hl ↦ by
          have := hl.2
          simp only [sheared] at this
          linarith
  · rcases hzero with hk | ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ | he | he
    · exact Or.inr (Or.inr (Or.inr (Or.inr hk)))
    · exact Or.inr (Or.inr (Or.inl ((le_min (hhigh e₀) (hhigh e₁)).trans' (by norm_num))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((max_le (hlow e₀) (hlow e₁)).trans (by norm_num)))))
    · exact Or.inl (cut_end_bounds.2.2.1 he)
    · exact Or.inr (Or.inl (cut_end_bounds.2.2.2 he))

/-- **The middle row of the member at `1` over the upper strip of the last time** slides to its
upper column. -/
theorem π₀_mk_idle_left (hε : |(1 : ℝ)| ≤ 1)
    {mk : Fin 4 → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv
      (exchangeAbove ((SimplexCategory.Hom.toOrderHom (𝟙 ⦋3⦌)) i : ℕ)) = mk i)
    (h : (memberSheet hc B₀ 1 hε).IsPiece (𝟙 ⦋3⦌) (between (m := 3) 1 2)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    (hv : (memberSheet hc B₀ 1 hε).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) = SSet.π₀.mk
      (faceAt (SimplexCategory.σ (0 : Fin 1)) (Sheet.point yv hv PUnit.unit hmk)) := by
  refine π₀_mk_eq_faceAt_of_const yv hv fun h' ↦ π₀_mk_point_slide yv hB exchangeRows_mem h h'
    ![-(9 / 2), -(1 / 1024), 13 / 32, 7 / 2] ![-(7 / 2), 1 / 1024, 7 / 16, 9 / 2]
    ![-(1 / 16), 1 / 32] ![1 / 16, 1 / 16] (1 / 20000) (1 / 10000) ?_ ?_ ?_ ?_ ?_ ?_
    (fun _ ↦ rfl) hmk hmk
  · intro i v hi
    obtain ⟨⟨e₁, e₂⟩, -⟩ := memberSheet_one (hc := hc) (B₀ := B₀) hε v 0 0
    rw [e₁, e₂]
    fin_cases i <;> fin_cases v <;> first | (exact absurd hi (by decide)) | norm_num
  · intro i v hi
    obtain ⟨-, ⟨e₁, e₂⟩, -⟩ := memberSheet_one (hc := hc) (B₀ := B₀) hε 0 v 0
    rw [e₁, e₂]
    fin_cases i <;> fin_cases v <;> first | (exact absurd hi (by decide)) | norm_num
  · intro i v hi
    obtain ⟨-, -, e₁, e₂⟩ := memberSheet_one (hc := hc) (B₀ := B₀) hε 0 0 v
    rw [e₁, e₂]
    fin_cases i; fin_cases v <;> first | (exact absurd hi (by decide)) | norm_num
  · intro i x y hx hx' hy hy'
    replace hy : -(1 / 16) ≤ y := hy
    replace hy' : y ≤ 1 / 16 := hy'
    have hy₂ : |y| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    fin_cases i <;> simp [exchangeAbove] at hx hx' ⊢ <;> norm_num at hx hx' ⊢
    · have := one_le_sheared_of_le (s := 1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      constructor <;> linarith
    · have := sheared_centre_le (a := x) (b := y) (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      linarith
    · have := lt_sheared_right (a := x) (b := y) ⟨by linarith, by linarith⟩ (by linarith)
        (by linarith)
      constructor <;> linarith
    · have := sheared_le_neg_one_of_le (s := 1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      linarith
  · intro i x y _ _ hy hy' hs hl
    have hb : |y| ≤ 1 / 16 := by
      fin_cases i <;> norm_num at hy hy' <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    simp only [sheared, mul_one] at hl hs
    rcases time_nonpos_or_lt hb hs with e | e <;> linarith [hl.1, hl.2]
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- **The middle row of the member at `-1` over the lower strip of the last time** slides to its
upper column. -/
theorem π₀_mk_idle_right (hε : |(-1 : ℝ)| ≤ 1)
    {mk : Fin 4 → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv
      (exchangeAbove ((SimplexCategory.Hom.toOrderHom (𝟙 ⦋3⦌)) i : ℕ)) = mk i)
    (h : (memberSheet hc B₀ (-1) hε).IsPiece (𝟙 ⦋3⦌) (between (m := 3) 1 2)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (hv : (memberSheet hc B₀ (-1) hε).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) = SSet.π₀.mk
      (faceAt (SimplexCategory.σ (0 : Fin 1)) (Sheet.point yv hv PUnit.unit hmk)) := by
  refine π₀_mk_eq_faceAt_of_const yv hv fun h' ↦ π₀_mk_point_slide yv hB exchangeRows_mem h h'
    ![-(9 / 2), -(7 / 16), -(1 / 1024), 7 / 2] ![-(7 / 2), -(13 / 32), 1 / 1024, 9 / 2]
    ![-(1 / 16), 1 / 32] ![1 / 16, 1 / 16] (-(1 / 10000)) (-(1 / 20000)) ?_ ?_ ?_ ?_ ?_ ?_
    (fun _ ↦ rfl) hmk hmk
  · intro i v hi
    obtain ⟨⟨e₁, e₂⟩, -⟩ := memberSheet_neg_one (hc := hc) (B₀ := B₀) hε v 0 0
    rw [e₁, e₂]
    fin_cases i <;> fin_cases v <;> first | (exact absurd hi (by decide)) | norm_num
  · intro i v hi
    obtain ⟨-, ⟨e₁, e₂⟩, -⟩ := memberSheet_neg_one (hc := hc) (B₀ := B₀) hε 0 v 0
    rw [e₁, e₂]
    fin_cases i <;> fin_cases v <;> first | (exact absurd hi (by decide)) | norm_num
  · intro i v hi
    obtain ⟨-, -, e₁, e₂⟩ := memberSheet_neg_one (hc := hc) (B₀ := B₀) hε 0 0 v
    rw [e₁, e₂]
    fin_cases i; fin_cases v <;> first | (exact absurd hi (by decide)) | norm_num
  · intro i x y hx hx' hy hy'
    replace hy : -(1 / 16) ≤ y := hy
    replace hy' : y ≤ 1 / 16 := hy'
    have hy₂ : |y| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    fin_cases i <;> simp [exchangeAbove] at hx hx' ⊢ <;> norm_num at hx hx' ⊢
    · have := one_le_sheared_of_le (s := -1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      linarith
    · have := lt_sheared_right (a := -x) (b := y) ⟨by linarith, by linarith⟩ (by linarith)
        (by linarith)
      have := sheared_mirror x y
      constructor <;> linarith
    · have := sheared_centre_le (a := -x) (b := y) (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      have := sheared_mirror x y
      linarith
    · have := sheared_le_neg_one_of_le (s := -1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      constructor <;> linarith
  · intro i x y _ _ hy hy' hs hl
    have hb : |y| ≤ 1 / 16 := by
      fin_cases i <;> norm_num at hy hy' <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨hs', hv'⟩ := critical_mirror hs
    simp only [sheared] at hl
    rcases time_nonpos_or_lt hb hs' with e | e <;> linarith [hl.1, hl.2]
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- **Over the lowest row the cut at the origin of the member at `1` slides to the right end.** -/
theorem π₀_mk_start_left (hε : |(1 : ℝ)| ≤ 1) {a e : ℕ} {f f₁ : ⦋a⦌ ⟶ ⦋3⦌} {k : ⦋e⦌ ⟶ ⦋1⦌}
    (hf : ∀ i, f.toOrderHom i = f₁.toOrderHom i ∨ f.toOrderHom i = 1 ∧ f₁.toOrderHom i = 3)
    (hf' : ∀ i, f.toOrderHom i = 0 ∨ f.toOrderHom i = 1 ∨ f.toOrderHom i = 3)
    (h : (memberSheet hc B₀ 1 hε).IsPiece f (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) k)
    (h₁ : (memberSheet hc B₀ 1 hε).IsPiece f₁ (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) k)
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f.toOrderHom i : ℕ)) = mk i)
    (hmk₁ : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f₁.toOrderHom i : ℕ)) = mk i) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point yv h₁ PUnit.unit hmk₁) := by
  refine π₀_mk_point_slide yv hB exchangeRows_mem h h₁
    (fun i ↦ if f.toOrderHom i = 0 then -(9 / 2) else -(1 / 1024))
    (fun i ↦ if f.toOrderHom i = 0 then -(7 / 2) else 9 / 2) (fun _ ↦ -2) (fun _ ↦ -1)
    (-(1 / 10000)) (1 / 10000) (fun i v hi ↦ ?_) (fun i v hi ↦ ?_)
    (fun i v _ ↦ (isExchange_exchangeSheet exchangeRows_mem _ fun _ ↦ hε).time v PUnit.unit)
    (fun i x y hx hx' hy hy' ↦ ?_) (fun i x y _ _ _ hy' hs ↦ ?_)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun i ↦ ?_) hmk hmk₁
  · obtain ⟨⟨e₁, e₂⟩, -⟩ := memberSheet_one (hc := hc) (B₀ := B₀) hε v 0 0
    rw [e₁, e₂]
    have h0 := hf i
    have h0' := hf' i
    generalize f.toOrderHom i = u at hi h0 h0' ⊢
    generalize f₁.toOrderHom i = u₁ at hi h0
    rcases h0 with rfl | ⟨rfl, rfl⟩ <;> rcases hi with rfl | rfl <;>
      (try rcases h0' with rfl | rfl | rfl) <;> simp [Fin.ext_iff] <;> norm_num
  · obtain ⟨-, ⟨e₁, e₂⟩, -⟩ := memberSheet_one (hc := hc) (B₀ := B₀) hε 0 v 0
    rw [e₁, e₂]
    rcases hi with rfl | rfl <;> norm_num [SimplexCategory.const]
  · have hy₂ : |y| ≤ 2 := abs_le.2 ⟨hy, hy'.trans (by norm_num)⟩
    rcases hf' i with e' | e' | e' <;> rw [e'] at hx hx' ⊢ <;>
      simp [exchangeAbove] at hx hx' ⊢ <;> norm_num at hx hx' ⊢
    · have := one_le_sheared_of_le (s := 1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      constructor <;> linarith
    all_goals
      have := sheared_low_lt (a := x) (b := y) (by linarith) hy'
      constructor <;> linarith
  · exact fun _ ↦ absurd hs (slope_neg_of_le (by simp) hy').ne
  · rcases hf i with e' | ⟨e', e''⟩
    · rw [e']
    · rw [e', e'']
      rfl

/-- **Over the lowest row the cut at the origin of the member at `-1` slides to the left end.** -/
theorem π₀_mk_start_right (hε : |(-1 : ℝ)| ≤ 1) {a e : ℕ} {f f₁ : ⦋a⦌ ⟶ ⦋3⦌} {k : ⦋e⦌ ⟶ ⦋1⦌}
    (hf : ∀ i, f.toOrderHom i = f₁.toOrderHom i ∨ f.toOrderHom i = 2 ∧ f₁.toOrderHom i = 0)
    (hf' : ∀ i, f.toOrderHom i = 3 ∨ f.toOrderHom i = 2 ∨ f.toOrderHom i = 0)
    (h : (memberSheet hc B₀ (-1) hε).IsPiece f (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) k)
    (h₁ : (memberSheet hc B₀ (-1) hε).IsPiece f₁ (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) k)
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f.toOrderHom i : ℕ)) = mk i)
    (hmk₁ : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f₁.toOrderHom i : ℕ)) = mk i) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point yv h₁ PUnit.unit hmk₁) := by
  refine π₀_mk_point_slide yv hB exchangeRows_mem h h₁
    (fun i ↦ if f.toOrderHom i = 3 then 7 / 2 else -(9 / 2))
    (fun i ↦ if f.toOrderHom i = 3 then 9 / 2 else 1 / 1024) (fun _ ↦ -2) (fun _ ↦ -1)
    (-(1 / 10000)) (1 / 10000) (fun i v hi ↦ ?_) (fun i v hi ↦ ?_)
    (fun i v _ ↦ (isExchange_exchangeSheet exchangeRows_mem _ fun _ ↦ hε).time v PUnit.unit)
    (fun i x y hx hx' hy hy' ↦ ?_) (fun i x y _ _ _ hy' hs ↦ ?_)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun i ↦ ?_) hmk hmk₁
  · obtain ⟨⟨e₁, e₂⟩, -⟩ := memberSheet_neg_one (hc := hc) (B₀ := B₀) hε v 0 0
    rw [e₁, e₂]
    have h0 := hf i
    have h0' := hf' i
    generalize f.toOrderHom i = u at hi h0 h0' ⊢
    generalize f₁.toOrderHom i = u₁ at hi h0
    rcases h0 with rfl | ⟨rfl, rfl⟩ <;> rcases hi with rfl | rfl <;>
      (try rcases h0' with rfl | rfl | rfl) <;> simp [Fin.ext_iff] <;> norm_num
  · obtain ⟨-, ⟨e₁, e₂⟩, -⟩ := memberSheet_neg_one (hc := hc) (B₀ := B₀) hε 0 v 0
    rw [e₁, e₂]
    rcases hi with rfl | rfl <;> norm_num [SimplexCategory.const]
  · have hy₂ : |y| ≤ 2 := abs_le.2 ⟨hy, hy'.trans (by norm_num)⟩
    rcases hf' i with e' | e' | e' <;> rw [e'] at hx hx' ⊢ <;>
      simp [exchangeAbove] at hx hx' ⊢ <;> norm_num at hx hx' ⊢
    · have := sheared_le_neg_one_of_le (s := -1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      constructor <;> linarith
    all_goals
      have := sheared_low_lt (a := -x) (b := y) (by linarith) hy'
      have := sheared_mirror x y
      constructor <;> linarith
  · exact fun _ ↦ absurd hs (slope_neg_of_le (by simp) hy').ne
  · rcases hf i with e' | ⟨e', e''⟩
    · rw [e']
    · rw [e', e'']
      rfl

end CobordismGeneral.Exchange
