import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.CutRows
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.SheetPaths
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.StandardRows
import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeTriples

/-!
# The middle cut of the rows of the member at one

The rows cut at zero, over the left end, the middle cut and the right end at the parameter `1`,
give a triangle on the source of the handle, and over the two ends a triangle of the curves.  The
vertex at zero of the first is in the component of the pair of an empty word and the letter from
above to below: its cut slides to the left end, and between the ends the row at zero slides at
the parameter zero, where no critical value crosses the window, to the lowest row.  So the edge of
the second triangle between its ends is idle, and so is the lower edge of the first beside the
middle cut, whose rows slide on one another right of that cut.

## Main definitions

* `CobordismGeneral.Exchange.cutTriangle`, `cutCurve`: the two triangles.

## Main results

* `CobordismGeneral.Exchange.cutTriangle_outer`, `π₀_mk_cutTriangle_middle`,
  `exists_cutTriangle_snd_idle`: the triangle on the source of the handle.
* `CobordismGeneral.Exchange.cutCurve_first`, `cutCurve_last`, `exists_cutCurve_idle`: the curves.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge
open CobordismLow CobordismGeneral.Generation
open CobordismGeneral.Sites.ExchangePlane
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (lastThree)

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c : ℕ} {hc : c ≤ j + 1} {B₀ : FramingSpace (c + 2) (j + 3)}

section Parts

variable {P : Type} [TopologicalSpace P] {σ : C(P, ℝ)} {hσ : ∀ p, |σ p| ≤ 1} {Bs : Strips}

/-- The parameters from zero to one are allowed. -/
theorem abs_coe_le_one (t : unitInterval) : |(t : ℝ)| ≤ 1 :=
  abs_le.2 ⟨by linarith [t.2.1], t.2.2⟩

/-- The strips cut at zero lie within two of zero. -/
theorem cutRows_mem (y : ℕ) : -2 ≤ cutRows.lo y ∧ cutRows.hi y ≤ 2 :=
  ⟨(cutRows_bounds y).1, (cutRows_bounds y).2.1.trans (by norm_num)⟩

/-- The two ends of the first direction do not move. -/
theorem exchangeSheet_end (p : P) :
    ((exchangeSheet hc B₀ Bs σ hσ).cutLo 0 p = -(9 / 2) ∧
      (exchangeSheet hc B₀ Bs σ hσ).cutHi 0 p = -(7 / 2)) ∧
    (exchangeSheet hc B₀ Bs σ hσ).cutLo 3 p = 7 / 2 ∧
      (exchangeSheet hc B₀ Bs σ hσ).cutHi 3 p = 9 / 2 := by
  obtain ⟨⟨a₁, a₂⟩, -⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := Bs) (hσ := hσ) p
    0 0 0
  obtain ⟨⟨b₁, b₂⟩, -⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := Bs) (hσ := hσ) p
    3 0 0
  rw [a₁, a₂, b₁, b₂]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [leftCuts, rightCuts, Strips.four] <;> ring

/-- At the parameter one the middle cut is right of the origin. -/
theorem exchangeSheet_middle {p : P} (hp : σ p = 1) :
    (exchangeSheet hc B₀ Bs σ hσ).cutLo 2 p = 13 / 32 ∧
      (exchangeSheet hc B₀ Bs σ hσ).cutHi 2 p = 7 / 16 := by
  obtain ⟨⟨a₁, a₂⟩, -⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := Bs) (hσ := hσ) p
    2 0 0
  rw [a₁, a₂, hp]
  norm_num [rightCuts, Strips.four]

/-- The sign over an end is that of its object. -/
theorem sheared_sign_end {v : Fin 4} (hv : v = 0 ∨ v = 3) {p : P} {x y : ℝ}
    (hx : (exchangeSheet hc B₀ Bs σ hσ).cutLo v p ≤ x)
    (hx' : x ≤ (exchangeSheet hc B₀ Bs σ hσ).cutHi v p) (hy : |y| ≤ 2) :
    if exchangeAbove (v : ℕ) then max (-(1 / 20000)) (-(1 / 20000)) < sheared (σ p) x y
    else sheared (σ p) x y < min (-(1 / 10000)) (1 / 20000) := by
  obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := exchangeSheet_end (hc := hc) (B₀ := B₀) (Bs := Bs) (hσ := hσ) p
  rcases hv with rfl | rfl
  · have := one_le_sheared_of_le (hσ p) hy (hx'.trans a₂.le)
    simp [exchangeAbove]
    linarith
  · have := sheared_le_neg_one_of_le (hσ p) hy (b₁.ge.trans hx)
    simp [exchangeAbove]
    constructor <;> linarith

variable [T2Space P] (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0)

include hB

/-- **Parts at one over rows cut at zero**, over the ends, or over the middle cut and the rows
above the lowest, are admissible at the lower strip of the last time. -/
theorem isPiece_cut_one {a b : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌} {g : ⦋b⦌ ⟶ ⦋3⦌} (hp : ∀ p, σ p = 1)
    (hf : ∀ i, (f.toOrderHom i = 0 ∨ f.toOrderHom i = 3) ∨
      f.toOrderHom i = 2 ∧ 1 ≤ (g.toOrderHom 0 : ℕ)) :
    (exchangeSheet hc B₀ cutRows σ hσ).IsPiece f g (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
  refine isPiece_of_signs hB cutRows_mem (-(1 / 10000)) (-(1 / 20000))
    (fun u ↦ by simp [lastStrips, Strips.two]) (fun i p x y hx hx' hy hy' ↦ ?_)
    fun w p x y _ _ hy hy' hs hl ↦ ?_
  · have hy₂ : |y| ≤ 2 :=
      abs_le.2 ⟨(cutRows_mem _).1.trans hy, hy'.trans (cutRows_mem _).2⟩
    rcases hf i with h | ⟨h, hg⟩
    · exact sheared_sign_end h hx hx' hy₂
    · rw [h] at hx hx' ⊢
      rw [hp] at ⊢
      rw [(exchangeSheet_middle (hp p)).1] at hx
      rw [(exchangeSheet_middle (hp p)).2] at hx'
      have := lt_sheared_right (a := x) (b := y) ⟨hx, hx'⟩
        (by linarith [((cutRows_bounds _).2.2.2.2.1 hg).trans hy]) (abs_le.1 hy₂).2
      simp [exchangeAbove]
      linarith
  · rw [hp] at hs hl
    rcases time_cutRow ⟨hy, hy'⟩ hs with e | e
    · exact absurd hl.2 (not_lt.2 e.le)
    · exact absurd hl.1 (not_lt.2 e.le)

/-- **Parts between the ends over the lowest row and the row at zero** are admissible at the
lower strip of the last time at all parameters from zero to one. -/
theorem isPiece_cut_path {a b : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌} {g : ⦋b⦌ ⟶ ⦋3⦌} (hp : ∀ p, 0 ≤ σ p)
    (hf : ∀ i, f.toOrderHom i = 0 ∨ f.toOrderHom i = 3)
    (hg : ∀ w, g.toOrderHom w = 0 ∨ g.toOrderHom w = 2) :
    (exchangeSheet hc B₀ cutRows σ hσ).IsPiece f g (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
  refine isPiece_of_signs hB cutRows_mem (-(1 / 10000)) (-(1 / 20000))
    (fun u ↦ by simp [lastStrips, Strips.two]) (fun i p x y hx hx' hy hy' ↦ ?_)
    fun w p x y _ _ hy hy' hs hl ↦ ?_
  · exact sheared_sign_end (hf i) hx hx'
      (abs_le.2 ⟨(cutRows_mem _).1.trans hy, hy'.trans (cutRows_mem _).2⟩)
  · rcases hg w with h | h <;> rw [h] at hy hy'
    · exact (slope_neg_of_le (hσ p) (hy'.trans ((cutRows_bounds _).2.2.1 rfl))).ne hs
    · exact absurd hl.2 (not_lt.2 (lt_time_middle_critical (hp p)
        (hy'.trans ((cutRows_bounds _).2.2.2.1 le_rfl))
        (Or.inr (((cutRows_bounds _).2.2.2.2.2 le_rfl).trans hy)) hs).le)

end Parts

variable (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0)

include hB

variable {Z : Local.Diagram (j + 3)}
  (yv : (criticalSub (n := j + 2) (CriticalData.IsInFiltration (c + 2))).toDiagram ⟶ Z)

/-- **Over the row at zero the middle cut slides to the left end.** -/
theorem π₀_mk_middle_slide {a : ℕ} {f f₁ : ⦋a⦌ ⟶ ⦋3⦌}
    (hf : ∀ i, (f.toOrderHom i = 0 ∨ f.toOrderHom i = 2 ∨ f.toOrderHom i = 3) ∧
      (f₁.toOrderHom i = f.toOrderHom i ∨ f.toOrderHom i = 2 ∧ f₁.toOrderHom i = 0))
    (h : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (1 : ℝ))
      fun _ ↦ abs_one_le).IsPiece f (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (h₁ : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (1 : ℝ))
      fun _ ↦ abs_one_le).IsPiece f₁ (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f.toOrderHom i : ℕ)) = mk i)
    (hmk₁ : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f₁.toOrderHom i : ℕ)) = mk i) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point yv h₁ PUnit.unit hmk₁) := by
  refine π₀_mk_point_slide yv hB cutRows_mem h h₁
    (fun i ↦ if f.toOrderHom i = 3 then 7 / 2 else -(9 / 2))
    (fun i ↦ if f.toOrderHom i = 3 then 9 / 2 else 7 / 16) (fun _ ↦ -(1 / 512)) (fun _ ↦ 1 / 512)
    (-(1 / 10000)) (-(1 / 20000)) (fun i v hi ↦ ?_) (fun i v hi ↦ ?_) (fun i v hi ↦ ?_)
    (fun i x y hx hx' hy hy' ↦ ?_) (fun i x y _ _ hy hy' hs hl ↦ ?_)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun i ↦ ?_) hmk hmk₁
  · obtain ⟨⟨c₁, c₂⟩, -⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := cutRows)
      (σ := ContinuousMap.const PUnit.{1} (1 : ℝ)) (hσ := fun _ ↦ abs_one_le) PUnit.unit v 0 0
    rw [c₁, c₂]
    obtain ⟨h0, h1⟩ := hf i
    generalize f.toOrderHom i = u at hi h0 h1 ⊢
    generalize f₁.toOrderHom i = u₁ at hi h1
    rcases h1 with rfl | ⟨rfl, rfl⟩ <;> rcases hi with rfl | rfl <;>
      (try rcases h0 with rfl | rfl | rfl) <;>
      norm_num [Fin.ext_iff, rightCuts, Strips.four]
  · obtain ⟨-, ⟨r₁, r₂⟩, -⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := cutRows)
      (σ := ContinuousMap.const PUnit.{1} (1 : ℝ)) (hσ := fun _ ↦ abs_one_le) PUnit.unit 0 v 0
    rw [r₁, r₂]
    rcases hi with rfl | rfl <;> norm_num [SimplexCategory.const, cutRows, Strips.four]
  · obtain ⟨-, -, t₁, t₂⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := cutRows)
      (σ := ContinuousMap.const PUnit.{1} (1 : ℝ)) (hσ := fun _ ↦ abs_one_le) PUnit.unit 0 0 v
    rw [t₁, t₂]
    rcases hi with rfl | rfl <;> norm_num [SimplexCategory.const, lastStrips, Strips.two]
  · have hb : |y| ≤ 1 / 512 := abs_le.2 ⟨hy, hy'⟩
    have hy₂ : |y| ≤ 2 := hb.trans (by norm_num)
    rcases (hf i).1 with e | e | e <;> rw [e] at hx hx' ⊢ <;>
      simp [exchangeAbove] at hx hx' ⊢ <;> norm_num at hx hx' ⊢
    · have := lt_sheared_middle (a := x) (b := y) (by linarith) hb
      linarith
    · have := lt_sheared_middle (a := x) (b := y) (by linarith) hb
      linarith
    · have := sheared_le_neg_one_of_le (s := 1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      constructor <;> linarith
  · exact absurd hl.2 (not_lt.2 (lt_time_middle_critical zero_le_one hy' (Or.inr hy) hs).le)
  · rcases (hf i).2 with e | ⟨e, e'⟩
    · rw [e]
    · rw [e, e']
      rfl

/-- **At the parameter zero the rows below zero slide on one another between the ends.** -/
theorem π₀_mk_zero_slide {a b : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌} {g g₁ : ⦋b⦌ ⟶ ⦋3⦌}
    (hf : ∀ i, f.toOrderHom i = 0 ∨ f.toOrderHom i = 3)
    (hg : ∀ w, g.toOrderHom w ≤ 2 ∧ g₁.toOrderHom w ≤ 2) {h₀ : |(0 : ℝ)| ≤ 1}
    (h : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (0 : ℝ))
      fun _ ↦ h₀).IsPiece f g (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (h₁ : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (0 : ℝ))
      fun _ ↦ h₀).IsPiece f g₁ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f.toOrderHom i : ℕ)) = mk i) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point yv h₁ PUnit.unit hmk) := by
  set S := exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (0 : ℝ)) fun _ ↦ h₀
  refine π₀_mk_point_slide yv hB cutRows_mem h h₁
    (fun i ↦ S.cutLo (f.toOrderHom i) PUnit.unit) (fun i ↦ S.cutHi (f.toOrderHom i) PUnit.unit)
    (fun _ ↦ -2) (fun _ ↦ 1 / 512) (-(1 / 10000)) (-(1 / 20000))
    (fun i v hi ↦ by rcases hi with rfl | rfl <;> exact ⟨le_rfl, le_rfl⟩) (fun i v hi ↦ ?_)
    (fun i v hi ↦ ?_)
    (fun i x y hx hx' hy hy' ↦ sheared_sign_end (Bs := cutRows) (p := PUnit.unit)
      (σ := ContinuousMap.const PUnit.{1} (0 : ℝ)) (hσ := fun _ ↦ h₀) (hf i) hx hx'
      (abs_le.2 ⟨hy, hy'.trans (by norm_num)⟩))
    (fun i x y _ _ _ hy' hs hl ↦ ?_)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ ↦ rfl) hmk hmk
  · obtain ⟨-, ⟨r₁, r₂⟩, -⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := cutRows)
      (σ := ContinuousMap.const PUnit.{1} (0 : ℝ)) (hσ := fun _ ↦ h₀) PUnit.unit 0 v 0
    refine ⟨(cutRows_mem v).1.trans r₁.ge, r₂.le.trans ((cutRows_bounds v).2.2.2.1 ?_)⟩
    rcases hi with rfl | rfl
    exacts [Fin.le_def.1 (hg i).1, Fin.le_def.1 (hg i).2]
  · obtain ⟨-, -, t₁, t₂⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := cutRows)
      (σ := ContinuousMap.const PUnit.{1} (0 : ℝ)) (hσ := fun _ ↦ h₀) PUnit.unit 0 0 v
    refine ⟨le_trans ?_ t₁.ge, t₂.le.trans ?_⟩ <;> rcases hi with rfl | rfl <;>
      norm_num [SimplexCategory.const, lastStrips, Strips.two]
  · exact absurd hl.2 (not_lt.2 (lt_time_middle_critical le_rfl hy' (Or.inl rfl) hs).le)

/-- **Between the ends the parameter moves from one to zero** over the lowest row and the row at
zero. -/
theorem π₀_mk_point_to_zero {a b : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌} {g : ⦋b⦌ ⟶ ⦋3⦌}
    (hf : ∀ i, f.toOrderHom i = 0 ∨ f.toOrderHom i = 3)
    (hg : ∀ w, g.toOrderHom w = 0 ∨ g.toOrderHom w = 2) {h₀ : |(0 : ℝ)| ≤ 1}
    (h : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (1 : ℝ))
      fun _ ↦ abs_one_le).IsPiece f g (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (h' : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (0 : ℝ))
      fun _ ↦ h₀).IsPiece f g (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f.toOrderHom i : ℕ)) = mk i) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point yv h' PUnit.unit hmk) :=
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  (π₀_mk_point_path yv (σ := ⟨Subtype.val, continuous_subtype_val⟩) (hσ := abs_coe_le_one)
    (ContinuousMap.id unitInterval) rfl rfl (isPiece_cut_path hB (fun t ↦ t.2.1) hf hg)
    h' h hmk).symm

/-- The triangle on the source of the handle is admissible. -/
theorem isPiece_cutTriangle :
    (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (1 : ℝ))
      fun _ ↦ abs_one_le).IsPiece (SimplexCategory.δ (1 : Fin 4))
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
  isPiece_cut_one hB (fun _ ↦ rfl) fun i ↦ by
    fin_cases i
    exacts [Or.inl (Or.inl rfl), Or.inr ⟨rfl, le_rfl⟩, Or.inl (Or.inr rfl)]

/-- The triangle of the curves is admissible. -/
theorem isPiece_cutCurve :
    (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (1 : ℝ))
      fun _ ↦ abs_one_le).IsPiece (between (m := 3) 0 3)
      (SimplexCategory.mkOfLeComp (n := 3) 0 1 2 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
  isPiece_cut_one hB (fun _ ↦ rfl) fun i ↦ Or.inl (by fin_cases i; exacts [Or.inl rfl, Or.inr rfl])

variable (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj (lastThree j ⋙ Z)))

/-- **The triangle on the source of the handle.** -/
def cutTriangle : levelPoint ((tripleFibres (lastThree j ⋙ Z)).obj
    (markPair hZ (exchangeMark hc B₀ yv) true true false).shape) 2 :=
  Sheet.point yv (isPiece_cutTriangle hB) PUnit.unit fun i ↦ by fin_cases i <;> rfl

/-- **The triangle of the curves.** -/
def cutCurve : levelPoint ((tripleFibres (lastThree j ⋙ Z)).obj
    (edgeShape (exchangeMark hc B₀ yv true) (exchangeMark hc B₀ yv false))) 2 :=
  Sheet.point yv (isPiece_cutCurve hB) PUnit.unit fun i ↦ by fin_cases i <;> rfl

variable (T : WordPoints (diagramTriple (lastThree j ⋙ Z)) (exchangeMark hc B₀ yv))

/-- **The outer edge of the triangle is the source of the handle.** -/
theorem cutTriangle_outer :
    edgeOf _ (cutTriangle hB yv hZ) 0 2 =
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (standardRows hB (hZ := hZ) T).handle := by
  have h := isPiece_cutTriangle (hc := hc) (j := j) hB
  have h₁ := (isPiece_member_middle_left (hc := hc) (j := j) hB abs_one_le).1
  refine (Sheet.faceAt_point yv h _ _ _ (h.of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
    (Category.id_comp _))).trans ?_
  refine Eq.trans ?_ (Sheet.rowAt_point yv h₁ _ _ _ (h₁.of_comp (𝟙 _) (𝟙 _) _
    (Category.id_comp _) (Category.id_comp _) rfl)).symm
  exact point_exchangeSheet_eq yv _ _ (ContinuousMap.id _) PUnit.unit (fun _ ↦ rfl)
    (fun i ↦ by fin_cases i <;> norm_num [exchangeRows, cutRows, Strips.four] <;> exact ⟨rfl, rfl⟩)
    _

/-- **The vertex at zero is an empty word and the letter from above to below.** -/
theorem π₀_mk_cutTriangle_middle (hT : HasExchangeLetters hB yv hZ T) :
    SSet.π₀.mk (columnAt 1 (cutTriangle hB yv hZ)) =
      SSet.π₀.mk (rowAt (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
        ((exchangeWords hZ T).pair (IsAlternating.zero true) isAlternating_true_false
          rfl).pair.mark) := by
  have h := isPiece_cutTriangle (hc := hc) (j := j) hB
  have h₁ : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (1 : ℝ))
      fun _ ↦ abs_one_le).IsPiece (SimplexCategory.δ (1 : Fin 4))
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    h.of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (𝟙 _) (Category.id_comp _) (by decide)
      (Category.id_comp _)
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  simp only [rowAt, op_id, CategoryTheory.Functor.map_id]
  refine (congrArg SSet.π₀.mk ((Sheet.faceAt_point yv h _ _ _ (h.of_comp (𝟙 _) _ (𝟙 _)
    (Category.id_comp _) rfl (Category.id_comp _))).trans
      (Sheet.point_congr yv _ _ _ h₁ rfl (by decide) rfl
        (fun i ↦ by fin_cases i <;> rfl)))).trans ?_
  refine ((exchangeWords hZ T).pair (IsAlternating.zero true) isAlternating_true_false
    rfl).π₀_mk_eq_of_parts ?_ ?_
  · refine (congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₁ _ _ _
      (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _))
      (fun i ↦ by fin_cases i <;> rfl))).trans ?_
    have h₂ : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (1 : ℝ))
        fun _ ↦ abs_one_le).IsPiece (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0)
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
      isPiece_cut_one hB (fun _ ↦ rfl) fun _ ↦ Or.inl (Or.inl rfl)
    have h₃ := h₂.of_comp (ChainShape.Hom.index
      (degenerateShape (exchangeMark hc B₀ yv true))) (𝟙 _) (𝟙 _) rfl (Category.id_comp _)
      (Category.id_comp _)
    refine (π₀_mk_middle_slide hB yv
      (fun i ↦ by fin_cases i; exacts [⟨Or.inl rfl, Or.inl rfl⟩, ⟨Or.inr (Or.inl rfl),
        Or.inr ⟨rfl, rfl⟩⟩])
      _ h₃ _ (fun i ↦ by fin_cases i <;> rfl)).trans ?_
    refine (congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₂ _ (fun i ↦ by fin_cases i; rfl)
      (degenerateShape (exchangeMark hc B₀ yv true)) h₃ _).symm).trans ?_
    exact π₀_mk_degenerate_eq_empty hZ T true _
  · refine (congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₁ _ _ _
      (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _))
      (fun i ↦ by fin_cases i <;> rfl))).trans ?_
    refine Eq.trans ?_ (hT isAlternating_false_true isAlternating_true_false).2.symm
    have hf : ∀ i, (between (m := 3) 0 3).toOrderHom i = 0 ∨
        (between (m := 3) 0 3).toOrderHom i = 3 := by decide
    have h₀ : |(0 : ℝ)| ≤ 1 := by simp
    have q₂ : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (1 : ℝ))
        fun _ ↦ abs_one_le).IsPiece (between (m := 3) 0 3)
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
      isPiece_cut_one hB (fun _ ↦ rfl) fun i ↦ Or.inl (hf i)
    have q₀ : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (1 : ℝ))
        fun _ ↦ abs_one_le).IsPiece (between (m := 3) 0 3)
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
      isPiece_cut_one hB (fun _ ↦ rfl) fun i ↦ Or.inl (hf i)
    have z₂ : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (0 : ℝ))
        fun _ ↦ h₀).IsPiece (between (m := 3) 0 3)
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
      isPiece_cut_path hB (fun _ ↦ le_rfl) hf fun _ ↦ Or.inr rfl
    have z₀ : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (0 : ℝ))
        fun _ ↦ h₀).IsPiece (between (m := 3) 0 3)
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
      isPiece_cut_path hB (fun _ ↦ le_rfl) hf fun _ ↦ Or.inl rfl
    refine (π₀_mk_middle_slide hB yv
      (fun i ↦ by fin_cases i; exacts [⟨Or.inr (Or.inl rfl), Or.inr ⟨rfl, rfl⟩⟩,
        ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩])
      _ q₂ _ (fun i ↦ by fin_cases i <;> rfl)).trans ?_
    refine (π₀_mk_point_to_zero hB yv hf (fun _ ↦ Or.inr rfl) q₂ z₂ _).trans ?_
    refine (π₀_mk_zero_slide hB yv hf (fun _ ↦ ⟨le_rfl, Fin.zero_le _⟩) z₂ z₀ _).trans ?_
    refine (π₀_mk_point_to_zero hB yv hf (fun _ ↦ Or.inl rfl) q₀ z₀ _).symm.trans ?_
    exact congrArg SSet.π₀.mk (point_exchangeSheet_eq yv q₀ (isPiece_letterLeft hB)
      (ContinuousMap.id _) PUnit.unit (fun _ ↦ rfl) (fun i ↦ ⟨rfl, rfl⟩) _)

/-- **The lower edge of the triangle beside the middle cut is idle.** -/
theorem exists_cutTriangle_snd_idle :
    ∃ a₁, SSet.π₀.mk (imageAt ((tripleFibres (lastThree j ⋙ Z)).map
        (markPair hZ (exchangeMark hc B₀ yv) true true false).sndMap)
        (edgeOf _ (cutTriangle hB yv hZ) 0 1)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₁) := by
  have h := isPiece_cutTriangle (hc := hc) (j := j) hB
  have h₁ : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (1 : ℝ))
      fun _ ↦ abs_one_le).IsPiece (between (m := 3) 2 3) (between (m := 3) 1 2)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    h.of_comp (between (m := 2) 1 2) (between (m := 2) 0 1) (𝟙 _) (by decide) (by decide)
      (Category.id_comp _)
  have hv := h₁.of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (Category.id_comp _)
    (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 1 by decide) (Category.id_comp _)
  refine ⟨Sheet.point yv hv PUnit.unit fun i ↦ by fin_cases i <;> rfl, ?_⟩
  have e₀ := h.of_comp (𝟙 _) (between (m := 2) 0 1) (𝟙 _) (Category.id_comp _) rfl
    (Category.id_comp _)
  refine (congrArg SSet.π₀.mk ((congrArg (imageAt _) (Sheet.faceAt_point yv h _ _ _ e₀)).trans
    ((Sheet.imageAt_point yv e₀ _ _ _ (e₀.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _)
      (Category.id_comp _)) (fun i ↦ by fin_cases i <;> rfl)).trans
      (Sheet.point_congr yv _ _ _ h₁ (by ext i; fin_cases i <;> rfl) (by decide) rfl
        (fun i ↦ by fin_cases i <;> rfl))))).trans ?_
  refine π₀_mk_eq_faceAt_of_const yv hv fun h' ↦ π₀_mk_point_slide yv hB cutRows_mem h₁ h'
    ![13 / 32, 7 / 2] ![7 / 16, 9 / 2] (fun _ ↦ -(1 / 16)) (fun _ ↦ 1 / 512)
    (-(1 / 10000)) (-(1 / 20000)) ?_ ?_ ?_ ?_ ?_
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ ↦ rfl) _ _
  · intro i v hi
    obtain ⟨⟨c₁, c₂⟩, -⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := cutRows)
      (σ := ContinuousMap.const PUnit.{1} (1 : ℝ)) (hσ := fun _ ↦ abs_one_le) PUnit.unit v 0 0
    rw [c₁, c₂]
    fin_cases i <;> fin_cases v <;>
      first | (exact absurd hi (by decide)) | norm_num [rightCuts, Strips.four]
  · intro i v hi
    obtain ⟨-, ⟨r₁, r₂⟩, -⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := cutRows)
      (σ := ContinuousMap.const PUnit.{1} (1 : ℝ)) (hσ := fun _ ↦ abs_one_le) PUnit.unit 0 v 0
    rw [r₁, r₂]
    fin_cases i <;> fin_cases v <;>
      first | (exact absurd hi (by decide)) | norm_num [cutRows, Strips.four]
  · intro i v hi
    obtain ⟨-, -, t₁, t₂⟩ := exchangeSheet_intervals (hc := hc) (B₀ := B₀) (Bs := cutRows)
      (σ := ContinuousMap.const PUnit.{1} (1 : ℝ)) (hσ := fun _ ↦ abs_one_le) PUnit.unit 0 0 v
    rw [t₁, t₂]
    rcases hi with rfl | rfl <;> norm_num [SimplexCategory.const, lastStrips, Strips.two]
  · intro i x y hx hx' hy hy'
    replace hy : -(1 / 16) ≤ y := hy
    replace hy' : y ≤ 1 / 512 := hy'
    have hy₂ : |y| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    fin_cases i <;> simp [exchangeAbove, (show (between (m := 3) 2 3).toOrderHom 0 = 2 from rfl),
      (show (between (m := 3) 2 3).toOrderHom 1 = 3 from rfl)] at hx hx' ⊢ <;>
      norm_num at hx hx' ⊢
    · have := lt_sheared_right (a := x) (b := y) ⟨by linarith, by linarith⟩ (by linarith)
        (by linarith)
      linarith
    · have := sheared_le_neg_one_of_le (s := 1) (a := x) (b := y) (by simp) hy₂ (by linarith)
      constructor <;> linarith
  · intro i x y hx _ hy hy' hs hl
    replace hy' : y ≤ 1 / 512 := hy'
    simp at hx
    have := time_nonneg_of_slope (by linarith) hy hs
    exact absurd hl.2 (not_lt.2 (le_trans (by norm_num) this))

/-- **The first edge of the curves is the source of the row before the handle.** -/
theorem cutCurve_first :
    edgeOf _ (cutCurve (hc := hc) hB yv) 0 1 = rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (faceAt (between (m := 3) 0 1) (standardRows hB (hZ := hZ) T).member) := by
  have h := isPiece_cutCurve (hc := hc) (j := j) hB
  have h₁ := isPiece_member_whole (hc := hc) (j := j) hB (Or.inl rfl) (ε := 1) (hε := abs_one_le)
  have e₁ := h₁.of_comp (𝟙 _) (between (m := 3) 0 1) (𝟙 _) (Category.id_comp _) rfl
    (Category.id_comp _)
  refine (Sheet.faceAt_point yv h _ _ _ (h.of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
    (Category.id_comp _))).trans ?_
  refine Eq.trans ?_ ((congrArg (rowAt _) (Sheet.faceAt_point yv h₁ _ _ _ e₁)).trans
    (Sheet.rowAt_point yv e₁ _ _ _ (e₁.of_comp (𝟙 _) (𝟙 _) _ (Category.id_comp _)
      (Category.id_comp _) rfl))).symm
  exact point_exchangeSheet_eq yv _ _ (ContinuousMap.id _) PUnit.unit (fun _ ↦ rfl)
    (fun i ↦ by fin_cases i <;> norm_num [exchangeRows, cutRows, Strips.four] <;> exact ⟨rfl, rfl⟩)
    _

/-- **The last edge of the curves is the composite of the lower edge of the triangle.** -/
theorem cutCurve_last :
    edgeOf _ (cutCurve (hc := hc) hB yv) 1 2 = imageAt ((tripleFibres (lastThree j ⋙ Z)).map
        (markPair hZ (exchangeMark hc B₀ yv) true true false).compMap)
      (edgeOf _ (cutTriangle hB yv hZ) 0 1) := by
  have h := isPiece_cutCurve (hc := hc) (j := j) hB
  have h₁ := isPiece_cutTriangle (hc := hc) (j := j) hB
  have e₁ := h₁.of_comp (𝟙 _) (between (m := 2) 0 1) (𝟙 _) (Category.id_comp _) rfl
    (Category.id_comp _)
  refine (Sheet.faceAt_point yv h _ _ _ (h.of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
    (Category.id_comp _))).trans ?_
  refine Eq.trans ?_ ((congrArg (imageAt _) (Sheet.faceAt_point yv h₁ _ _ _ e₁)).trans
    (Sheet.imageAt_point yv e₁ _ _ _ (e₁.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _)
      (Category.id_comp _)) (fun i ↦ by fin_cases i <;> rfl))).symm
  exact Sheet.point_congr yv _ _ _ _ (by ext i; fin_cases i <;> rfl) (by decide) rfl _

/-- **The outer edge of the curves is idle.** -/
theorem exists_cutCurve_idle :
    ∃ a₂, SSet.π₀.mk (edgeOf _ (cutCurve (hc := hc) hB yv) 0 2) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₂) := by
  have h := isPiece_cutCurve (hc := hc) (j := j) hB
  have hf : ∀ i, (between (m := 3) 0 3).toOrderHom i = 0 ∨
      (between (m := 3) 0 3).toOrderHom i = 3 := by decide
  have hg : ∀ w, (between (m := 3) 0 2).toOrderHom w = 0 ∨
      (between (m := 3) 0 2).toOrderHom w = 2 := by decide
  have h₀ : |(0 : ℝ)| ≤ 1 := by simp
  have hv : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (0 : ℝ))
      fun _ ↦ h₀).IsPiece (between (m := 3) 0 3)
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    isPiece_cut_path hB (fun _ ↦ le_rfl) hf fun _ ↦ Or.inl rfl
  have z₁ : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (0 : ℝ))
      fun _ ↦ h₀).IsPiece (between (m := 3) 0 3)
      (between (m := 3) 0 2) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    isPiece_cut_path hB (fun _ ↦ le_rfl) hf hg
  have q₁ : (exchangeSheet hc B₀ cutRows (ContinuousMap.const PUnit.{1} (1 : ℝ))
      fun _ ↦ abs_one_le).IsPiece (between (m := 3) 0 3) (between (m := 3) 0 2)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    isPiece_cut_one hB (fun _ ↦ rfl) fun i ↦ Or.inl (hf i)
  refine ⟨Sheet.point yv hv PUnit.unit fun i ↦ by fin_cases i <;> rfl, ?_⟩
  refine (congrArg SSet.π₀.mk ((Sheet.faceAt_point yv h _ _ _ (h.of_comp (𝟙 _) _ (𝟙 _)
    (Category.id_comp _) rfl (Category.id_comp _))).trans
      (Sheet.point_congr yv _ _ _ q₁ rfl (by decide) rfl
        (fun i ↦ by fin_cases i <;> rfl)))).trans ?_
  refine (π₀_mk_point_to_zero hB yv hf hg q₁ z₁ _).trans ?_
  exact π₀_mk_eq_faceAt_of_const yv hv fun h' ↦ π₀_mk_zero_slide hB yv hf
    (fun w ↦ ⟨(show ∀ w, (between (m := 3) 0 2).toOrderHom w ≤ 2 by decide) w,
      (show ∀ w, ((SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋3⦌ 0).toOrderHom w
        : Fin 4) ≤ 2 by decide) w⟩) z₁ h' _

end CobordismGeneral.Exchange

end
