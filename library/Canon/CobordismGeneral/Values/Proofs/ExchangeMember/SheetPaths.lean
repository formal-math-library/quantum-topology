import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.MemberSlides

/-!
# Sheets of the exchange with any rows along the parameter

A part of the grid of the exchange with any rows is admissible when the values over its cuts lie
on the sides of their objects outside a window holding its strips of the last time, and the
critical values over its rows lie outside that window.  Two such parts with the same intervals at
matching parameters have the same points, and a path of parameters keeps the component of the
point, so parts at two ends of a parameter are joined.

## Main results

* `CobordismGeneral.Exchange.isPiece_of_signs`: the criterion.
* `CobordismGeneral.Exchange.point_exchangeSheet_eq`: parts with the same intervals.
* `CobordismGeneral.Exchange.π₀_mk_point_path`: parts joined along the parameter.
-/

open CategoryTheory Simplicial Set Canon Canon.Bordism
open CobordismLow CobordismGeneral.Generation CobordismGeneral.Sites
open CobordismGeneral.Sites.ExchangePlane
open CobordismGeneral.Values (lastThree)
open CobordismLow.DimensionTwo.DualPart
open HigherCat HigherCat.Bridge

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {hc : c ≤ j + 1}
  {B₀ : FramingSpace (c + 2) (j + 3)} {σ : C(P, ℝ)} {hσ : ∀ p, |σ p| ≤ 1} {Bs : Strips}
  {a b e : ℕ}

/-- **The criterion by signs.** The last times lie in the window `(T₀, T₁)`, the values over each
cut beyond it on the side of the object there, and the critical values over the rows outside it. -/
theorem isPiece_of_signs (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0)
    (hBs : ∀ y, -2 ≤ Bs.lo y ∧ Bs.hi y ≤ 2) {f : ⦋a⦌ ⟶ ⦋3⦌} {g : ⦋b⦌ ⟶ ⦋3⦌} {k : ⦋e⦌ ⟶ ⦋1⦌}
    (T₀ T₁ : ℝ)
    (hT : ∀ u, T₀ ≤ lastStrips.lo (k.toOrderHom u) ∧ lastStrips.hi (k.toOrderHom u) ≤ T₁)
    (hside : ∀ i p x y, (exchangeSheet hc B₀ Bs σ hσ).cutLo (f.toOrderHom i) p ≤ x →
      x ≤ (exchangeSheet hc B₀ Bs σ hσ).cutHi (f.toOrderHom i) p →
      Bs.lo (g.toOrderHom 0) ≤ y → y ≤ Bs.hi (g.toOrderHom (Fin.last b)) →
      if exchangeAbove (f.toOrderHom i : ℕ) then max T₁ (-(1 / 20000)) < sheared (σ p) x y
      else sheared (σ p) x y < min T₀ (1 / 20000))
    (hsecond : ∀ w p x y, (exchangeSheet hc B₀ Bs σ hσ).cutLo (f.toOrderHom 0) p < x →
      x < (exchangeSheet hc B₀ Bs σ hσ).cutHi (f.toOrderHom (Fin.last a)) p →
      Bs.lo (g.toOrderHom w) ≤ y → y ≤ Bs.hi (g.toOrderHom w) →
      slope (σ p) (x - 3 / 16 * σ p * y) y = 0 → sheared (σ p) x y ∉ Ioo T₀ T₁) :
    (exchangeSheet hc B₀ Bs σ hσ).IsPiece f g k := by
  set S := exchangeSheet hc B₀ Bs σ hσ
  have hrow : ∀ (p : P) (v : Fin 4), S.rowLo v p = Bs.lo v ∧ S.rowHi v p = Bs.hi v :=
    fun p v ↦ (exchangeSheet_intervals p 0 v 0).2.1
  have htime : ∀ (p : P) (u : Fin 2),
      S.timeLo u p = lastStrips.lo u ∧ S.timeHi u p = lastStrips.hi u :=
    fun p u ↦ (exchangeSheet_intervals p 0 0 u).2.2
  refine (isExchange_exchangeSheet hBs σ hσ).isPiece hB (fun i ↦ ?_)
    (fun w p x y hx hx' hy hy' hs hl ↦ ?_) fun u p _ _ _ _ hl ↦ ?_
  · change ∃ w : ℝ, if exchangeAbove (f.toOrderHom i : ℕ) then _ else _
    rcases Bool.eq_false_or_eq_true (exchangeAbove (f.toOrderHom i : ℕ)) with hb | hb <;>
      simp only [hb, Bool.false_eq_true, if_false, if_true]
    · refine ⟨max T₁ (-(1 / 20000)), le_max_right _ _,
        fun p ↦ ((htime p _).2.le.trans (hT _).2).trans (le_max_left _ _),
        fun p x y hx hx' hy hy' ↦ ?_⟩
      simpa [hb] using hside i p x y hx hx' ((hrow p _).1.ge.trans hy) (hy'.trans (hrow p _).2.le)
    · refine ⟨min T₀ (1 / 20000), min_le_right _ _,
        fun p ↦ (min_le_left _ _).trans ((hT _).1.trans (htime p _).1.ge),
        fun p x y hx hx' hy hy' ↦ ?_⟩
      simpa [hb] using hside i p x y hx hx' ((hrow p _).1.ge.trans hy) (hy'.trans (hrow p _).2.le)
  · rw [(htime p _).1, (htime p _).2] at hl
    exact hsecond w p x y hx hx' ((hrow p _).1.ge.trans hy) (hy'.trans (hrow p _).2.le) hs
      ⟨(hT _).1.trans_lt hl.1, hl.2.trans_le (hT _).2⟩
  · rw [(htime p _).1, (htime p _).2] at hl
    exact (lastStrips_bounds _).2.2.1 hl

variable {Z : Local.Diagram (j + 3)}
  (yv : (criticalSub (CriticalData.IsInFiltration (c + 2))).toDiagram ⟶ Z)
  {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}

/-- **Parts with the same intervals** at matching parameters have the same points. -/
theorem point_exchangeSheet_eq {P' : Type} [TopologicalSpace P'] [T2Space P'] {σ' : C(P', ℝ)}
    {hσ' : ∀ p, |σ' p| ≤ 1} {Bs' : Strips} {f : ⦋a⦌ ⟶ ⦋3⦌} {g g' : ⦋b⦌ ⟶ ⦋3⦌}
    {k : ⦋e⦌ ⟶ ⦋1⦌} (h : (exchangeSheet hc B₀ Bs σ hσ).IsPiece f g k)
    (h' : (exchangeSheet hc B₀ Bs' σ' hσ').IsPiece f g' k) (φ : C(P', P)) (p' : P')
    (hφ : ∀ t, σ (φ t) = σ' t)
    (hg : ∀ i, Bs.lo (g.toOrderHom i) = Bs'.lo (g'.toOrderHom i) ∧
      Bs.hi (g.toOrderHom i) = Bs'.hi (g'.toOrderHom i))
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f.toOrderHom i : ℕ)) = mk i) :
    Sheet.point yv h (φ p') hmk = Sheet.point yv h' p' hmk := by
  have key : ∀ r x t,
      ((exchangeSheet hc B₀ Bs σ hσ).part f g k).lo r x (φ t) =
          ((exchangeSheet hc B₀ Bs' σ' hσ').part f g' k).lo r x t ∧
        ((exchangeSheet hc B₀ Bs σ hσ).part f g k).hi r x (φ t) =
          ((exchangeSheet hc B₀ Bs' σ' hσ').part f g' k).hi r x t := by
    intro r x t
    obtain ⟨hf, hg₁, hk⟩ := levelFace_vertices (j := j) f g k
    obtain ⟨hf', hg₂, hk'⟩ := levelFace_vertices (j := j) f g' k
    obtain ⟨ec, er, et⟩ := exists_vertices (j := j) (A := a) (G := b) (E := e)
    rcases (show (r : ℕ) < j ∨ (r : ℕ) = j ∨ (r : ℕ) = j + 1 ∨ (r : ℕ) = j + 2 by omega) with
      hr | hr | hr | hr
    · simp only [MovingGrid.reindex, exchangeSheet, stripGrid, ContinuousMap.coe_mk, hφ,
        directionStrips_of_lt hr, val_levelFace_of_lt _ _ _ hr, and_self]
    · obtain rfl : r = (planeDir j 0).castSucc := Fin.ext (by simp [hr])
      obtain ⟨v, rfl⟩ := ec x
      simp only [MovingGrid.reindex, hf v, hf' v, exchangeSheet, stripGrid, ContinuousMap.coe_mk,
        hφ, directionStrips_planeDir_zero, and_self]
    · obtain rfl : r = (planeDir j 1).castSucc := Fin.ext (by simp [hr])
      obtain ⟨v, rfl⟩ := er x
      simp only [MovingGrid.reindex, hg₁ v, hg₂ v]
      simp only [exchangeSheet, stripGrid, ContinuousMap.coe_mk, hφ, directionStrips_planeDir_one,
        rowVertex, (hg v).1, (hg v).2, and_self]
    · obtain rfl : r = Fin.last (j + 2) := Fin.ext hr
      obtain ⟨v, rfl⟩ := et x
      simp only [MovingGrid.reindex, hk v, hk' v, exchangeSheet, stripGrid, ContinuousMap.coe_mk,
        hφ, directionStrips_last, and_self]
  refine Sheet.point_eq_of_agree yv h hmk h' φ p' (fun r x t ↦ (key r x t).1)
    (fun r x t ↦ (key r x t).2) (fun z t ↦ ?_) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hmk
  change sheared (σ (φ t)) _ _ = sheared (σ' t) _ _
  rw [hφ t]

/-- **Parts joined along the parameter** have points in one component. -/
theorem π₀_mk_point_path [ContractibleSpace P] (γ : C(unitInterval, P)) {s₀ s₁ : ℝ}
    (e₀ : σ (γ 0) = s₀)
    (e₁ : σ (γ 1) = s₁) {hs₀ : ∀ p, |ContinuousMap.const PUnit.{1} s₀ p| ≤ 1}
    {hs₁ : ∀ p, |ContinuousMap.const PUnit.{1} s₁ p| ≤ 1} {f : ⦋a⦌ ⟶ ⦋3⦌} {g : ⦋b⦌ ⟶ ⦋3⦌}
    {k : ⦋e⦌ ⟶ ⦋1⦌} (hm : (exchangeSheet hc B₀ Bs σ hσ).IsPiece f g k)
    (h₀ : (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} s₀) hs₀).IsPiece f g k)
    (h₁ : (exchangeSheet hc B₀ Bs (ContinuousMap.const PUnit.{1} s₁) hs₁).IsPiece f g k)
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f.toOrderHom i : ℕ)) = mk i) :
    SSet.π₀.mk (Sheet.point yv h₀ PUnit.unit hmk) =
      SSet.π₀.mk (Sheet.point yv h₁ PUnit.unit hmk) := by
  rw [← point_exchangeSheet_eq yv hm h₀ (ContinuousMap.const _ (γ 0)) PUnit.unit (fun _ ↦ e₀)
      (fun _ ↦ ⟨rfl, rfl⟩) hmk,
    ← point_exchangeSheet_eq yv hm h₁ (ContinuousMap.const _ (γ 1)) PUnit.unit (fun _ ↦ e₁)
      (fun _ ↦ ⟨rfl, rfl⟩) hmk]
  exact Sheet.π₀_mk_point_eq yv hm hmk γ

end CobordismGeneral.Exchange

end
