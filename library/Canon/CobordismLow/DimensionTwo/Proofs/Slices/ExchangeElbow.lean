import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ExchangeLevel
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.RegularRows
import Canon.Lemmas.CobordismLow.Sites.ExchangeMiddle
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal

/-!
# The rows of the fold of an exchange are elbows of open curves

On a level the fold alone right of the cut is a curve without compact piece, and the height is a
real coordinate on it, in which its colour is a path.  With the two crossings of the line of the
cut it is the cap of lists, and there it has the two ends, with one label.

## Main definitions

* `CobordismLow.Slices.elbowRow`, `elbowEnds`: the fold on a level and its two ends.
* `CobordismLow.Slices.IsMiddleCrossing`: two heights at which the fold crosses the cut.

## Main results

* `CobordismLow.Slices.exists_openCurve_elbowRow`
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism Set
open CobordismLow.Sites.Exchange
open CobordismLow.DimensionOne (openFieldBord openFieldι toListBord HasNoCompactPiece memberAt
  IsCrossing crossingPos crossingPts crossingFamily)
open CobordismLow.DimensionTwo

noncomputable section

namespace CobordismLow.Slices

variable {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j : Fin 2) (i : Fin 2)

/-- The fold alone on a level. -/
abbrev elbowRow :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk 1 (DualPart.cellIndex 1 0))) _⦋0⦌ :=
  rightSquare hv j (atStart 0) (Fin.succOrderEmb 2).toOrderHom
    (fun k ↦ by fin_cases k <;> decide) (OrderHom.const _ i) ![some 0, some 0, none]

/-- Its two sheets over the line of the cut, each with its own label. -/
abbrev elbowEnds (g : Fin 3 → Option (Fin 2)) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk 2 (DualPart.cellIndex 0 0))) _⦋0⦌ :=
  middleMember hv j (atStart 0) (OrderHom.const _ i) g

/-- The fold has no critical point. -/
theorem elbowRow_mem : Generation.noCriticalSub.Mem (elbowRow hv j i).1 :=
  mem_noCriticalSub_of_one_le j i (k := 1)
    (isAdmissible_cutRight (e := OrderHom.const _ i) (fun _ ↦ rfl) (sideSign_eq j)
      (fun b ↦ by fin_cases b <;> exact ⟨by decide, by decide⟩) (fun _ ↦ hv) rfl)
    (show (1 : Fin 3) ≤ (Fin.succOrderEmb 2).toOrderHom 0 by decide)

/-- The ends have no critical point either. -/
theorem elbowEnds_mem (g : Fin 3 → Option (Fin 2)) :
    Generation.noCriticalSub.Mem (elbowEnds hv j i g).1 :=
  mem_noCriticalSub_of_one_le j i (k := 0)
    (isAdmissible_middleLines (e := OrderHom.const _ i) (fun _ ↦ rfl) (sideSign_eq j)
      (fun _ ↦ ⟨rfl, rfl⟩) fun _ ↦ hv) (le_refl (1 : Fin 3))

/-- Folded, the ends are the source of the row. -/
theorem map_elbowRow_eq_map_elbowEnds {g : Fin 3 → Option (Fin 2)}
    (hg : g = ![some 0, some 1, none] ∨ g = ![some 1, some 0, none]) :
    (Generation.noCriticalSub.toDiagram.map
        (firstIndex 1 (SimplexCategory.δ (1 : Fin 2)) 0)).app (op ⦋0⦌)
          ⟨(elbowRow hv j i).1, elbowRow_mem hv j i⟩ =
      (Generation.noCriticalSub.toDiagram.map
        (labelIndex gammaFold (DualPart.cellIndex 0 0))).app (op ⦋0⦌)
          ⟨(elbowEnds hv j i g).1, elbowEnds_mem hv j i g⟩ := by
  have h₀ := map_first_rightSquare_zero (hv := hv) (n := 0) (j := j) (υ := atStart 0)
    (e := OrderHom.const (Fin 1) i) (l := (Fin.succOrderEmb 2).toOrderHom)
    (hl := fun k ↦ by fin_cases k <;> decide) (α := SimplexCategory.δ (1 : Fin 2))
    (f := (![some 0, some 0, none] : Fin 3 → Option (Fin 1)))
    (f' := ![some 0, some 0, none]) (show (Fin.succOrderEmb 2).toOrderHom 0 = (1 : Fin 3) by
      decide) fun b ↦ by fin_cases b <;> rfl
  have h₀' := map_label_middleMember (hv := hv) (n := 0) (j := j) (υ := atStart 0)
    (e := OrderHom.const (Fin 1) i) gammaFold (f := g) (f' := ![some 0, some 0, none])
    fun b ↦ by rcases hg with rfl | rfl <;> fin_cases b <;> decide
  have e := congrArg Subtype.val h₀
  have e' := congrArg Subtype.val h₀'
  exact Subtype.ext (e.trans e'.symm)

/-- Two heights, one for each direction, at which the fold crosses the middle of the cut, in
two sheets. -/
structure IsMiddleCrossing (v : Fin 2 → Fin 2 → ℝ) (j i : Fin 2) (g : Fin 3 → Option (Fin 2))
    (ht : Fin 2 → ℝ) : Prop where
  /-- The two heights differ. -/
  ne : ht 0 ≠ ht 1
  /-- Each is a crossing below minus one twentieth, in its sheet and with its direction. -/
  crossing : ∀ β, ht β ≠ 0 ∧ endSign j * ht β < -1 / 20 ∧ -4 < endSign j * ht β ∧
    levelX (endSign j) (levelValue i) (ht β) = 7 / 48 ∧
    decide (0 < slopeY 1 (endSign j) (levelX (endSign j) (levelValue i) (ht β)) (ht β) *
      (v 0 0 * v 1 1 - v 0 1 * v 1 0)) = (![true, false] : Fin 2 → Bool) β ∧
    ∃ b, endSign j * ht β ∈ cutLine (-1 / 2) (-1 / 20) b ∧ g b = some β
  /-- There is no other crossing below minus one twentieth. -/
  exists_eq : ∀ y, y ≠ 0 → endSign j * y < -1 / 20 →
    levelX (endSign j) (levelValue i) y = 7 / 48 → ∃ β, y = ht β

/-- A crossing of the turned fold with the middle of the cut, turned back. -/
theorem turn_of_time_middle {z : ℝ} (hz : time 1 1 (7 / 48) z = endSign j * levelValue i)
    (hlt : z < -1 / 20) :
    endSign j * z ≠ 0 ∧ -4 < z ∧
      levelX (endSign j) (levelValue i) (endSign j * z) = 7 / 48 ∧
        slopeY 1 (endSign j) (levelX (endSign j) (levelValue i) (endSign j * z))
          (endSign j * z) = slopeY 1 1 (7 / 48) z := by
  have he := endSign_eq j
  have hC : |endSign j * levelValue i| < 1 / 400 := by
    rcases he with h | h <;> simpa [h] using (levelValue_bounds i).2
  have hturn : ∀ u : ℝ, endSign j * (endSign j * u) = u := fun u ↦ by
    rcases he with h | h <;> simp [h]
  have h₀ : endSign j * z ≠ 0 := fun h ↦ by
    have := hturn z
    rw [h, mul_zero] at this
    linarith
  have h₁ : time 1 (endSign j) (7 / 48) (endSign j * z) = levelValue i := by
    rw [time_eq_mul he, hturn, hz, hturn]
  have hx := ((time_eq_iff h₀).1 h₁).symm
  refine ⟨h₀, ?_, hx, by rw [hx, slopeY_eq he, hturn]⟩
  have h₂ := turn_mem_Ioo (b := 1) (y := z) (abs_one (α := ℝ)).le
    (show |(7 / 48 : ℝ)| ≤ 2 by norm_num [abs_le]) (hz ▸ hC) (abs_one (α := ℝ)).le
  linarith [h₂.1]

include hv in
/-- The crossings with the middle of the cut below minus one twentieth: two heights, one for each
direction, in two sheets. -/
theorem exists_middle_crossings :
    ∃ (g : Fin 3 → Option (Fin 2)) (ht : Fin 2 → ℝ),
      (g = ![some 0, some 1, none] ∨ g = ![some 1, some 0, none]) ∧
        IsMiddleCrossing v j i g ht := by
  have he := endSign_eq j
  have hee : endSign j * endSign j = 1 := by rcases he with h | h <;> simp [h]
  have hturn : ∀ u : ℝ, endSign j * (endSign j * u) = u := fun u ↦ by
    rw [← mul_assoc, hee, one_mul]
  have hlev := (levelValue_bounds i).2
  have hC : |endSign j * levelValue i| < 1 / 400 := by
    rcases he with h | h <;> simpa [h] using hlev
  obtain ⟨u, w, ⟨hu, eu⟩, ⟨hw, hw'⟩, ew⟩ := exists_time_middle hC
  have huniq : ∀ y, y ≠ 0 → endSign j * y < -1 / 20 →
      levelX (endSign j) (levelValue i) y = 7 / 48 →
        y = endSign j * u ∨ y = endSign j * w := fun y hy hlt hx ↦ by
    have h₁ : time 1 1 (7 / 48) (endSign j * y) = endSign j * levelValue i := by
      rw [time_turn he, (time_eq_iff hy).2 hx.symm]
    rcases mem_of_time_middle hC hlt h₁ with h | h
    · exact Or.inl (by rw [← eq_of_time_middle (h₁.trans eu.symm) (Or.inl ⟨h, hu⟩), hturn])
    · exact Or.inr (by rw [← eq_of_time_middle (h₁.trans ew.symm) (Or.inr ⟨h, hw, hw'⟩), hturn])
  obtain ⟨hu₀, hu₄, hux, hus⟩ := turn_of_time_middle j i eu (by linarith)
  obtain ⟨hw₀, hw₄, hwx, hws⟩ := turn_of_time_middle j i ew (by linarith)
  have hne : endSign j * u ≠ endSign j * w := fun h ↦ by
    have := congrArg (endSign j * ·) h
    simp only [hturn] at this
    linarith
  have hsu := slopeY_middle.1 hu
  have hsw := slopeY_middle.2 hw hw'
  have hbu : endSign j * (endSign j * u) ∈ cutLine (-1 / 2) (-1 / 20) 0 := by
    rw [hturn]
    exact (show u < -1 / 2 by linarith)
  have hbw : endSign j * (endSign j * w) ∈ cutLine (-1 / 2) (-1 / 20) 1 := by
    rw [hturn]
    exact (show w ∈ Ioo (-1 / 2 : ℝ) (-1 / 20) from ⟨hw, by linarith⟩)
  rcases (Sites.frameDet_ne_zero hv).lt_or_gt with hd | hd
  · refine ⟨_, ![endSign j * w, endSign j * u], Or.inr rfl, hne.symm, Fin.forall_fin_two.2
      ⟨⟨hw₀, (hturn w).trans_lt (by linarith),
          hw₄.trans_eq (hturn w).symm, hwx, ?_, 1, hbw, rfl⟩,
        ⟨hu₀, (hturn u).trans_lt (by linarith),
          hu₄.trans_eq (hturn u).symm, hux, ?_, 0, hbu, rfl⟩⟩,
      fun y h₁ h₂ h₃ ↦ (huniq y h₁ h₂ h₃).elim (fun e ↦ ⟨1, e⟩) fun e ↦ ⟨0, e⟩⟩
    · show decide (0 < slopeY 1 _ (levelX _ _ (endSign j * w)) (endSign j * w) * _) = true
      rw [hws]
      exact decide_eq_true (mul_pos_of_neg_of_neg hsw hd)
    · show decide (0 < slopeY 1 _ (levelX _ _ (endSign j * u)) (endSign j * u) * _) = false
      rw [hus]
      exact decide_eq_false (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hsu.le hd.le))
  · refine ⟨_, ![endSign j * u, endSign j * w], Or.inl rfl, hne, Fin.forall_fin_two.2
      ⟨⟨hu₀, (hturn u).trans_lt (by linarith),
          hu₄.trans_eq (hturn u).symm, hux, ?_, 0, hbu, rfl⟩,
        ⟨hw₀, (hturn w).trans_lt (by linarith),
          hw₄.trans_eq (hturn w).symm, hwx, ?_, 1, hbw, rfl⟩⟩,
      fun y h₁ h₂ h₃ ↦ (huniq y h₁ h₂ h₃).elim (fun e ↦ ⟨0, e⟩) fun e ↦ ⟨1, e⟩⟩
    · show decide (0 < slopeY 1 _ (levelX _ _ (endSign j * u)) (endSign j * u) * _) = true
      rw [hus]
      exact decide_eq_true (mul_pos hsu hd)
    · show decide (0 < slopeY 1 _ (levelX _ _ (endSign j * w)) (endSign j * w) * _) = false
      rw [hws]
      exact decide_eq_false (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hsw.le hd.le))

/-- The middle of the line of the cut. -/
theorem lineMid_one : (lineLo 1 + lineHi 1) / 2 = (7 / 48 : ℝ) := by
  norm_num [lineLo, lineHi]

/-- The middle of the cut is on its line. -/
theorem lineMid_one_mem : (7 / 48 : ℝ) ∈ Ioo (lineLo 1) (lineHi 1) := by
  norm_num [lineLo, lineHi]

include hv in
/-- The sheets of the row are admissible. -/
theorem isAdmissible_elbowRow :
    IsAdmissible (ContinuousMap.const _ 1) (sideSign 0 j) (ContinuousMap.const _ v)
      (rowGrid (k := 1) j i (Fin.succOrderEmb 2).toOrderHom)
      (kept (sideSign 0 j) (-4) (-1 / 20) (![some 0, some 0, none] : Fin 3 → Option (Fin 1))) :=
  isAdmissible_cutRight (fun _ ↦ rfl) (sideSign_eq j)
    (Fin.forall_fin_two.2 ⟨by decide, by decide⟩) (fun _ ↦ hv) rfl

include hv in
/-- The sheets of the ends are admissible. -/
theorem isAdmissible_elbowEnds (g : Fin 3 → Option (Fin 2)) :
    IsAdmissible (ContinuousMap.const _ 1) (sideSign 0 j) (ContinuousMap.const _ v)
      (rowGrid (k := 0) j i (OrderHom.const _ 1)) (kept (sideSign 0 j) (-1 / 2) (-1 / 20) g) :=
  isAdmissible_middleLines (fun _ ↦ rfl) (sideSign_eq j) (fun _ ↦ ⟨rfl, rfl⟩) fun _ ↦ hv

/-- The fold alone on a level, as a curve. -/
abbrev elbowCurve :=
  levelCurve (k := 1) j i (isAdmissible_elbowRow hv j i) (elbowRow_mem hv j i)

/-- Its two ends, as a curve. -/
abbrev elbowEndsCurve (g : Fin 3 → Option (Fin 2)) :=
  levelCurve (k := 0) j i (isAdmissible_elbowEnds hv j i g) (elbowEnds_mem hv j i g)

variable {g : Fin 3 → Option (Fin 2)} {ht : Fin 2 → ℝ}

open DimensionOne.Lists in
/-- The crossings of the fold: two on the line of the cut. -/
theorem isCrossing_elbowCurve (hm : IsMiddleCrossing v j i g ht)
    {φ : Framing (elbowCurve hv j i).1.total}
    (hφ : ∀ p, φ.vec p =
      (Opens.value (D := colouredFrameType Directions) (elbowCurve hv j i) p).1)
    {s : Canon.TopologicalSimplex 0} (p : Pt 1) :
    IsCrossing (elbowCurve hv j i).1 φ s p ↔
      p = upAt 0 (heightName (ht 0)) ∨ p = downAt 0 (heightName (ht 1)) := by
  refine (isCrossing_levelCurve (k := 1) j i _ _ hφ).trans ⟨?_, ?_⟩
  · obtain ⟨⟨lev, sgn⟩, nm⟩ := p
    rintro ⟨y, ⟨hy, -, b, hb, hfb, -⟩, hx, hn, hs⟩
    have hlt : endSign j * y < -1 / 20 := by
      fin_cases b
      exacts [lt_of_lt_of_le hb (by norm_num), hb.2, (hfb rfl).elim]
    fin_cases lev
    · obtain ⟨β, rfl⟩ := hm.exists_eq y hy hlt (hx.trans lineMid_one)
      obtain ⟨-, -, -, -, hsgn, -⟩ := hm.crossing β
      rw [hsgn] at hs
      fin_cases β
      · exact Or.inl (Prod.ext (Prod.ext rfl hs) hn)
      · exact Or.inr (Prod.ext (Prod.ext rfl hs) hn)
    · have h32 : levelX (endSign j) (levelValue i) y = 3 / 2 :=
        hx.trans (show (1 + 2) / 2 = (3 / 2 : ℝ) by norm_num)
      have hlev := (levelValue_bounds i).2
      rw [← (time_eq_iff hy).2 h32.symm, ← abs_time_turn (endSign_eq j)] at hlev
      linarith [twentieth_lt_of_one_le (by norm_num) hlev]
  · have hrow : ∀ β, ht β ∈ rowHeights (l := (Fin.succOrderEmb 2).toOrderHom) (lo := -4)
        (hi := -1 / 20) (f := (![some 0, some 0, none] : Fin 3 → Option (Fin 1))) j i none :=
      fun β ↦ by
        obtain ⟨hy, hlt, h4, hx, -, -⟩ := hm.crossing β
        exact ⟨hy, ⟨lineMid_one_mem.1.trans_eq hx.symm, hx.trans_lt (lineMid_one_mem.2.trans
          (show (1 / 6 : ℝ) < 2 by norm_num))⟩, 1, ⟨h4, hlt⟩, by simp, Or.inl rfl⟩
    rintro (rfl | rfl)
    · exact ⟨ht 0, hrow 0, (hm.crossing 0).2.2.2.1.trans lineMid_one.symm, rfl,
        (hm.crossing 0).2.2.2.2.1.symm⟩
    · exact ⟨ht 1, hrow 1, (hm.crossing 1).2.2.2.1.trans lineMid_one.symm, rfl,
        (hm.crossing 1).2.2.2.2.1.symm⟩

open DimensionOne.Lists in
/-- The crossings of the ends: one for each label. -/
theorem crossingFamily_elbowEndsCurve (hm : IsMiddleCrossing v j i g ht) (hg₂ : g 2 = none)
    {φ : Framing (elbowEndsCurve hv j i g).1.total}
    (hφ : ∀ p, φ.vec p =
      (Opens.value (D := colouredFrameType Directions) (elbowEndsCurve hv j i g) p).1)
    (s : Canon.TopologicalSimplex 0) (hab : heightName (ht 0) ≠ heightName (ht 1)) :
    crossingFamily (hasNoCompactPiece_levelCurve (k := 0) j i (isAdmissible_elbowEnds hv j i g)
      (elbowEnds_mem hv j i g)) φ s = capPoints hab := by
  let pt : Fin 2 → Pt 0 := ![upAt 0 (heightName (ht 0)), downAt 0 (heightName (ht 1))]
  have hpt : ∀ β, pt β = ((0, (![true, false] : Fin 2 → Bool) β), heightName (ht β)) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have hend : ∀ β, ht β ∈ rowHeights (k := 0) (l := OrderHom.const _ 1) (lo := -1 / 2)
      (hi := -1 / 20) (f := g) j i (some β) := fun β ↦ by
    obtain ⟨hy, -, -, hx, -, b, hb, hgb⟩ := hm.crossing β
    exact ⟨hy, hx.symm ▸ lineMid_one_mem, b, hb, by simp [hgb], Or.inr hgb⟩
  have key : ∀ p, IsCrossing _ φ s p ↔ ∃ β, p = pt β := fun p ↦ by
    refine (isCrossing_levelCurve (k := 0) j i _ _ hφ).trans ⟨?_, ?_⟩
    · obtain ⟨⟨lev, sgn⟩, nm⟩ := p
      obtain rfl : lev = 0 := Fin.eq_zero lev
      rintro ⟨y, ⟨hy, -, b, hb, hfb, -⟩, hx, hn, hs⟩
      have hlt : endSign j * y < -1 / 20 := by
        fin_cases b
        exacts [lt_of_lt_of_le hb (by norm_num), hb.2, (hfb hg₂).elim]
      obtain ⟨β, rfl⟩ := hm.exists_eq y hy hlt (hx.trans lineMid_one)
      exact ⟨β, (hpt β).symm ▸ Prod.ext (Prod.ext rfl (hs.trans (hm.crossing β).2.2.2.2.1)) hn⟩
    · rintro ⟨β, rfl⟩
      rw [hpt]
      obtain ⟨hy, hx', b, hb, hf, -⟩ := hend β
      exact ⟨ht β, ⟨hy, hx', b, hb, hf, Or.inl rfl⟩,
        (hm.crossing β).2.2.2.1.trans lineMid_one.symm, rfl, (hm.crossing β).2.2.2.2.1.symm⟩
  refine crossingFamily_eq_points _ pt key (fun β ↦ ?_) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hc : IsCrossing _ φ s (pt β) := (key _).2 ⟨β, rfl⟩
  refine hc.crossingLab_eq.trans (congrArg some (DimensionOne.crossingLabel_eq _ ?_))
  refine (mem_part_levelCurve (k := 0) j i _ _).2 ⟨ht β, hend β, ?_⟩
  exact Prod.ext (congrArg Prod.snd (hpt β)) (funext fun _ ↦
    (mid_levelCurve (k := 0) j i _ (elbowEnds_mem hv j i g) _ s).trans
      (lineMid_one.trans (hm.crossing β).2.2.2.1.symm))


open DimensionOne.Lists in
/-- **The rows of the fold are elbows:** slices of rows are open curves with colours read along a
path, whose lists are a cap and its two ends; its ends, folded, are the source of the row. -/
theorem exists_openCurve_elbowRow :
    ∃ (g : Fin 3 → Option (Fin 2))
      (_ : g = ![some 0, some 1, none] ∨ g = ![some 1, some 0, none])
      (h₁ : Generation.noCriticalSub.Mem (elbowRow hv j i).1)
      (h₂ : Generation.noCriticalSub.Mem (elbowEnds hv j i g).1) (f : C(ℝ, Directions))
      (c : ((openFieldBord (colouredFrameType ℝ)).obj
        (forgetLast.obj (Local.Index.mk 1 (DualPart.cellIndex 1 0)))) _⦋0⦌)
      (c₂ : ((openFieldBord (colouredFrameType ℝ)).obj
        (forgetLast.obj (Local.Index.mk 2 (DualPart.cellIndex 0 0)))) _⦋0⦌)
      (a b : DimensionOne.Lists.Name) (hab : a ≠ b),
      (curveSlice (Local.Index.mk 1 (DualPart.cellIndex 1 0))).app (op ⦋0⦌)
            ⟨(elbowRow hv j i).1, h₁⟩ =
          ((openFieldι (colouredFrameType ℝ) ≫ recolour f).app _).app (op ⦋0⦌) c ∧
        (curveSlice (Local.Index.mk 2 (DualPart.cellIndex 0 0))).app (op ⦋0⦌)
            ⟨(elbowEnds hv j i g).1, h₂⟩ =
          ((openFieldι (colouredFrameType ℝ) ≫ recolour f).app _).app (op ⦋0⦌) c₂ ∧
        ((forgetOpen ℝ ≫ toListBord).app _).app (op ⦋0⦌) c =
          DimensionOne.Lists.familyVertex (DimensionOne.Lists.capFamily hab) ∧
        ((forgetOpen ℝ ≫ toListBord).app _).app (op ⦋0⦌) c₂ =
          DimensionOne.Lists.familyVertex (DimensionOne.Lists.capPoints hab) ∧
        ((openFieldBord (colouredFrameType ℝ)).map
            (forgetLast.map (firstIndex 1 (SimplexCategory.δ (1 : Fin 2)) 0))).app (op ⦋0⦌) c =
          ((openFieldBord (colouredFrameType ℝ)).map
            (forgetLast.map (labelIndex gammaFold (DualPart.cellIndex 0 0)))).app (op ⦋0⦌) c₂ := by
  obtain ⟨g, ht, hg, hm⟩ := exists_middle_crossings hv j i
  have hab : heightName (ht 0) ≠ heightName (ht 1) := fun h ↦ hm.ne (Pi.single_injective 0 h)
  have h₁ := elbowRow_mem hv j i
  have h₂ := elbowEnds_mem hv j i g
  have hg₂ : g 2 = none := by rcases hg with rfl | rfl <;> rfl
  have hR := isAdmissible_elbowRow hv j i
  have hM := isAdmissible_elbowEnds hv j i g
  refine ⟨g, hg, h₁, h₂, foldColour hv j i,
    ⟨heightColour (levelCurve (k := 1) j i hR h₁), hasNoCompactPiece_levelCurve (k := 1) j i hR h₁⟩,
    ⟨heightColour (levelCurve (k := 0) j i hM h₂), hasNoCompactPiece_levelCurve (k := 0) j i hM h₂⟩,
    _, _, hab,
    eq_recolour_heightColour _ _ _ (colour_levelCurve hv (k := 1) j i hR h₁ (by norm_num) rfl rfl),
    eq_recolour_heightColour _ _ _
      (colour_levelCurve hv (k := 0) j i hM h₂ (by norm_num) rfl hg₂),
    toListBord_forgetOpen _ fun φ hφ s ↦
      crossingFamily_eq_pair _ (isCrossing_elbowCurve hv j i hm hφ)
        (show ¬ IsEnd 1 1 by simp [IsEnd]),
    toListBord_forgetOpen _ fun φ hφ s ↦
      crossingFamily_elbowEndsCurve hv j i hm hg₂ hφ s hab, ?_⟩
  · have hrow := map_elbowRow_eq_map_elbowEnds hv j i hg
    refine Subtype.ext ((map_heightColour _ _).trans
      (Eq.trans ?_ (map_heightColour _ _).symm))
    refine congrArg heightColour ?_
    have n₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (map_curveSlice
      (firstIndex 1 (SimplexCategory.δ (1 : Fin 2)) 0) rfl) (op ⦋0⦌))
        ⟨(elbowRow hv j i).1, h₁⟩
    have n₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (map_curveSlice
      (labelIndex gammaFold (DualPart.cellIndex 0 0)) rfl) (op ⦋0⦌))
        ⟨(elbowEnds hv j i g).1, h₂⟩
    exact n₁.symm.trans ((congrArg ((curveSlice _).app (op ⦋0⦌)) hrow).trans n₂)

end CobordismLow.Slices
