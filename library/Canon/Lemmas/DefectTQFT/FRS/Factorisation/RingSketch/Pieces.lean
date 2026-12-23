/-
The pieces of the ring column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Top
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DrawnPiece

/-!
# The pieces of the ring column

Up to the level `259 / 16` the ring column shows the window of the sketch of the ring, above it
the flat top.

## Main results

* `DefectTQFT.FRS.isPiece_ringSketch`, `DefectTQFT.FRS.isPiece_ringTop`: the two pieces.
-/

open CategoryTheory Set Filter RibbonGraphB
open DefectTQFT.FrobeniusNetwork (IsPiece scaleHeight isPiece_of_points)
open scoped Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

theorem ringIndex_surjective (r : RingRibbon) : ∃ r', ringIndex r' = r := by
  cases r
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]

/-- A rectangle of the sketch among those of the column. -/
def RingCoupon.number : RingCoupon → Fin 5
  | lowFan => 0
  | upFan => 1
  | edgeLeft => 2
  | edgeRight => 3

theorem ringColumnRect_number (k : RingCoupon) : ringColumnRect k.number = k.rect := by
  cases k <;> rfl

theorem RingCoupon.exists_number {c : Fin 5} (h : c ≠ 4) : ∃ k : RingCoupon, k.number = c := by
  revert c
  decide

/-- Before the turn of the line of `V'` the velocity is that of the sketch. -/
theorem deriv_ringColumnStrand_of_lt (r : Fin 8) {s : ℝ} (h : r = 1 → s < 13 / 20) :
    ringColumnTurn r s = 0 ∧ deriv (ringColumnStrand r) s = deriv (ringColumnHeight r) s •
      (deriv (ringIndex r).depth (ringColumnHeight r s),
        deriv (ringIndex r).place (ringColumnHeight r s) / 10, (1 / 22 : ℝ)) := by
  have hz : ∀ᶠ t in 𝓝 s, ringColumnTurn r t = 0 := by
    by_cases hr : r = 1
    · subst hr
      filter_upwards [Iio_mem_nhds (h rfl)] with t ht
      rw [ringColumnTurn_one]
      exact smoothStep_of_le (by norm_num) (le_of_lt ht)
    · exact Eventually.of_forall fun t => ringColumnTurn_of_ne hr t
  refine ⟨hz.self_of_nhds, ?_⟩
  have he : ringColumnStrand r =ᶠ[𝓝 s] (fun y => ((ringIndex r).depth y,
      ringPlace ((ringIndex r).place y), ringLevel y)) ∘ ringColumnHeight r :=
    hz.mono fun t ht => by simp [ringColumnStrand, ht]
  rw [he.deriv_eq]
  refine HasDerivAt.deriv ?_
  have hP : HasDerivAt (fun y => ((ringIndex r).depth y, ringPlace ((ringIndex r).place y),
      ringLevel y)) (deriv (ringIndex r).depth (ringColumnHeight r s),
        deriv (ringIndex r).place (ringColumnHeight r s) / 10, (1 / 22 : ℝ))
      (ringColumnHeight r s) :=
    (((ringIndex r).contDiff_depth.differentiable (by simp) _).hasDerivAt).prodMk
      (((((ringIndex r).contDiff_place.differentiable (by simp) _).hasDerivAt.add_const
        (5 / 2)).div_const 10).prodMk (((hasDerivAt_id _).add_const 1).div_const 22))
  exact hP.scomp s ((contDiff_ringColumnHeight r).differentiable (by simp) s).hasDerivAt

/-- The column passes each height of the window rising. -/
theorem exists_ringColumnHeight (r : Fin 8) {y : ℝ}
    (hy : y ∈ Icc (max (-1) (ringIndex r).levels.1) (min (259 / 16) (ringIndex r).levels.2)) :
    ∃ s ∈ Icc (0 : ℝ) 1, ringColumnHeight r s = y ∧ (r = 1 → s < 13 / 20) ∧
      0 < deriv (ringColumnHeight r) s := by
  obtain ⟨h1, h2⟩ := hy
  rw [max_le_iff] at h1
  rw [le_min_iff] at h2
  by_cases hr : r = 1
  · subst hr
    set w := Real.sqrt ((19 - y) * (4 / 125)) with hw
    have hsq : w ^ 2 = (19 - y) * (4 / 125) := Real.sq_sqrt (by linarith [h2.1])
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hlo : 3 / 10 ≤ w := by nlinarith [h2.1]
    have hhi : w ≤ 4 / 5 := by nlinarith [h1.1]
    refine ⟨4 / 5 - w, ⟨by linarith, by linarith⟩, ?_, fun _ => by linarith, ?_⟩
    · rw [ringColumnHeight_one]
      linear_combination (-(125 / 4 : ℝ)) * hsq
    · rw [deriv_height_core]
      linarith
  · obtain ⟨h3, h4⟩ := ringStart_mem r
    have hst : ringStart r ≤ y := max_le h1.2 h1.1
    refine ⟨(y - ringStart r) / ((ringIndex r).levels.2 - ringStart r),
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith [h2.2])⟩,
      ?_, fun h => absurd h hr, by rw [deriv_height_of_ne hr]; linarith⟩
    rw [ringColumnHeight_of_ne hr, mul_div_cancel₀ _ (by linarith : _ - ringStart r ≠ (0 : ℝ))]
    ring

theorem ringLevel_mem_Icc {y : ℝ} :
    ringLevel y ∈ Icc (0 : ℝ) (ringLevel (259 / 16)) ↔ y ∈ Icc (-1 : ℝ) (259 / 16) := by
  simp only [ringLevel, mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A] (V V' : C)

/-- **The window of the sketch is the lower piece of the column.** -/
theorem isPiece_ringSketch (h : V ⟶ (V'ᘁ : C))
    (hw : (ringSketch A V V').IsWindow (-1) (259 / 16)) :
    IsPiece ((ringSketch A V V').diagram hw) (ringColumn A V V' h) 0 (ringLevel (259 / 16)) := by
  set S := ringSketch A V V'
  have hscale : ∀ (x z y : ℝ), scaleHeight 0 (ringLevel (259 / 16)) (x, z, ringLevel y) =
      (x, z, (y - (-1)) / (259 / 16 - (-1))) := fun x z y => by
    simp only [scaleHeight, ringLevel, Prod.mk.injEq, true_and]
    ring
  refine isPiece_of_points (by norm_num [ringLevel]) (fun _ => rfl) ?_ ?_ ?_ ?_
  · intro n t ht
    set r := ((S.ribbonNo (-1) (259 / 16)).symm n) with hr
    obtain ⟨r', hr'⟩ := ringIndex_surjective r.1
    have hy := S.timeHeight_mem hw.lt r ht
    set y := S.timeHeight (-1) (259 / 16) r t
    have hy' : y ∈ Icc (max (-1) (ringIndex r').levels.1)
        (min (259 / 16) (ringIndex r').levels.2) := by rw [hr']; exact hy
    obtain ⟨s, hs, hsy, hs1, hdh⟩ := exists_ringColumnHeight r' hy'
    obtain ⟨hturn, hd⟩ := deriv_ringColumnStrand_of_lt r' hs1
    have hpt : ringColumnStrand r' s =
        (r.1.depth y, ringPlace (r.1.place y), ringLevel y) := by
      simp [ringColumnStrand, hturn, hsy, hr']
    refine ⟨r', s, hs, ?_, ?_, ?_, ?_, ?_⟩
    · show (ringColumnStrand r' s).2.2 ∈ _
      rw [hpt]
      exact ringLevel_mem_Icc.2 ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
    · show S.cubePoint (-1) (259 / 16) r y = scaleHeight _ _ (ringColumnStrand r' s)
      rw [hpt, hscale]
      rfl
    · show S.colour r.1 = (ringColumnColouring A V V' h).ribbon r'
      rw [← hr']
      rcases ringFin_cases r' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = slabDeriv 0 (ringLevel (259 / 16)) (1, 0, 0)
      simp [slabDeriv_apply]
    · set L := min (259 / 16) (S.finish r.1) - max (-1) (S.start r.1)
      have hL : 0 < L := sub_pos.2 (S.span_lt hw.lt r.2)
      refine ⟨L / deriv (ringColumnHeight r') s, div_pos hL hdh, ?_⟩
      show outward true • deriv (fun t => S.cubePoint (-1) (259 / 16) r
          (S.timeHeight (-1) (259 / 16) r t)) t =
        (L / deriv (ringColumnHeight r') s * outward true) •
          slabDeriv 0 (ringLevel (259 / 16)) (deriv (ringColumnStrand r') s)
      rw [S.deriv_strand, hd, map_smul, slabDeriv_apply, hsy, hr', smul_smul, smul_smul]
      have hplace : deriv (S.path r.1) y = deriv r.1.place y / 10 :=
        ((((r.1 : RingRibbon).contDiff_place.differentiable (by simp) y).hasDerivAt.add_const
          (5 / 2)).div_const 10).deriv
      show _ • (deriv (S.depth r.1) y, deriv (S.path r.1) y, _) = _
      rw [hplace]
      congr 1
      · simp only [L]
        field_simp
      · refine Prod.ext rfl (Prod.ext rfl ?_)
        norm_num [ringLevel]
  · show ∀ r : Fin 8, _
    intro r s hs hm
    change ringLevel (ringColumnHeight r s) ∈ _ at hm
    rw [ringLevel_mem_Icc] at hm
    have hb := ringColumnHeight_mem r hs
    have hturn : ringColumnTurn r s = 0 := by
      by_cases hr : r = 1
      · subst hr
        rw [ringColumnTurn_one]
        refine smoothStep_of_le (by norm_num) (le_of_not_gt fun h13 => ?_)
        linarith [(ringColumnHeight_top h13.le hs.2).1, hm.2]
      · exact ringColumnTurn_of_ne hr s
    have hspan : (ringIndex r).levels.1 < 259 / 16 ∧ -1 < (ringIndex r).levels.2 := by
      refine ⟨lt_of_le_of_ne (hb.1.trans hm.2) ?_, ?_⟩ <;>
        rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          norm_num [ringIndex, RingRibbon.levels]
    let R : S.SpanRibbon (-1) (259 / 16) := ⟨ringIndex r, hspan⟩
    set lo := max (-1 : ℝ) (ringIndex r).levels.1
    set hi := min (259 / 16 : ℝ) (ringIndex r).levels.2
    have hlt : lo < hi := S.span_lt hw.lt R.2
    have hlo : lo ≤ ringColumnHeight r s := max_le hm.1 hb.1
    have hhi : ringColumnHeight r s ≤ hi := le_min hm.2 hb.2
    refine ⟨S.ribbonNo _ _ R, (ringColumnHeight r s - lo) / (hi - lo),
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    show S.cubePoint (-1) (259 / 16) ((S.ribbonNo _ _).symm (S.ribbonNo _ _ R)).1
        (S.timeHeight (-1) (259 / 16) ((S.ribbonNo _ _).symm (S.ribbonNo _ _ R)).1 _) =
      scaleHeight _ _ (ringColumnStrand r s)
    rw [Equiv.symm_apply_apply]
    have htime : S.timeHeight (-1) (259 / 16) R.1 ((ringColumnHeight r s - lo) / (hi - lo)) =
        ringColumnHeight r s := by
      show lo + (hi - lo) * _ = _
      rw [mul_div_cancel₀ _ (by linarith : hi - lo ≠ 0)]
      ring
    rw [htime, ringColumnStrand, hturn, sub_zero, hscale]
    rfl
  all_goals
    have hsq : ∀ (k : RingCoupon) (q : ℝ × ℝ), S.cubeSquare (-1) (259 / 16) k q =
        scaleHeight 0 (ringLevel (259 / 16)) (ringColumnSquare k.number q) := fun k q => by
      rw [ringColumnSquare, ringColumnRect_number, hscale]
      simp only [GraphSketch.cubeSquare, S, ringSketch, ringPlace, Prod.mk.injEq, true_and,
        and_true]
      ring
    have hconj : ∀ {P P' Q Q' : C} (eP : P' = P) (eQ : Q = Q') (f : P ⟶ Q),
        Arrow.mk (eqToHom eP ≫ f ≫ eqToHom eQ) = Arrow.mk f := by
      intro P P' Q Q' eP eQ f
      subst eP eQ
      simp
    have harr : ∀ k : RingCoupon, Arrow.mk (S.morph k) =
        Arrow.mk ((ringColumnColouring A V V' h).coupon k.number) := fun k => by cases k <;> rfl
    have hin : ∀ k : RingCoupon, -1 < k.rect.2.1 ∧ k.rect.2.2 < 259 / 16 := fun k => by
      cases k <;> norm_num [RingCoupon.rect]
  · intro n
    set k : RingCoupon := ((S.couponNo (-1) (259 / 16)).symm n).1
    refine ⟨(k : RingCoupon).number, ⟨(0, 0), by simp [unitSquare], ?_⟩, fun q _ => hsq k q, ?_⟩
    · show ringLevel _ ∈ _
      rw [ringLevel_mem_Icc, ringColumnRect_number]
      have := (RingCoupon.rect_bounds (k : RingCoupon)).2.2.2
      constructor <;> linarith [(hin k).1, (hin k).2]
    · exact (hconj _ _ _).trans (harr k)
  · show ∀ c : Fin 5, _
    intro c q hq hm
    have hc : c ≠ 4 := by
      rintro rfl
      have h2 := (ringLevel_mem_Icc.1 hm).2
      have h1 := (ringColumnRect_mem 4 hq).2.1
      have e : (ringColumnRect 4).2.1 = 69 / 4 := rfl
      linarith
    obtain ⟨k, rfl⟩ := RingCoupon.exists_number hc
    refine ⟨S.couponNo (-1) (259 / 16) ⟨k, hin k⟩, fun q _ => ?_, ?_⟩
    · show S.cubeSquare _ _ ((S.couponNo _ _).symm (S.couponNo _ _ ⟨k, hin k⟩)).1 q = _
      rw [Equiv.symm_apply_apply]
      exact hsq k q
    · refine (hconj _ _ _).trans ?_
      rw [Equiv.symm_apply_apply]
      exact harr k

theorem ringTopFin_cases (r : Fin 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
  revert r
  decide

/-- The parameter in the column of a parameter in the top: its slope and its value at `0`. -/
def ringTopSource : Fin 4 → ℝ × ℝ
  | 0 => (17 / 292, 275 / 292)
  | 1 => (1 / 2, 1 / 2)
  | 2 => (77 / 304, 227 / 304)
  | 3 => (77 / 176, 99 / 176)

/-- The ribbons of the column in the top. -/
def ringTopColumn : Fin 4 → Fin 8
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 6

theorem scaleHeight_ringTopHeight (r : Fin 4) (t : ℝ) :
    ringColumnHeight (ringTopColumn r) ((ringTopSource r).1 * t + (ringTopSource r).2) =
      259 / 16 + 77 / 640 * ringTopHeight r t := by
  fin_cases r <;>
    norm_num [ringTopColumn, ringTopSource, ringColumnHeight, ringTopHeight, quadHeight,
      Fin.ext_iff, ringIndex, RingRibbon.levels, ringStart] <;> ring

theorem ringTopSource_mem (r : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (ringTopSource r).1 ∧
      (ringTopSource r).1 * t + (ringTopSource r).2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases r <;> norm_num [ringTopSource] <;> constructor <;> linarith

/-- In the top the column stands in the plane of the centres, at the places of the top. -/
theorem ringColumnStrand_ringTop (r : Fin 4) {t : ℝ} (ht : t ∈ Ioo (-1 / 20 : ℝ) (21 / 20)) :
    scaleHeight (ringLevel (259 / 16)) 1
        (ringColumnStrand (ringTopColumn r) ((ringTopSource r).1 * t + (ringTopSource r).2)) =
      (1 / 2, ringTopAcross r t / 40, ringTopHeight r t / 40) := by
  obtain ⟨h0, h1⟩ := ht
  rw [ringColumnStrand, scaleHeight_ringTopHeight]
  have hge : 15 ≤ 259 / 16 + 77 / 640 * ringTopHeight r t := by
    fin_cases r <;> norm_num [ringTopHeight, quadHeight] <;> nlinarith
  have hdep : ∀ q : RingRibbon,
      q.depth (259 / 16 + 77 / 640 * ringTopHeight r t) = 1 / 2 := fun q => by
    set y := 259 / 16 + 77 / 640 * ringTopHeight r t
    cases q <;> simp only [RingRibbon.depth,
      moveLift_of_ge (show (37 / 5 : ℝ) < 43 / 5 by norm_num) (show (43 / 5 : ℝ) ≤ y by linarith),
      moveLift_of_ge (show (27 / 5 : ℝ) < 33 / 5 by norm_num) (show (33 / 5 : ℝ) ≤ y by linarith),
      moveLift_of_ge (show (14 : ℝ) < 15 by norm_num) (show (15 : ℝ) ≤ y by linarith),
      moveLift_of_ge (show (17 / 5 : ℝ) < 23 / 5 by norm_num) (show (23 / 5 : ℝ) ≤ y by linarith)]
      <;>
      norm_num
  have hpl : ringPlace ((ringIndex (ringTopColumn r)).place
      (259 / 16 + 77 / 640 * ringTopHeight r t) -
        ringColumnTurn (ringTopColumn r) ((ringTopSource r).1 * t + (ringTopSource r).2)) =
      ringTopAcross r t / 40 := by
    have hs : smoothStep (13 / 20) (19 / 20) (1 / 2 * t + 1 / 2) =
        smoothStep (3 / 10) (9 / 10) t := by
      simp only [smoothStep]
      congr 1
      ring
    generalize 259 / 16 + 77 / 640 * ringTopHeight r t = y at hge ⊢
    rcases ringTopFin_cases r with rfl | rfl | rfl | rfl
    · show ringPlace (3 / 2 * smoothStep (1 / 2) (9 / 10) y - ringColumnTurn 0 _) = _
      rw [ringColumnTurn_of_ne (by decide),
        smoothStep_of_ge (show (1 / 2 : ℝ) < 9 / 10 by norm_num) (by linarith)]
      norm_num [ringPlace, ringTopAcross]
    · show ringPlace (RingRibbon.core.place _ - ringColumnTurn 1 (1 / 2 * t + 1 / 2)) = _
      rw [RingRibbon.core_place_of_ge (by linarith), ringColumnTurn_one, hs]
      simp only [ringPlace, ringTopAcross]
      ring
    · show ringPlace (RingRibbon.middle.place _ - ringColumnTurn 3 _) = _
      rw [RingRibbon.middle_place_of_ge (by linarith), ringColumnTurn_of_ne (by decide)]
      norm_num [ringPlace, ringTopAcross]
    · show ringPlace (5 - ringColumnTurn 6 _) = _
      rw [ringColumnTurn_of_ne (by decide)]
      norm_num [ringPlace, ringTopAcross]
  rw [hdep, hpl]
  simp only [scaleHeight, ringLevel, Prod.mk.injEq, true_and]
  ring

/-- **The top is the upper piece of the column.** -/
theorem isPiece_ringTop (h : V ⟶ (V'ᘁ : C)) :
    IsPiece (ringTop A V V' h) (ringColumn A V V' h) (ringLevel (259 / 16)) 1 := by
  set a := ringLevel (259 / 16) with ha
  refine isPiece_of_points (by norm_num [ha, ringLevel]) (fun _ => rfl) ?_ ?_ ?_ ?_
  · show ∀ r : Fin 4, _
    intro r t ht
    obtain ⟨hc, hs⟩ := ringTopSource_mem r ht
    set c := (ringTopSource r).1
    set d := (ringTopSource r).2
    have hev : (ringTop A V V' h).strand r =ᶠ[𝓝 t]
        fun x => scaleHeight a 1 (ringColumnStrand (ringTopColumn r) (c * x + d)) := by
      filter_upwards [Ioo_mem_nhds (show (-1 / 20 : ℝ) < t by linarith [ht.1])
        (show t < 21 / 20 by linarith [ht.2])] with x hx
      exact (ringColumnStrand_ringTop r hx).symm
    refine ⟨ringTopColumn r, c * t + d, hs, ?_, hev.self_of_nhds, ?_, ?_, c, hc, ?_⟩
    · show ringLevel (ringColumnHeight _ _) ∈ _
      rw [scaleHeight_ringTopHeight]
      obtain ⟨⟨a0, a2, a3⟩, a4, -⟩ := ringTop_bounds ht
      obtain ⟨h0, h1⟩ := ht
      simp only [ha, ringLevel, mem_Icc]
      rcases ringTopFin_cases r with rfl | rfl | rfl | rfl
      · constructor <;> linarith [show ringTopHeight 0 t = 680 / 77 * t from a0]
      · constructor <;> linarith [show ringTopHeight 1 t ≤ 1800 / 77 from a4.2,
          show 0 ≤ ringTopHeight 1 t from a4.1]
      · constructor <;> linarith [show ringTopHeight 2 t = 40 * t from a2]
      · constructor <;> linarith [show ringTopHeight 3 t = 40 * t from a3]
    · fin_cases r <;> rfl
    · show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = slabDeriv a 1 (1, 0, 0)
      simp [slabDeriv_apply]
    · show outward true • deriv ((ringTop A V V' h).strand r) t =
        (c * outward true) • slabDeriv a 1 (deriv (ringColumnStrand (ringTopColumn r)) (c * t + d))
      have hd : HasDerivAt (fun x => scaleHeight a 1 (ringColumnStrand (ringTopColumn r)
          (c * x + d))) (c • slabDeriv a 1
            (deriv (ringColumnStrand (ringTopColumn r)) (c * t + d))) t := by
        set v := deriv (ringColumnStrand (ringTopColumn r)) (c * t + d)
        have hc1 : HasDerivAt (fun x => ringColumnStrand (ringTopColumn r) (c * x + d))
            (c • v) t :=
          ((contDiff_ringColumnStrand (ringTopColumn r)).differentiable (by simp)
            _).hasDerivAt.scomp t ((((hasDerivAt_id t).const_mul c).add_const d).congr_deriv
              (mul_one c))
        have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hc1
        have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hc1
        have h3 := ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hc1).sub_const
            a).div_const (1 - a)
        refine (h1.prodMk (h2.prodMk h3)).congr_deriv ?_
        simp only [slabDeriv_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd', Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]
        ring_nf
      rw [hev.deriv_eq, hd.deriv, mul_smul, smul_comm]
  · show ∀ r : Fin 8, _
    intro r s hs hm
    change ringLevel (ringColumnHeight r s) ∈ _ at hm
    have hy : 259 / 16 ≤ ringColumnHeight r s := by
      have := hm.1
      simp only [ha, ringLevel] at this
      linarith
    have hb := (ringColumnHeight_mem r hs).2
    obtain ⟨t, ht, r', hr, hst⟩ : ∃ t ∈ Icc (0 : ℝ) 1, ∃ r' : Fin 4, ringTopColumn r' = r ∧
        (ringTopSource r').1 * t + (ringTopSource r').2 = s := by
      obtain ⟨h0, h1⟩ := hs
      rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [ringColumnHeight, Fin.ext_iff, ringIndex, RingRibbon.levels, ringStart] at hy hb
      case inr.inl =>
        refine ⟨2 * s - 1, ⟨?_, by linarith⟩, 1, rfl, by norm_num [ringTopSource]; ring⟩
        by_contra hc
        nlinarith [not_le.1 hc]
      all_goals first
        | (exfalso; linarith)
        | exact ⟨(292 * s - 275) / 17, ⟨by linarith, by linarith⟩, 0, rfl,
            by norm_num [ringTopSource]; ring⟩
        | exact ⟨(304 * s - 227) / 77, ⟨by linarith, by linarith⟩, 2, rfl,
            by norm_num [ringTopSource]; ring⟩
        | exact ⟨(176 * s - 99) / 77, ⟨by linarith, by linarith⟩, 3, rfl,
            by norm_num [ringTopSource]; ring⟩
    refine ⟨r', t, ht, ?_⟩
    subst hr hst
    exact (ringColumnStrand_ringTop r' ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm
  all_goals
    have hsq : ∀ q : ℝ × ℝ, (ringTop A V V' h).plaque (0 : Fin 1) q =
        scaleHeight a 1 ((ringColumn A V V' h).plaque (4 : Fin 5) q) := fun q => by
      show ((1 / 2 : ℝ), ringTopCurves.square (0 : Fin 1) q) =
        scaleHeight a 1 (ringColumnSquare 4 q)
      erw [square_gridCurves]
      simp only [scaleHeight, ha, ringColumnSquare, ringColumnRect, ringLevel, ringPlace,
        ringTopBox, Prod.mk.injEq, true_and]
      constructor <;> ring
  · show ∀ c : Fin 1, _
    intro c
    fin_cases c
    refine ⟨(4 : Fin 5), ⟨(0, 0), by simp [unitSquare], ?_⟩, fun q _ => hsq q, rfl⟩
    show ringLevel _ ∈ _
    norm_num [ha, ringLevel, ringColumnRect]
  · show ∀ c : Fin 5, _
    intro c q hq hm
    have hy : 259 / 16 ≤ (ringColumnRect c).2.1 +
        ((ringColumnRect c).2.2 - (ringColumnRect c).2.1) * q.2 := by
      have h1 : a ≤ ringLevel ((ringColumnRect c).2.1 +
          ((ringColumnRect c).2.2 - (ringColumnRect c).2.1) * q.2) := hm.1
      simp only [ha, ringLevel] at h1
      linarith
    have h2 := (ringColumnRect_mem c hq).2.2
    obtain rfl : c = 4 := by
      by_contra hne
      obtain ⟨k, rfl⟩ := RingCoupon.exists_number hne
      rw [ringColumnRect_number] at h2 hy
      cases k <;> simp only [RingCoupon.rect] at h2 hy <;> linarith
    exact ⟨(0 : Fin 1), fun q _ => hsq q, rfl⟩

end DefectTQFT.FRS

end
