/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ThreeFourMeets
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Chains

/-!
# The values of the slabs of the three cells of `{3, 4}`

Between two neighbouring rows of the drawing of the side of three cells one event happens: the
four loops turn, the three coupons stand and three times two strands cross, the one from a turn
nearer.  So the drawing is levelled at its nine inner rows and its slabs have the values of these
events, in the colours of the faces.

## Main definitions

* `DefectTQFT.MoveBall.threeLevels`: the inner levels in the column.
* `DefectTQFT.MoveBall.threeRows`: the eleven rows.
* `DefectTQFT.MoveBall.threeTurnSlab`, `DefectTQFT.MoveBall.threeCouponSlab`,
  `DefectTQFT.MoveBall.threeWindowSlab`: in which slab a turn, a coupon and a crossing are.

## Main results

* `DefectTQFT.MoveBall.isRowChain_three`, `DefectTQFT.MoveBall.isLevelled_three`: the drawing is
  cut by its rows.
* `DefectTQFT.MoveBall.word_three0` and its fellows: the words of the rows.
* `DefectTQFT.MoveBall.turn_notMem_slab`, `DefectTQFT.MoveBall.bands_notMem_slab`,
  `DefectTQFT.MoveBall.windows_off_slab`: every slab has one event.
* `DefectTQFT.MoveBall.hasSlabValue_three1` and its fellows: the ten slabs.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB Autonomous
open DefectTQFT.MoveBall (Bands EndTurns)
open TangleB.RibbonCat (signedObj)
open DefectTQFT.SurgeryHQFT (couponSlab cupSlab capSlab crossSlab)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)
open PatternPlan (TiltIndex IsRunning tiltBranch tiltLeg tiltTimes tiltPlane)

/-- **The inner levels of the side of three cells**, in the column. -/
def threeLevels : Finset ℝ :=
  Finset.univ.image fun n : Fin 9 => columnLevel (threeLevel n.succ.castSucc)

theorem columnLevel_threeLevel_mem {n : Fin 11} (h₀ : n ≠ 0) (h₁ : n ≠ Fin.last 10) :
    columnLevel (threeLevel n) ∈ threeLevels := by
  obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.2 h₁
  obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 (fun e : m = 0 => h₀ (by rw [e]; rfl))
  exact Finset.mem_image_of_mem _ (Finset.mem_univ m)

theorem threeWindows_off {z z' : ℝ}
    (hz : ∀ n, (threeWindow n).2 < z ∨ z' < (threeWindow n).1) :
    ∀ w ∈ threeWindows, w.2 < columnLevel z ∨ columnLevel z' < w.1 := by
  intro w hw
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hw
  exact (hz n).imp (fun e => strictMono_columnLevel e) fun e => strictMono_columnLevel e

/-- The slab of a turn. -/
def threeTurnSlab : Fin 3 → Fin 4 → Fin 10 :=
  ![![0, 0, 0, 3], ![9, 0, 0, 6], ![0, 0, 0, 0]]

/-- The slab of a coupon. -/
def threeCouponSlab : Fin 3 → Fin 10 :=
  ![1, 8, 4]

/-- The slab of a crossing. -/
def threeWindowSlab : Fin 3 → Fin 10 :=
  ![2, 5, 7]

/-- What is within one slab is outside another. -/
theorem out_of_slab {a b : Fin 10} (hne : a ≠ b) {x y : ℝ}
    (hxy : threeLevel a.castSucc < x ∧ y < threeLevel a.succ) :
    y < threeLevel b.castSucc ∨ threeLevel b.succ < x := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (hxy.2.trans_le (strictMono_threeLevel.monotone
      (Fin.succ_le_castSucc_iff.2 h)))
  · exact Or.inr ((strictMono_threeLevel.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt hxy.1)

/-- A coupon in its slab. -/
theorem coupon_mem_slab (t : Fin 3) :
    threeLevel (threeCouponSlab t).castSucc < threeFourMiddle (threeCell t) - threeRate t / 1000 ∧
      threeFourMiddle (threeCell t) + threeRate t / 1000 < threeLevel (threeCouponSlab t).succ := by
  fin_cases t <;> simp [threeCouponSlab, threeLevel, threeCell, threeFourMiddle, threeRate] <;>
    norm_num

/-- The windows keep out of the slabs without crossing. -/
theorem windows_off_slab (n : Fin 10) (hn : ∀ m, threeWindowSlab m ≠ n) :
    ∀ w ∈ threeWindows,
      w.2 < columnLevel (threeLevel n.castSucc) ∨ columnLevel (threeLevel n.succ) < w.1 :=
  threeWindows_off fun m => out_of_slab (hn m) (by
    fin_cases m <;> simp [threeWindowSlab, threeLevel, threeWindow] <;> norm_num)

/-- The inner slabs are in the middle of the column. -/
theorem middle_slab (n : Fin 10) (h₀ : 0 < n) (h₁ : n < 9) :
    Icc (threeLevel n.castSucc) (threeLevel n.succ) ⊆ Icc (17 / 40 : ℝ) (143 / 40) := by
  refine Icc_subset_Icc ?_ ?_
  · refine le_trans ?_ (strictMono_threeLevel.monotone
      (show (1 : Fin 11) ≤ n.castSucc by simp [Fin.le_def]; omega))
    simp [threeLevel]; norm_num
  · refine (strictMono_threeLevel.monotone
      (show n.succ ≤ (9 : Fin 11) by simp [Fin.le_def]; omega)).trans ?_
    simp [threeLevel]; norm_num

/-- The branches of a crossing over cell `0` change places. -/
theorem swap_three2 : ∀ a b : Fin 5, b.1 = Equiv.swap 2 3 a.1 → threeRow3 b = threeRow2 a := by
  decide

/-- The branches of the crossing in the third gap change places. -/
theorem swap_three5 : ∀ a b : Fin 3, b.1 = Equiv.swap 1 2 a.1 → threeRow6 b = threeRow5 a := by
  decide

/-- The branches of the crossing under cell `1` change places. -/
theorem swap_three7 : ∀ a b : Fin 5, b.1 = Equiv.swap 2 3 a.1 → threeRow8 b = threeRow7 a := by
  decide

/-- The two branches of a loop. -/
theorem join_three {t : Fin 3} {j : Fin 4} (hb : threeFourBend (threeCell t) j = true) :
    threeBranch (t, j, false) = Sum.inl (threeLeg t j) ∧
      threeBranch (t, j, true) = Sum.inr ⟨threeLeg t j, (isTurned_threeLeg t j).2 hb⟩ :=
  ⟨threeBranch_first (x := (t, j, false)) rfl,
    threeBranch_second (x := (t, j, true)) rfl fun _ => hb⟩

variable {cut : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
  true).card × Fin 4 → ℝ} (hrun : IsRunning threeFour_places_mem true true cut)

/-- The faces on the two sides of a coupon. -/
theorem port_three (t : Fin 3) (top : Bool) (k : Fin 2) :
    ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true true).port
        (threeLeg t 0).1 top k =
      if cellSign true true (threeCell t) == top then ![1, 3] k else ![2, 0] k := by
  rw [← missed_threeLeg t 0]
  rfl

include hrun in
/-- A turn in its slab. -/
theorem turn_mem_slab {t : Fin 3} {j : Fin 4} (hb : threeFourBend (threeCell t) j = true) :
    threeFourPlan.legZ (missed {3, 4} true (threeLeg t j).1) (threeLeg t j).2
        (threeFourPlan.turnTime (missed {3, 4} true (threeLeg t j).1) (threeLeg t j).2) ∈
      Ioo (threeLevel (threeTurnSlab t j).castSucc) (threeLevel (threeTurnSlab t j).succ) := by
  rw [turn_three hrun hb]
  obtain ⟨q₀, q₁⟩ := threePeak_mem hb
  fin_cases t <;> fin_cases j <;> first
    | exact absurd hb (by decide)
    | (simp [threeCell, threeFourLoop] at q₀ q₁
       simp [threeCell, threeTurnSlab, threeLevel, threeFourMiddle, threeFourUp, outward]
       constructor <;> linarith)

include hrun in
/-- A slab without turn keeps them out. -/
theorem turn_notMem_slab (n : Fin 10)
    (hn : ∀ t j, threeFourBend (threeCell t) j = true → threeTurnSlab t j ≠ n)
    (c : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      true).card × Fin 4)
    (hc : threeFourPlan.IsTurned (missed {3, 4} true c.1) c.2) :
    threeFourPlan.legZ (missed {3, 4} true c.1) c.2
        (threeFourPlan.turnTime (missed {3, 4} true c.1) c.2) ∉
      Icc (threeLevel n.castSucc) (threeLevel n.succ) := by
  obtain ⟨t, j, rfl⟩ := exists_threeLeg c
  have hb := (isTurned_threeLeg t j).1 hc
  rintro ⟨h₀, h₁⟩
  rcases out_of_slab (hn t j hb) (turn_mem_slab hrun hb) with h' | h' <;> linarith

include hrun in
/-- The slab of a turn has no other. -/
theorem turn_notMem_other {t₀ : Fin 3} {j₀ : Fin 4}
    (hb₀ : threeFourBend (threeCell t₀) j₀ = true)
    (c : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      true).card × Fin 4)
    (hne : c ≠ threeLeg t₀ j₀) (hc : threeFourPlan.IsTurned (missed {3, 4} true c.1) c.2) :
    threeFourPlan.legZ (missed {3, 4} true c.1) c.2
        (threeFourPlan.turnTime (missed {3, 4} true c.1) c.2) ∉
      Icc (threeLevel (threeTurnSlab t₀ j₀).castSucc) (threeLevel (threeTurnSlab t₀ j₀).succ) := by
  obtain ⟨t, j, rfl⟩ := exists_threeLeg c
  have hb := (isTurned_threeLeg t j).1 hc
  have key : ∀ t j, threeFourBend (threeCell t) j = true → ∀ t' j',
      threeFourBend (threeCell t') j' = true → threeTurnSlab t j = threeTurnSlab t' j' →
        t = t' ∧ j = j' := by decide
  rintro ⟨h₀, h₁⟩
  rcases out_of_slab (fun e => hne (by obtain ⟨rfl, rfl⟩ := key t j hb t₀ j₀ hb₀ e; rfl))
    (turn_mem_slab hrun hb) with h' | h' <;> linarith

/-- The half height of a coupon. -/
theorem abs_threeRate (t : Fin 3) :
    |threeFourPlan.couponRate (threeFourPlan.places.symm (threeCell t))| = threeRate t := by
  rw [abs_rate_threeFour]
  fin_cases t <;> simp [threeCell, threeRate]

/-- A slab without coupon keeps them out. -/
theorem bands_notMem_slab (n : Fin 10) (hn : ∀ t, threeCouponSlab t ≠ n) :
    ∀ t : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      true).card,
    middleLevel (threeFourPlan.places.symm (missed {3, 4} true t)) +
        |threeFourPlan.couponRate (threeFourPlan.places.symm (missed {3, 4} true t))| / 1000 <
          threeLevel n.castSucc ∨
      threeLevel n.succ < middleLevel (threeFourPlan.places.symm (missed {3, 4} true t)) -
        |threeFourPlan.couponRate (threeFourPlan.places.symm (missed {3, 4} true t))| / 1000 :=
  bands_three fun t => out_of_slab (hn t) (coupon_mem_slab t)

/-- The slab of a coupon has no other. -/
theorem coupon_notMem_other (t₀ : Fin 3)
    (t : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      true).card)
    (hne : t ≠ (threeLeg t₀ 0).1) :
    middleLevel (threeFourPlan.places.symm (missed {3, 4} true t)) +
        |threeFourPlan.couponRate (threeFourPlan.places.symm (missed {3, 4} true t))| / 1000 <
          threeLevel (threeCouponSlab t₀).castSucc ∨
      threeLevel (threeCouponSlab t₀).succ <
        middleLevel (threeFourPlan.places.symm (missed {3, 4} true t)) -
          |threeFourPlan.couponRate (threeFourPlan.places.symm (missed {3, 4} true t))| / 1000 := by
  obtain ⟨t', j, e⟩ := exists_threeLeg (t, 0)
  obtain rfl : (threeLeg t' j).1 = t := congrArg Prod.fst e
  rw [missed_threeLeg, middleLevel_threeFourPlan, abs_threeRate]
  exact out_of_slab (fun e => hne (by
    obtain rfl : t' = t₀ := (show Function.Injective threeCouponSlab by decide) e
    rfl)) (coupon_mem_slab t')

/-- The leg at a port of a coupon, as a branch. -/
theorem branch_port_three (t : Fin 3) (top : Bool) (k : Fin 2) {j : Fin 4}
    (hj : (if cellSign true true (threeCell t) == top then ![1, 3] k else ![2, 0] k) = j) :
    threeBranch (t, j, false) = Sum.inl ((threeLeg t 0).1,
      ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true true).port
        (threeLeg t 0).1 top k) := by
  rw [port_three, hj]
  exact threeBranch_first rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {d : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true true).DualData
    C}
  {A B : Boundary C} {E : EndTurns}
  (h : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
    true).IsDrawnBy ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead E) cut d A B)

/-- Two legs to one face have its colour. -/
theorem obj_three_mate {t t' : Fin 3} {j j' : Fin 4}
    (h₁ : (threeCell t).succAbove j = threeCell t')
    (h₂ : (threeCell t').succAbove j' = threeCell t) :
    d.obj (threeLeg t j) = d.obj (threeLeg t' j') := by
  refine d.obj_mate _ _ (FiveCells.partner_eq_some_iff.2 ⟨?_, ?_⟩)
  · simp only [missed_threeLeg, threeLeg_snd]
    exact h₁.symm
  · simp only [missed_threeLeg, threeLeg_snd]
    exact Fin.succAbove_right_injective (h₂.trans (TetraSystem.succAbove_place
      (fun e => Fin.succAbove_ne (threeCell t) j (h₁.trans e.symm))).symm)

/-- The colour at a port of a coupon. -/
theorem obj_port_three (t : Fin 3) (top : Bool) (k : Fin 2) {j : Fin 4}
    (hj : (if cellSign true true (threeCell t) == top then ![1, 3] k else ![2, 0] k) = j) :
    d.obj ((threeLeg t 0).1,
        ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true true).port
          (threeLeg t 0).1 top k) = d.obj (threeLeg t j) := by
  rw [port_three, hj]
  rfl

variable [RightRigidCategory C]

include hrun h in
/-- The word of a row in the colours of the legs. -/
theorem word_three {n : ℕ} (e : Fin n → ThreeName) (hv : ∀ a, (e a).IsValid) {z : ℝ}
    (hR : h.drawing.IsRowOf z (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan
      isSteep_threeFourPlan hrun h ∘ (threeBranch ∘ e))) :
    hR.row.word = List.ofFn fun a => (d.obj (threeLeg (e a).1 (e a).2.1), !(e a).2.2) := by
  refine hR.row_word.trans (congrArg List.ofFn (funext fun a => ?_))
  obtain ⟨hs, hc⟩ := PatternPlan.sign_tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (threeBranch (e a))
  exact Prod.ext (hc.trans (congrArg d.obj (tiltLeg_threeBranch _)))
    (hs.trans (isLeft_threeBranch (hv a)))

variable (hseen : ∀ c, ∀ u ∈ ((squeezedCells threeFourPlan.isTilt_tiltMap
      threeFour_places_mem).system true true).legTimes cut c,
    ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead E
        (threeFourPlan.cellSpace (missed {3, 4} true c.1) (leg c.2 u))).2.1 =
      (PatternPlan.bands isTurning_threeFourPlan).shape.sidePlace
        (threeFourPlan.cellSpace (missed {3, 4} true c.1) (leg c.2 u)))

include hrun h hseen

/-- **The eleven rows.** -/
def threeRows : Fin 11 → h.drawing.Row :=
  ![(isRowOf_three0 hrun h hseen).row, (isRowOf_three1 hrun h hseen).row,
    (isRowOf_three2 hrun h hseen).row, (isRowOf_three3 hrun h hseen).row,
    (isRowOf_three4 hrun h hseen).row, (isRowOf_three5 hrun h hseen).row,
    (isRowOf_three6 hrun h hseen).row, (isRowOf_three7 hrun h hseen).row,
    (isRowOf_three8 hrun h hseen).row, (isRowOf_three9 hrun h hseen).row,
    (isRowOf_three10 hrun h hseen).row]

theorem height_threeRows (n : Fin 11) :
    (threeRows hrun h hseen n).height = columnLevel (threeLevel n) := by
  fin_cases n <;> rfl

theorem isRowChain_three : h.drawing.IsRowChain ↑threeLevels (threeRows hrun h hseen) where
  bottom := (height_threeRows hrun h hseen 0).trans PatternPlan.columnLevel_floor
  top := (height_threeRows hrun h hseen (Fin.last 10)).trans PatternPlan.columnLevel_roof
  levels n h₀ h₁ := by
    rw [height_threeRows]
    exact columnLevel_threeLevel_mem h₀ h₁
  strictMono := fun a b hab => by
    simp only [height_threeRows]
    exact strictMono_columnLevel (strictMono_threeLevel hab)
  subset := by
    intro w hw
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
    have h₀ := strictMono_threeLevel (show (0 : Fin 11) < n.succ.castSucc by simp [Fin.lt_def])
    have h₁ := strictMono_threeLevel (show n.succ.castSucc < Fin.last 10 by
      simp [Fin.lt_def]; omega)
    exact ⟨PatternPlan.columnLevel_floor.symm.trans_lt (strictMono_columnLevel h₀),
      (strictMono_columnLevel h₁).trans_eq PatternPlan.columnLevel_roof⟩

/-- **The drawing of the side of three cells is levelled.** -/
theorem isLevelled_three : h.drawing.IsLevelled threeWindows ↑threeLevels := by
  refine Diagram.isLevelled_of_rows h.isFrontPicture_drawing h.isFramedToViewer_drawing
    (fun r r' s hs s' hs' e hne => exists_window_three hrun h hseen r r' s hs s' hs' e hne)
    (isRowChain_three hrun h hseen).subset (fun z hz w hw hzw => ?_) (fun z hz => ?_)
    fun t q hq hmem => ?_
  · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hz
    have hoff : ∀ m, (threeWindow m).2 < threeLevel n.succ.castSucc ∨
        threeLevel n.succ.castSucc < (threeWindow m).1 := fun m => by
      fin_cases n <;> fin_cases m <;> simp [threeLevel, threeWindow] <;> norm_num
    rcases threeWindows_off hoff w hw with h' | h'
    · exact absurd hzw.2 h'.not_ge
    · exact absurd hzw.1 h'.not_ge
  · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hz
    fin_cases n
    · exact ⟨_, _, isRowOf_three1 hrun h hseen⟩
    · exact ⟨_, _, isRowOf_three2 hrun h hseen⟩
    · exact ⟨_, _, isRowOf_three3 hrun h hseen⟩
    · exact ⟨_, _, isRowOf_three4 hrun h hseen⟩
    · exact ⟨_, _, isRowOf_three5 hrun h hseen⟩
    · exact ⟨_, _, isRowOf_three6 hrun h hseen⟩
    · exact ⟨_, _, isRowOf_three7 hrun h hseen⟩
    · exact ⟨_, _, isRowOf_three8 hrun h hseen⟩
    · exact ⟨_, _, isRowOf_three9 hrun h hseen⟩
  · obtain ⟨n, -, e⟩ := Finset.mem_image.1 hmem
    refine PatternPlan.plaque_notMem_tilt threeFour_places_mem isCoreTilt_threeFourPlan
      isSteep_threeFourPlan h t (bands_three (fun t' => ?_) t) hq ⟨e.le, e.ge⟩
    fin_cases n <;> fin_cases t' <;>
      simp [threeLevel, threeCell, threeFourMiddle, threeRate] <;> norm_num

/-! ### The words -/

/-- The word of the row at the bottom. -/
theorem word_three0 : (isRowOf_three0 hrun h hseen).row.word =
    [(d.obj (threeLeg 2 2), true), (d.obj (threeLeg 0 2), true),
      (d.obj (threeLeg 0 3), false)] := by
  refine (word_three hrun h threeRow0 (by decide) _).trans ?_
  simp [threeRow0]

/-- The word of the row after the cup of `V`. -/
theorem word_three1 : (isRowOf_three1 hrun h hseen).row.word =
    [(d.obj (threeLeg 2 2), true), (d.obj (threeLeg 0 2), true), (d.obj (threeLeg 0 0), true),
      (d.obj (threeLeg 0 0), false), (d.obj (threeLeg 0 3), false)] := by
  refine (word_three hrun h threeRow1 (by decide) _).trans ?_
  simp [threeRow1]

/-- The word of the row after the first coupon. -/
theorem word_three2 : (isRowOf_three2 hrun h hseen).row.word =
    [(d.obj (threeLeg 2 2), true), (d.obj (threeLeg 0 1), true), (d.obj (threeLeg 0 3), true),
      (d.obj (threeLeg 0 0), false), (d.obj (threeLeg 0 3), false)] := by
  refine (word_three hrun h threeRow2 (by decide) _).trans ?_
  simp [threeRow2]

/-- The word of the row after the crossing over cell `0`. -/
theorem word_three3 : (isRowOf_three3 hrun h hseen).row.word =
    [(d.obj (threeLeg 2 2), true), (d.obj (threeLeg 0 1), true), (d.obj (threeLeg 0 0), false),
      (d.obj (threeLeg 0 3), true), (d.obj (threeLeg 0 3), false)] := by
  refine (word_three hrun h threeRow3 (by decide) _).trans ?_
  simp [threeRow3]

/-- The word of the row after the cap of `Q`. -/
theorem word_three4 : (isRowOf_three4 hrun h hseen).row.word =
    [(d.obj (threeLeg 2 2), true), (d.obj (threeLeg 0 1), true),
      (d.obj (threeLeg 0 0), false)] := by
  refine (word_three hrun h threeRow4 (by decide) _).trans ?_
  simp [threeRow4, obj_three_mate (t := 2) (j := 0) (t' := 0) (j' := 1) rfl rfl]

/-- The word of the row after the second coupon. -/
theorem word_three5 : (isRowOf_three5 hrun h hseen).row.word =
    [(d.obj (threeLeg 1 1), true), (d.obj (threeLeg 2 3), true),
      (d.obj (threeLeg 0 0), false)] := by
  refine (word_three hrun h threeRow5 (by decide) _).trans ?_
  simp [threeRow5,
    obj_three_mate (t := 2) (j := 1) (t' := 1) (j' := 1) rfl rfl,
    obj_three_mate (t := 1) (j := 0) (t' := 0) (j' := 0) rfl rfl]

/-- The word of the row after the crossing in the third gap. -/
theorem word_three6 : (isRowOf_three6 hrun h hseen).row.word =
    [(d.obj (threeLeg 1 1), true), (d.obj (threeLeg 0 0), false),
      (d.obj (threeLeg 2 3), true)] := by
  refine (word_three hrun h threeRow6 (by decide) _).trans ?_
  simp [threeRow6,
    obj_three_mate (t := 2) (j := 1) (t' := 1) (j' := 1) rfl rfl,
    obj_three_mate (t := 1) (j := 0) (t' := 0) (j' := 0) rfl rfl]

/-- The word of the row after the cup of `B`. -/
theorem word_three7 : (isRowOf_three7 hrun h hseen).row.word =
    [(d.obj (threeLeg 1 1), true), (d.obj (threeLeg 1 3), true), (d.obj (threeLeg 1 3), false),
      (d.obj (threeLeg 0 0), false), (d.obj (threeLeg 2 3), true)] := by
  refine (word_three hrun h threeRow7 (by decide) _).trans ?_
  simp [threeRow7,
    obj_three_mate (t := 1) (j := 0) (t' := 0) (j' := 0) rfl rfl]

/-- The word of the row after the crossing under cell `1`. -/
theorem word_three8 : (isRowOf_three8 hrun h hseen).row.word =
    [(d.obj (threeLeg 1 1), true), (d.obj (threeLeg 1 3), true), (d.obj (threeLeg 0 0), false),
      (d.obj (threeLeg 1 3), false), (d.obj (threeLeg 2 3), true)] := by
  refine (word_three hrun h threeRow8 (by decide) _).trans ?_
  simp [threeRow8,
    obj_three_mate (t := 1) (j := 0) (t' := 0) (j' := 0) rfl rfl]

/-- The word of the row after the third coupon. -/
theorem word_three9 : (isRowOf_three9 hrun h hseen).row.word =
    [(d.obj (threeLeg 1 2), true), (d.obj (threeLeg 0 0), true), (d.obj (threeLeg 0 0), false),
      (d.obj (threeLeg 1 3), false), (d.obj (threeLeg 2 3), true)] := by
  refine (word_three hrun h threeRow9 (by decide) _).trans ?_
  simp [threeRow9,
    obj_three_mate (t := 1) (j := 0) (t' := 0) (j' := 0) rfl rfl]

/-- The word of the row at the top. -/
theorem word_three10 : (isRowOf_three10 hrun h hseen).row.word =
    [(d.obj (threeLeg 1 2), true), (d.obj (threeLeg 1 3), false),
      (d.obj (threeLeg 2 3), true)] := by
  refine (word_three hrun h threeRow10 (by decide) _).trans ?_
  simp [threeRow10]

/-! ### The slabs -/

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ}

/-- **The slab of the turn down of `V`.** -/
theorem hasSlabValue_three1 : Diagram.HasSlabValue hθ h.drawing threeWindows ↑threeLevels
    (isRowOf_three0 hrun h hseen).row (isRowOf_three1 hrun h hseen).row
    ((castIso signedObj (word_three0 hrun h hseen)).hom ≫
      cupSlab θ [(d.obj (threeLeg 2 2), true), (d.obj (threeLeg 0 2), true)]
        (d.obj (threeLeg 0 0)) true
        [(d.obj (threeLeg 0 3), false)] ≫
        (castIso signedObj (word_three1 hrun h hseen)).inv) :=
  PatternPlan.hasSlabValue_cup_tilt threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (isApart_threeFourPlan true)
    (strictMono_threeLevel (show (0 : Fin 11) < 1 by decide))
    (isRowOf_three0 hrun h hseen) (isRowOf_three1 hrun h hseen)
    (windows_off_slab 0 (by decide)) (bands_notMem_slab 0 (by decide))
    ((isTurned_threeLeg 0 0).2 rfl) (turn_mem_slab hrun (t := 0) (j := 0) rfl)
    (turn_notMem_other hrun (t₀ := 0) (j₀ := 0) rfl)
    (Lc := [(d.obj (threeLeg 2 2), true), (d.obj (threeLeg 0 2), true)])
    (Rc := [(d.obj (threeLeg 0 3), false)])
    (d.obj (threeLeg 0 0)) true (word_three0 hrun h hseen) (word_three1 hrun h hseen)
    fun a b ha hb => by
      obtain rfl : a = 2 := Fin.ext ha
      obtain rfl : b = 3 := Fin.ext hb
      exact Or.inl (join_three rfl)

/-- **The slab of the coupon of cell `0`.** -/
theorem hasSlabValue_three2 {g : (d.obj (threeLeg 0 2)) ⊗
    (d.obj (threeLeg 0 0)) ⟶ (d.obj (threeLeg 0 1)) ⊗ (d.obj (threeLeg 0 3))}
    (hg : Arrow.mk g = Arrow.mk (d.coupon (threeLeg 0 0).1)) :
    Diagram.HasSlabValue hθ h.drawing threeWindows ↑threeLevels
    (isRowOf_three1 hrun h hseen).row (isRowOf_three2 hrun h hseen).row
    ((castIso signedObj (word_three1 hrun h hseen)).hom ≫
      couponSlab [(d.obj (threeLeg 2 2), true)]
        [(d.obj (threeLeg 0 2), true), (d.obj (threeLeg 0 0), true)]
        [(d.obj (threeLeg 0 1), true), (d.obj (threeLeg 0 3), true)]
        [(d.obj (threeLeg 0 0), false), (d.obj (threeLeg 0 3), false)] g ≫
        (castIso signedObj (word_three2 hrun h hseen)).inv) :=
  PatternPlan.hasSlabValue_coupon_tilt threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (isApart_threeFourPlan true)
    (strictMono_threeLevel (show (1 : Fin 11) < 2 by decide))
    (isRowOf_three1 hrun h hseen) (isRowOf_three2 hrun h hseen)
    (windows_off_slab 1 (by decide)) (threeLeg 0 0).1
    (by rw [missed_threeLeg, middleLevel_threeFourPlan, abs_threeRate]
        exact (coupon_mem_slab 0).1)
    (by rw [missed_threeLeg, middleLevel_threeFourPlan, abs_threeRate]
        exact (coupon_mem_slab 0).2)
    (coupon_notMem_other 0) (turn_notMem_slab hrun 1 (by decide))
    g hg
    (obj_port_three 0 false 0 rfl)
    (obj_port_three 0 false 1 rfl)
    (obj_port_three 0 true 0 rfl)
    (obj_port_three 0 true 1 rfl)
    (Lc := [(d.obj (threeLeg 2 2), true)])
    (Rc := [(d.obj (threeLeg 0 0), false), (d.obj (threeLeg 0 3), false)])
    (word_three1 hrun h hseen) (word_three2 hrun h hseen)
    fun a ha => by
      rcases ha with ha | ha
      · obtain rfl : a = 1 := Fin.ext ha
        exact ⟨0, branch_port_three 0 false 0 rfl⟩
      · obtain rfl : a = 2 := Fin.ext ha
        exact ⟨1, branch_port_three 0 false 1 rfl⟩

/-- **The slab of the crossing of `Q` behind `V`.** -/
theorem hasSlabValue_three3 : Diagram.HasSlabValue hθ h.drawing threeWindows ↑threeLevels
    (isRowOf_three2 hrun h hseen).row (isRowOf_three3 hrun h hseen).row
    ((castIso signedObj (word_three2 hrun h hseen)).hom ≫
      crossSlab [(d.obj (threeLeg 2 2), true), (d.obj (threeLeg 0 1), true)] true
        (d.obj (threeLeg 0 3), true) (d.obj (threeLeg 0 0), false) [(d.obj (threeLeg 0 3), false)] ≫
        (castIso signedObj (word_three3 hrun h hseen)).inv) :=
  PatternPlan.hasSlabValue_crossing_tilt threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (isApart_threeFourPlan true)
    (strictMono_threeLevel (show (2 : Fin 11) < 3 by decide))
    (isRowOf_three2 hrun h hseen) (isRowOf_three3 hrun h hseen)
    (bands_notMem_slab 2 (by decide)) (turn_notMem_slab hrun 2 (by decide))
    (middle_slab 2 (by decide) (by decide))
    (Lc := [(d.obj (threeLeg 2 2), true), (d.obj (threeLeg 0 1), true)])
    (Rc := [(d.obj (threeLeg 0 3), false)])
    (y := (d.obj (threeLeg 0 3), true)) (x := (d.obj (threeLeg 0 0), false))
    true (word_three2 hrun h hseen) (word_three3 hrun h hseen)
    (fun a b hab => congrArg threeBranch (swap_three2 a b hab))
    (pair_three hrun h threeRow2 (by decide) (fun a a' => a.1 = 3 ∧ a'.1 = 2)
      (pair_three2 hrun))

/-- **The slab of the turn up of `Q`.** -/
theorem hasSlabValue_three4 : Diagram.HasSlabValue hθ h.drawing threeWindows ↑threeLevels
    (isRowOf_three3 hrun h hseen).row (isRowOf_three4 hrun h hseen).row
    ((castIso signedObj (word_three3 hrun h hseen)).hom ≫
      capSlab θ [(d.obj (threeLeg 2 2), true), (d.obj (threeLeg 0 1), true),
          (d.obj (threeLeg 0 0), false)] (d.obj (threeLeg 0 3)) false
        [] ≫
        (castIso signedObj (word_three4 hrun h hseen)).inv) :=
  PatternPlan.hasSlabValue_cap_tilt threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (isApart_threeFourPlan true)
    (strictMono_threeLevel (show (3 : Fin 11) < 4 by decide))
    (isRowOf_three3 hrun h hseen) (isRowOf_three4 hrun h hseen)
    (windows_off_slab 3 (by decide)) (bands_notMem_slab 3 (by decide))
    ((isTurned_threeLeg 0 3).2 rfl) (turn_mem_slab hrun (t := 0) (j := 3) rfl)
    (turn_notMem_other hrun (t₀ := 0) (j₀ := 3) rfl)
    (Lc := [(d.obj (threeLeg 2 2), true),
      (d.obj (threeLeg 0 1), true),
      (d.obj (threeLeg 0 0), false)])
    (Rc := [])
    (d.obj (threeLeg 0 3)) false (word_three3 hrun h hseen) (word_three4 hrun h hseen)
    fun a b ha hb => by
      obtain rfl : a = 3 := Fin.ext ha
      obtain rfl : b = 4 := Fin.ext hb
      exact Or.inl (join_three rfl)

/-- **The slab of the coupon of cell `2`.** -/
theorem hasSlabValue_three5 {g : (d.obj (threeLeg 2 2)) ⊗
    (d.obj (threeLeg 0 1)) ⟶ (d.obj (threeLeg 1 1)) ⊗ (d.obj (threeLeg 2 3))}
    (hg : Arrow.mk g = Arrow.mk (d.coupon (threeLeg 2 0).1)) :
    Diagram.HasSlabValue hθ h.drawing threeWindows ↑threeLevels
    (isRowOf_three4 hrun h hseen).row (isRowOf_three5 hrun h hseen).row
    ((castIso signedObj (word_three4 hrun h hseen)).hom ≫
      couponSlab []
        [(d.obj (threeLeg 2 2), true), (d.obj (threeLeg 0 1), true)]
        [(d.obj (threeLeg 1 1), true), (d.obj (threeLeg 2 3), true)]
        [(d.obj (threeLeg 0 0), false)] g ≫
        (castIso signedObj (word_three5 hrun h hseen)).inv) :=
  PatternPlan.hasSlabValue_coupon_tilt threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (isApart_threeFourPlan true)
    (strictMono_threeLevel (show (4 : Fin 11) < 5 by decide))
    (isRowOf_three4 hrun h hseen) (isRowOf_three5 hrun h hseen)
    (windows_off_slab 4 (by decide)) (threeLeg 2 0).1
    (by rw [missed_threeLeg, middleLevel_threeFourPlan, abs_threeRate]
        exact (coupon_mem_slab 2).1)
    (by rw [missed_threeLeg, middleLevel_threeFourPlan, abs_threeRate]
        exact (coupon_mem_slab 2).2)
    (coupon_notMem_other 2) (turn_notMem_slab hrun 4 (by decide))
    g hg
    (obj_port_three 2 false 0 rfl)
    ((obj_port_three 2 false 1 rfl).trans
      (obj_three_mate (t := 2) (j := 0) (t' := 0) (j' := 1) rfl rfl))
    ((obj_port_three 2 true 0 rfl).trans
      (obj_three_mate (t := 2) (j := 1) (t' := 1) (j' := 1) rfl rfl))
    (obj_port_three 2 true 1 rfl)
    (Lc := [])
    (Rc := [(d.obj (threeLeg 0 0), false)])
    (word_three4 hrun h hseen) (word_three5 hrun h hseen)
    fun a ha => by
      rcases ha with ha | ha
      · obtain rfl : a = 0 := Fin.ext ha
        exact ⟨0, branch_port_three 2 false 0 rfl⟩
      · obtain rfl : a = 1 := Fin.ext ha
        exact ⟨1, branch_port_three 2 false 1 rfl⟩

/-- **The slab of the crossing of `F` behind `V`.** -/
theorem hasSlabValue_three6 : Diagram.HasSlabValue hθ h.drawing threeWindows ↑threeLevels
    (isRowOf_three5 hrun h hseen).row (isRowOf_three6 hrun h hseen).row
    ((castIso signedObj (word_three5 hrun h hseen)).hom ≫
      crossSlab [(d.obj (threeLeg 1 1), true)] true
        (d.obj (threeLeg 2 3), true) (d.obj (threeLeg 0 0), false) [] ≫
        (castIso signedObj (word_three6 hrun h hseen)).inv) :=
  PatternPlan.hasSlabValue_crossing_tilt threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (isApart_threeFourPlan true)
    (strictMono_threeLevel (show (5 : Fin 11) < 6 by decide))
    (isRowOf_three5 hrun h hseen) (isRowOf_three6 hrun h hseen)
    (bands_notMem_slab 5 (by decide)) (turn_notMem_slab hrun 5 (by decide))
    (middle_slab 5 (by decide) (by decide))
    (Lc := [(d.obj (threeLeg 1 1), true)])
    (Rc := [])
    (y := (d.obj (threeLeg 2 3), true)) (x := (d.obj (threeLeg 0 0), false))
    true (word_three5 hrun h hseen) (word_three6 hrun h hseen)
    (fun a b hab => congrArg threeBranch (swap_three5 a b hab))
    (pair_three hrun h threeRow5 (by decide) (fun a a' => a.1 = 2 ∧ a'.1 = 1)
      (pair_three5))

/-- **The slab of the turn down of `B`.** -/
theorem hasSlabValue_three7 : Diagram.HasSlabValue hθ h.drawing threeWindows ↑threeLevels
    (isRowOf_three6 hrun h hseen).row (isRowOf_three7 hrun h hseen).row
    ((castIso signedObj (word_three6 hrun h hseen)).hom ≫
      cupSlab θ [(d.obj (threeLeg 1 1), true)] (d.obj (threeLeg 1 3)) true
        [(d.obj (threeLeg 0 0), false), (d.obj (threeLeg 2 3), true)] ≫
        (castIso signedObj (word_three7 hrun h hseen)).inv) :=
  PatternPlan.hasSlabValue_cup_tilt threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (isApart_threeFourPlan true)
    (strictMono_threeLevel (show (6 : Fin 11) < 7 by decide))
    (isRowOf_three6 hrun h hseen) (isRowOf_three7 hrun h hseen)
    (windows_off_slab 6 (by decide)) (bands_notMem_slab 6 (by decide))
    ((isTurned_threeLeg 1 3).2 rfl) (turn_mem_slab hrun (t := 1) (j := 3) rfl)
    (turn_notMem_other hrun (t₀ := 1) (j₀ := 3) rfl)
    (Lc := [(d.obj (threeLeg 1 1), true)])
    (Rc := [(d.obj (threeLeg 0 0), false), (d.obj (threeLeg 2 3), true)])
    (d.obj (threeLeg 1 3)) true (word_three6 hrun h hseen) (word_three7 hrun h hseen)
    fun a b ha hb => by
      obtain rfl : a = 1 := Fin.ext ha
      obtain rfl : b = 2 := Fin.ext hb
      exact Or.inl (join_three rfl)

/-- **The slab of the crossing of `B` behind `V`.** -/
theorem hasSlabValue_three8 : Diagram.HasSlabValue hθ h.drawing threeWindows ↑threeLevels
    (isRowOf_three7 hrun h hseen).row (isRowOf_three8 hrun h hseen).row
    ((castIso signedObj (word_three7 hrun h hseen)).hom ≫
      crossSlab [(d.obj (threeLeg 1 1), true), (d.obj (threeLeg 1 3), true)] true
        (d.obj (threeLeg 1 3), false) (d.obj (threeLeg 0 0), false) [(d.obj (threeLeg 2 3), true)] ≫
        (castIso signedObj (word_three8 hrun h hseen)).inv) :=
  PatternPlan.hasSlabValue_crossing_tilt threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (isApart_threeFourPlan true)
    (strictMono_threeLevel (show (7 : Fin 11) < 8 by decide))
    (isRowOf_three7 hrun h hseen) (isRowOf_three8 hrun h hseen)
    (bands_notMem_slab 7 (by decide)) (turn_notMem_slab hrun 7 (by decide))
    (middle_slab 7 (by decide) (by decide))
    (Lc := [(d.obj (threeLeg 1 1), true), (d.obj (threeLeg 1 3), true)])
    (Rc := [(d.obj (threeLeg 2 3), true)])
    (y := (d.obj (threeLeg 1 3), false)) (x := (d.obj (threeLeg 0 0), false))
    true (word_three7 hrun h hseen) (word_three8 hrun h hseen)
    (fun a b hab => congrArg threeBranch (swap_three7 a b hab))
    (pair_three hrun h threeRow7 (by decide) (fun a a' => a.1 = 3 ∧ a'.1 = 2)
      (pair_three7 hrun))

/-- **The slab of the coupon of cell `1`.** -/
theorem hasSlabValue_three9 {g : (d.obj (threeLeg 1 1)) ⊗
    (d.obj (threeLeg 1 3)) ⟶ (d.obj (threeLeg 1 2)) ⊗ (d.obj (threeLeg 0 0))}
    (hg : Arrow.mk g = Arrow.mk (d.coupon (threeLeg 1 0).1)) :
    Diagram.HasSlabValue hθ h.drawing threeWindows ↑threeLevels
    (isRowOf_three8 hrun h hseen).row (isRowOf_three9 hrun h hseen).row
    ((castIso signedObj (word_three8 hrun h hseen)).hom ≫
      couponSlab []
        [(d.obj (threeLeg 1 1), true), (d.obj (threeLeg 1 3), true)]
        [(d.obj (threeLeg 1 2), true), (d.obj (threeLeg 0 0), true)]
        [(d.obj (threeLeg 0 0), false), (d.obj (threeLeg 1 3), false),
          (d.obj (threeLeg 2 3), true)] g ≫
        (castIso signedObj (word_three9 hrun h hseen)).inv) :=
  PatternPlan.hasSlabValue_coupon_tilt threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (isApart_threeFourPlan true)
    (strictMono_threeLevel (show (8 : Fin 11) < 9 by decide))
    (isRowOf_three8 hrun h hseen) (isRowOf_three9 hrun h hseen)
    (windows_off_slab 8 (by decide)) (threeLeg 1 0).1
    (by rw [missed_threeLeg, middleLevel_threeFourPlan, abs_threeRate]
        exact (coupon_mem_slab 1).1)
    (by rw [missed_threeLeg, middleLevel_threeFourPlan, abs_threeRate]
        exact (coupon_mem_slab 1).2)
    (coupon_notMem_other 1) (turn_notMem_slab hrun 8 (by decide))
    g hg
    (obj_port_three 1 false 0 rfl)
    (obj_port_three 1 false 1 rfl)
    (obj_port_three 1 true 0 rfl)
    ((obj_port_three 1 true 1 rfl).trans
      (obj_three_mate (t := 1) (j := 0) (t' := 0) (j' := 0) rfl rfl))
    (Lc := [])
    (Rc := [(d.obj (threeLeg 0 0), false),
      (d.obj (threeLeg 1 3), false),
      (d.obj (threeLeg 2 3), true)])
    (word_three8 hrun h hseen) (word_three9 hrun h hseen)
    fun a ha => by
      rcases ha with ha | ha
      · obtain rfl : a = 0 := Fin.ext ha
        exact ⟨0, branch_port_three 1 false 0 rfl⟩
      · obtain rfl : a = 1 := Fin.ext ha
        exact ⟨1, branch_port_three 1 false 1 rfl⟩

/-- **The slab of the turn up of `V`.** -/
theorem hasSlabValue_three10 : Diagram.HasSlabValue hθ h.drawing threeWindows ↑threeLevels
    (isRowOf_three9 hrun h hseen).row (isRowOf_three10 hrun h hseen).row
    ((castIso signedObj (word_three9 hrun h hseen)).hom ≫
      capSlab θ [(d.obj (threeLeg 1 2), true)] (d.obj (threeLeg 0 0)) false
        [(d.obj (threeLeg 1 3), false), (d.obj (threeLeg 2 3), true)] ≫
        (castIso signedObj (word_three10 hrun h hseen)).inv) :=
  PatternPlan.hasSlabValue_cap_tilt threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (isApart_threeFourPlan true)
    (strictMono_threeLevel (show (9 : Fin 11) < 10 by decide))
    (isRowOf_three9 hrun h hseen) (isRowOf_three10 hrun h hseen)
    (windows_off_slab 9 (by decide)) (bands_notMem_slab 9 (by decide))
    ((isTurned_threeLeg 1 0).2 rfl) (turn_mem_slab hrun (t := 1) (j := 0) rfl)
    (turn_notMem_other hrun (t₀ := 1) (j₀ := 0) rfl)
    (Lc := [(d.obj (threeLeg 1 2), true)])
    (Rc := [(d.obj (threeLeg 1 3), false), (d.obj (threeLeg 2 3), true)])
    (d.obj (threeLeg 0 0)) false (word_three9 hrun h hseen) (word_three10 hrun h hseen)
    fun a b ha hb => by
      obtain rfl : a = 1 := Fin.ext ha
      obtain rfl : b = 2 := Fin.ext hb
      exact Or.inl (join_three rfl)

end DefectTQFT.MoveBall

end
