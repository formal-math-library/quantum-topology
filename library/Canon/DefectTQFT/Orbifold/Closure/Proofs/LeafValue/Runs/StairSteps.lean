/-
The steps of the runs of moved stairs.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.StairMove
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.CouponBand
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StairBands

/-!
# The steps of the runs

In a diagram in which the runs of stairs are read, a band of a run is a crossing of the moving
line with a strand, with its double points in a window, or a band with the coupon of the strand,
and beyond the last level there is a birth below the middle and a death above.

## Main results

* `FurtherProofs.Orbifold.StairPicture.IsRunMove.exists_crossingStep`: a crossing.
* `FurtherProofs.Orbifold.StairPicture.IsRunMove.exists_couponStep`: a coupon.
* `FurtherProofs.Orbifold.StairPicture.IsRunMove.turnStep`: the turn.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold.StairPicture

variable {C : Type u} [Category.{v} C] {g : ℕ} {T : C} {sl : Fin g → C}
  {coupon : RegionIndex g → Bool → Arrow C}

/-- The words beside the run of a layer: the letters of the sides of the outer layer for the
inner run, none for the outer. -/
def runWord (T : C) (i : Fin 2) (right : Bool) : List (C × Bool) :=
  if i = 0 then [(T, !right)] else []

/-- The far end of the slab of a run. -/
def runEnd {F : Figure C} (P : StairPicture F T sl coupon) (h : Bool) (i : Fin 2) : ℝ :=
  bif h then ![P.cut 3, 1] i else ![P.cut 0, 0] i

/-- The times outside the middle. -/
def outerTimes {F : Figure C} (P : StairPicture F T sl coupon) : Set ℝ :=
  Icc 0 (P.cut 1) ∪ Icc (P.cut 2) 1

section Words

variable {F : Figure C} (P : StairPicture F T sl coupon)

theorem map_fst_outerSide (i : Fin 2) (right : Bool) :
    (P.outerSide i right).map Prod.fst = runWord T i right := by
  unfold outerSide runWord
  split <;> simp

theorem map_fst_bandLeft (h : Bool) (i : Fin 2) (m : ℕ) :
    (P.bandLeft h i m).map Prod.fst =
      runWord T i false ++ ((regionOrder g).take m).map (regionFactor T sl) := by
  simp [bandLeft, strandLines, map_fst_outerSide, Function.comp_def]

theorem map_fst_bandRight (h : Bool) (i : Fin 2) (m : ℕ) :
    (P.bandRight h i m).map Prod.fst = ((regionOrder g).drop (m + 1)).map (regionFactor T sl) ++
      ([(T, false)] ++ runWord T i true) := by
  simp [bandRight, strandLines, map_fst_outerSide, Function.comp_def]

theorem map_fst_turnLeft (h : Bool) (i : Fin 2) :
    (P.turnLeft h i).map Prod.fst =
      runWord T i false ++ (regionOrder g).map (regionFactor T sl) := by
  simp [turnLeft, strandLines, map_fst_outerSide, Function.comp_def]

/-- The band read upwards. -/
theorem band_ends (h : Bool) (i : Fin 2) {m : ℕ} (hm : m < (regionOrder g).length) :
    min (P.step h i m) (P.step h i (m + 1)) = P.step h i (bif h then m else m + 1) ∧
      max (P.step h i m) (P.step h i (m + 1)) = P.step h i (bif h then m + 1 else m) := by
  have := P.step_lt h i m hm
  cases h <;> simp [outward] at this <;> simp [this.le]

theorem band_lt (h : Bool) (i : Fin 2) {m : ℕ} (hm : m < (regionOrder g).length) :
    min (P.step h i m) (P.step h i (m + 1)) < max (P.step h i m) (P.step h i (m + 1)) :=
  min_lt_max.2 fun e => (P.step_lt h i m hm).ne (congrArg _ e)

/-- A band is outside the middle. -/
theorem bandTimes_subset (h : Bool) (i : Fin 2) {m : ℕ} (hm : m < (regionOrder g).length) :
    P.bandTimes h i m ⊆ P.outerTimes ∩ Ioo 0 1 := fun z hz => by
  obtain ⟨h01, hout⟩ := P.mem_Ioo_of_band hm hz
  exact ⟨hout.imp (fun h => ⟨h.1.le, h.2⟩) fun h => ⟨h.1, h.2.le⟩, h01⟩

/-- The slab beyond the last level. -/
theorem turn_slab (h : Bool) (i : Fin 2) :
    ∃ p q, p = (bif h then P.step h i (regionOrder g).length else P.runEnd h i) ∧
      q = (bif h then P.runEnd h i else P.step h i (regionOrder g).length) ∧
      0 ≤ p ∧ p < q ∧ q ≤ 1 ∧ Icc p q ⊆ P.outerTimes ∧
      P.turnTimes h i = Icc p q ∩ Ioo 0 1 := by
  have h₀ := (P.inner_le h i).trans (P.step_mono h i (Nat.zero_le _) le_rfl)
  have h₁ := P.step_last h i
  obtain ⟨a₀, a₁⟩ := P.cut_mem 0
  obtain ⟨d₀, d₁⟩ := P.cut_mem 3
  obtain ⟨b₀, b₁⟩ := P.cut_mem 1
  obtain ⟨c₀, c₁⟩ := P.cut_mem 2
  rw [P.step_zero] at h₀
  refine ⟨_, _, rfl, rfl, ?_, ?_, ?_, fun z hz => ?_, ?_⟩
  rotate_right
  · cases h <;> rfl
  all_goals cases h <;> fin_cases i <;> simp [runEnd, outward] at * <;>
    first
    | linarith
    | exact Or.inl ⟨by linarith [hz.1, hz.2], by linarith [hz.1, hz.2]⟩
    | exact Or.inr ⟨by linarith [hz.1, hz.2], by linarith [hz.1, hz.2]⟩

end Words

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {D E : Diagram A B} {P : StairPicture D.figure T sl coupon} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

namespace IsRunMove

variable (hM : P.IsRunMove E G)

include hM

/-- Outside the middle no ribbon is an annulus, if none is before the move. -/
theorem annular_eq_false
    (hann : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ P.outerTimes →
      D.graph.annular r = false)
    {r : Fin E.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : (E.strand r s).2.2 ∈ P.outerTimes) : E.graph.annular r = false := by
  obtain ⟨r', s', hs', e, ea⟩ := hM.strand r s hs
  rw [e, hM.height] at hz
  rw [ea, hann r' s' hs' hz]

/-- A point of a ribbon comes from one at its height. -/
theorem exists_point {r : Fin E.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ y ∈ D.figure.1, E.strand r s = G y.1 ∧ y.1.2.2 = (E.strand r s).2.2 := by
  obtain ⟨r', s', hs', e, -⟩ := hM.strand r s hs
  exact ⟨_, ⟨r', s', hs', 1, one_pos, 1, one_pos, 0, rfl⟩, e, by rw [e, hM.height]⟩

/-- A coupon comes from one at its heights. -/
theorem exists_square (c : Fin E.graph.coupons) :
    ∃ w ∈ D.figure.2, w.2 = Arrow.mk (E.colouring.coupon c) ∧
      ∀ q : unitSquare, E.plaque c q = G (w.1 q) ∧ (w.1 q).2.2 = (E.plaque c q).2.2 := by
  obtain ⟨c', hc, hq⟩ := hM.plaque c
  refine ⟨_, ⟨c', rfl⟩, hc.symm, fun q => ⟨hq q q.2, ?_⟩⟩
  rw [hq q q.2, hM.height]
  rfl

/-- **A strand not of the layer is crossed.** -/
theorem exists_crossingStep (hn : P.IsNested)
    (hann : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ P.outerTimes →
      D.graph.annular r = false)
    (hsteep : ∀ h i, ∀ n ≤ (regionOrder g).length, IsSteepLevel D (P.step h i n))
    (h : Bool) (i : Fin 2) (m : Fin (regionOrder g).length)
    (hm : ∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) :
    IsCrossingStep E (P.step h i (bif h then m else m + 1)) (P.step h i (bif h then m + 1 else m))
        (bif h then decide (i ≠ 1) else decide (i = 1))
        (runWord T i false ++ ((regionOrder g).take m).map (regionFactor T sl))
        (bif h then (T, true) else regionFactor T sl (regionOrder g)[m])
        (bif h then regionFactor T sl (regionOrder g)[m] else (T, true))
        (((regionOrder g).drop (m + 1)).map (regionFactor T sl) ++
          ([(T, false)] ++ runWord T i true)) ∧
      ∃ w : ℝ × ℝ, P.step h i (bif h then m else m + 1) < w.1 ∧ w.1 < w.2 ∧
        w.2 < P.step h i (bif h then m + 1 else m) ∧
        ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, (E.strand r s).2 = (E.strand r' s').2 →
          (r, s) ≠ (r', s') → (E.strand r s).2.2 ∈ P.bandTimes h i m →
            (E.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  obtain ⟨hT, hR, hnear, hfar⟩ := isRowLines_crossing hn h i m hm
  obtain ⟨ep, eq⟩ := P.band_ends h i m.2
  have hpq := P.band_lt h i m.2
  rw [ep, eq] at hpq
  have hI : P.bandTimes h i m =
      Icc (P.step h i (bif h then m else m + 1)) (P.step h i (bif h then m + 1 else m)) := by
    rw [bandTimes, ep, eq]
  have hsub := P.bandTimes_subset h i m.2
  rw [hI] at hT hR hsub
  have hp := hsub (left_mem_Icc.2 hpq.le)
  have hq := hsub (right_mem_Icc.2 hpq.le)
  have hT' := hM.rowLines hT
  have hR' := hM.rowLines hR
  simp only [List.map_append, List.map_cons] at hT' hR'
  have hlt : ∀ z ∈ Icc (P.step h i (bif h then m else m + 1))
      (P.step h i (bif h then m + 1 else m)),
      (P.runner h i m z).2.2 = (P.thread (regionOrder g)[m] h z).2.2 := fun z hz =>
    ((hR.1 _ (List.mem_append_right _ (List.mem_cons_self ..))).2 z hz).trans
      ((hT.1 _ (List.mem_append_right _ (List.mem_cons_self ..))).2 z hz).symm
  have hz₀ : P.step h i m ∈ Icc (P.step h i (bif h then m else m + 1))
      (P.step h i (bif h then m + 1 else m)) := by
    cases h <;> simp at hpq ⊢ <;> linarith
  have hz₁ : P.step h i (m + 1) ∈ Icc (P.step h i (bif h then m else m + 1))
      (P.step h i (bif h then m + 1 else m)) := by
    cases h <;> simp at hpq ⊢ <;> linarith
  have near := (hM.lt_iff _ _ (hlt _ hz₀)).2 hnear
  have far := (hM.lt_iff _ _ (hlt _ hz₁).symm).2 hfar
  have hopen : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈
      Ioo (P.step h i (bif h then m else m + 1)) (P.step h i (bif h then m + 1 else m)) →
      ∃ c ∈ (P.bandLeft h i m).map (fun c => (c.1, G ∘ c.2)) ++
        ([((T, true), G ∘ P.runner h i m),
          (regionFactor T sl (regionOrder g)[m], G ∘ P.thread (regionOrder g)[m] h)] ++
            (P.bandRight h i m).map fun c => (c.1, G ∘ c.2)),
        E.strand r s = c.2 (E.strand r s).2.2 := fun r s hs hz => by
    obtain ⟨y, hy, e, ey⟩ := hM.exists_point hs
    rw [← ey, ← ep, ← eq] at hz
    rw [← ey, e]
    rcases P.band_point h i m hy hz with ⟨c, hc, e'⟩ | ⟨-, e' | e'⟩ | ⟨x, k, hx, hi, -⟩
    · refine ⟨(c.1, G ∘ c.2), ?_, congrArg G e'⟩
      rcases List.mem_append.1 hc with hc | hc
      · exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    · exact ⟨(regionFactor T sl (regionOrder g)[m], G ∘ P.thread (regionOrder g)[m] h), by simp,
        congrArg G e'⟩
    · exact ⟨((T, true), G ∘ P.runner h i m), by simp, congrArg G e'⟩
    · exact absurd hi (hm x hx)
  have hcoupon : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∉
      Icc (P.step h i (bif h then m else m + 1)) (P.step h i (bif h then m + 1 else m)) :=
    fun c q hq hz => by
      obtain ⟨w, hw, -, hwq⟩ := hM.exists_square c
      obtain ⟨x, hx, hi⟩ := P.band_coupon h i m hw (a := ⟨q, hq⟩)
        (by rw [hI, (hwq ⟨q, hq⟩).2]; exact hz)
      exact hm x hx hi
  have hann' : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈
      Icc (P.step h i (bif h then m else m + 1)) (P.step h i (bif h then m + 1 else m)) →
      E.graph.annular r = false := fun r s hs hz => hM.annular_eq_false hann hs (hsub hz).1
  have hedge := And.intro
    (hM.steep _ (hsteep h i (bif h then (m : ℕ) else m + 1) (by cases h <;> simp)))
    (hM.steep _ (hsteep h i (bif h then (m : ℕ) + 1 else m) (by cases h <;> simp)))
  have hfront : ∀ z ∈ Icc (P.step h i (bif h then m else m + 1))
      (P.step h i (bif h then m + 1 else m)),
      (G (P.runner h i m z)).2.1 = (G (P.thread (regionOrder g)[m] h z)).2.1 →
      if i = 1 then (G (P.runner h i m z)).1 < (G (P.thread (regionOrder g)[m] h z)).1
      else (G (P.thread (regionOrder g)[m] h z)).1 < (G (P.runner h i m z)).1 := fun z hz e => by
    have hy : (P.runner h i m z).2 = (P.thread (regionOrder g)[m] h z).2 := by
      refine Prod.ext (le_antisymm (not_lt.1 fun hl => ?_) (not_lt.1 fun hl => ?_)) (hlt z hz)
      · exact ((hM.lt_iff _ _ (hlt z hz).symm).2 hl).ne e.symm
      · exact ((hM.lt_iff _ _ (hlt z hz)).2 hl).ne e
    have h' := P.runner_front h i m hm (hI.symm ▸ hz)
    split at h' <;> rename_i hi
    · rw [if_pos hi]
      exact (hM.front _ _ hy).2 h'
    · rw [if_neg hi]
      exact (hM.front _ _ hy.symm).2 h'
  have hwords : ∀ L : List ((C × Bool) × (ℝ → ℝ × ℝ × ℝ)),
      (L.map fun c => (c.1, G ∘ c.2)).map Prod.fst = L.map Prod.fst := fun L => by
    simp [Function.comp_def]
  cases h <;> simp only [cond_false, cond_true] at *
  · obtain ⟨hs, w, hw₁, hw₂, hw₃, hw₄⟩ := exists_crossingBandStep (f := decide (i = 1)) hp.2.1 hpq
      hq.2.2 hT' hR' far near (fun z hz e => by
        have h' := hfront z hz e.symm
        split at h' <;> rename_i hi
        · rw [if_pos (decide_eq_true hi)]
          exact h'
        · rw [if_neg (by simpa using hi)]
          exact h') hedge hann'
      (fun r s hs hz => by
        obtain ⟨c, hc, e⟩ := hopen r s hs hz
        refine ⟨c, ?_, e⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
        tauto)
      hcoupon
    rw [hwords, hwords, P.map_fst_bandLeft, P.map_fst_bandRight] at hs
    exact ⟨hs, w, hw₁, hw₂, hw₃, fun r r' s hsm s' hs'm e hne hz =>
      hw₄ r r' s hsm s' hs'm e hne (hI ▸ hz)⟩
  · obtain ⟨hs, w, hw₁, hw₂, hw₃, hw₄⟩ := exists_crossingBandStep (f := decide (i ≠ 1)) hp.2.1 hpq
      hq.2.2 hR' hT' near far (fun z hz e => by
        have h' := hfront z hz e
        split at h' <;> rename_i hi
        · rw [if_neg (by simpa using hi)]
          exact h'
        · rw [if_pos (by simpa using hi)]
          exact h') hedge hann' hopen hcoupon
    rw [hwords, hwords, P.map_fst_bandLeft, P.map_fst_bandRight] at hs
    exact ⟨hs, w, hw₁, hw₂, hw₃, fun r r' s hsm s' hs'm e hne hz =>
      hw₄ r r' s hsm s' hs'm e hne (hI ▸ hz)⟩

/-- **A strand of the layer carries its coupon.** -/
theorem exists_couponStep (hn : P.IsNested)
    (hann : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ P.outerTimes →
      D.graph.annular r = false)
    (hsteep : ∀ h i, ∀ n ≤ (regionOrder g).length, IsSteepLevel D (P.step h i n))
    (h : Bool) (x : RegionIndex g) (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) :
    ∃ S : CrossingBand E (P.step h (layerOf x) (bif h then m else m + 1))
        (P.step h (layerOf x) (bif h then m + 1 else m)) (cornerBent T sl h x),
      (∀ k, S.colour k = T) ∧
      S.leftWord = runWord T (layerOf x) false ++ ((regionOrder g).take m).map (regionFactor T sl) ∧
      S.rightWord = ((regionOrder g).drop (m + 1)).map (regionFactor T sl) ++
        ([(T, false)] ++ runWord T (layerOf x) true) ∧
      Arrow.mk (E.colouring.coupon S.coupon) = coupon x h ∧
      (∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, (E.strand r s).2 = (E.strand r' s').2 →
        (E.strand r s).2.2 ∈ P.bandTimes h (layerOf x) m → (r, s) = (r', s')) ∧
      (∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∈ P.bandTimes h (layerOf x) m →
        ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
          ∀ q ∈ unitSquare, E.plaque c q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2)) ∧
      ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
        (E.strand r s).2.2 ∈ P.bandTimes h (layerOf x) m →
        (E.strand r s).2 = (E.plaque c q).2 →
          ∃ e top, (r, e) ∈ E.graph.legs c top ∧ s = level e ∧ q.2 = level top := by
  set i := layerOf x with hi
  obtain ⟨ep, eq⟩ := P.band_ends h i m.2
  have hpq := P.band_lt h i m.2
  have hsub := P.bandTimes_subset h i m.2
  rw [ep, eq] at hpq
  have hI : P.bandTimes h i m =
      Icc (P.step h i (bif h then m else m + 1)) (P.step h i (bif h then m + 1 else m)) := by
    rw [bandTimes, ep, eq]
  rw [hI] at hsub
  obtain ⟨el, er, blo, bhi, hel, hb, hplace, hbox, ⟨c', hc'⟩, honly, hbase⟩ := P.box_mem h x m hm
  rw [ep, eq] at hbox
  simp only [Prod.mk.injEq] at hc'
  obtain ⟨hcp, hcc⟩ := hc'
  have hc'q : ∀ q ∈ unitSquare,
      D.plaque c' q = (1 / 2, el + (er - el) * q.1, blo + (bhi - blo) * q.2) := fun q hq =>
    congrFun hcp ⟨q, hq⟩
  have hout : ∀ q ∈ unitSquare, (D.plaque c' q).2.2 ∉ Ioo (P.cut 1) (P.cut 2) := fun q hq => by
    rw [hc'q q hq]
    intro hin
    have hz : blo + (bhi - blo) * q.2 ∈ Icc blo bhi :=
      ⟨by nlinarith [hq.2.1], by nlinarith [hq.2.2]⟩
    rcases (hsub (Ioo_subset_Icc_self (hbox hz))).1 with h' | h'
    · exact hin.1.not_ge h'.2
    · exact hin.2.not_ge h'.1
  -- the move rests at the heights of the coupon
  have hrest : ∀ y : ℝ × ℝ × ℝ, y.2.2 ∈ Icc blo bhi → G y = y := fun y hy => by
    have hq : ((0 : ℝ), (y.2.2 - blo) / (bhi - blo)) ∈ unitSquare :=
      ⟨left_mem_Icc.2 zero_le_one, div_nonneg (by linarith [hy.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hy.2])⟩
    refine hM.rest_coupon c' _ hq (hout _ hq) _ hq y ?_
    rw [hc'q _ hq]
    simp only
    rw [mul_div_cancel₀ _ (by linarith : bhi - blo ≠ 0)]
    ring
  obtain ⟨c₀, hc₀, hc₀q⟩ := hM.plaque_exists c'
  have hplaque : ∀ q ∈ unitSquare,
      E.plaque c₀ q = (1 / 2, el + (er - el) * q.1, blo + (bhi - blo) * q.2) := fun q hq => by
    rw [hc₀q q hq, hrest _ ?_, hc'q q hq]
    rw [hc'q q hq]
    exact ⟨by nlinarith [hq.2.1], by nlinarith [hq.2.2]⟩
  have honly' : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∈
      Icc (P.step h i (bif h then m else m + 1)) (P.step h i (bif h then m + 1 else m)) →
      c = c₀ := fun c q hq hz => by
    obtain ⟨w, hw, -, hwq⟩ := hM.exists_square c
    have hw' := honly w hw ⟨⟨q, hq⟩, by rw [(hwq ⟨q, hq⟩).2, ep, eq]; exact hz⟩
    refine (E.plaque_injective c c₀ q q hq hq ?_).1
    have h₁ : E.plaque c q = G (w.1 ⟨q, hq⟩) := (hwq ⟨q, hq⟩).1
    rw [h₁, hw', hc₀q q hq, hc'q q hq]
  -- the legs
  set γ := fun k => G ∘ P.corner h x k
  obtain ⟨hends, hstraight, hbent, hacross, hall⟩ := P.corner_shape h x m hm
  have hγ : ∀ k, ShowsPath E.figure T k.1 (γ k) (Icc 0 1) := fun k =>
    hM.shows (P.corner_shows h x k)
  have hht : ∀ k, (fun t => (γ k t).2.2) = fun t => (P.corner h x k t).2.2 := fun k =>
    funext fun t => hM.height _
  have hhd : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv (γ k) t).2.2 = (deriv (P.corner h x k) t).2.2 := fun k t ht =>
    ((hγ k).hasDerivAt_height ht).2.unique (hht k ▸ ((P.corner_shows h x k).hasDerivAt_height ht).2)
  have hlines : IsRowLines E.figure
      (Icc (P.step h i (bif h then m else m + 1)) (P.step h i (bif h then m + 1 else m)))
      ((P.bandLeft h i m).map (fun c => (c.1, G ∘ c.2)) ++
        (P.bandRight h i m).map fun c => (c.1, G ∘ c.2)) := by
    rw [← List.map_append, ← hI]
    exact hM.rowLines (isRowLines_band hn h i m)
  have hline_height : ∀ c ∈ P.bandLeft h i m ++ P.bandRight h i m, ∀ z ∈ P.bandTimes h i m,
      (c.2 z).2.2 = z := fun c hc z hz => ((isRowLines_band hn h i m).1 c hc).2 z hz
  obtain ⟨S, hSX, hSl, hSr, hSc, hSd, hSa⟩ := exists_couponBand (hsub (left_mem_Icc.2 hpq.le)).2.1
    hpq (hsub (right_mem_Icc.2 hpq.le)).2.2 hM.dir hlines (X := T) (bent := cornerBent T sl h x)
    hγ
    (fun k t ht => by
      obtain ⟨h₁, h₂, -⟩ := hall k t ht
      rw [show (γ k t).2.2 = (P.corner h x k t).2.2 from hM.height _, ← ep, ← eq]
      exact ⟨h₁, h₂⟩)
    (fun k => by
      rw [show (γ k 1).2.2 = (P.corner h x k 1).2.2 from hM.height _, (hends k).2, ep, eq])
    (fun k hk t ht => hhd k t ht ▸ hstraight k hk t ht)
    (fun k hk => by
      obtain ⟨t₀, ht₀, h₁, h₂, h₃, h₄⟩ := hbent k hk
      refine ⟨t₀, ht₀, fun t ht => ?_, fun t ht => ?_, hht k ▸ h₃, fun k' hk' t ht t' ht' e => ?_⟩
      · rw [hhd k t ⟨ht.1, ht.2.le.trans ht₀.2.le⟩]
        exact h₁ t ht
      · rw [hhd k t ⟨ht₀.1.le.trans ht.1.le, ht.2⟩]
        exact h₂ t ht
      · simp only [γ, Function.comp_apply, hM.height] at e ⊢
        have h' := h₄ k' hk' t ht t' ht' e
        cases hk2 : k.2 <;> simp only [hk2, outward, Bool.false_eq_true, if_false, if_true,
          neg_mul, one_mul, neg_lt_neg_iff] at h' ⊢
        · exact (hM.lt_iff _ _ e.symm).2 h'
        · exact (hM.lt_iff _ _ e).2 h')
    (fun k k' hk hk' t ht t' ht' e => by
      simp only [γ, Function.comp_apply, hM.height] at e ⊢
      exact (hM.lt_iff _ _ e).2 (hacross k k' hk hk' t ht t' ht' e))
    (fun c hc k t ht => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      obtain ⟨hz, hlo, -⟩ := corner_between hn h x m hm k ht
      simp only [γ, Function.comp_apply, hM.height]
      exact (hM.lt_iff _ _ (hline_height d (List.mem_append_left _ hd) _ hz)).2 (hlo d hd))
    (fun c hc k t ht => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      obtain ⟨hz, -, hup⟩ := corner_between hn h x m hm k ht
      simp only [γ, Function.comp_apply, hM.height]
      exact (hM.lt_iff _ _ (hline_height d (List.mem_append_right _ hd) _ hz).symm).2 (hup d hd))
    hel hb hbox hplaque honly'
    (fun k => by
      obtain ⟨⟨u, hu, e⟩, -⟩ := hbase k
      refine ⟨u, hu, ?_⟩
      show G _ = _
      rw [hrest _ ?_, e]
      rw [e]
      cases k.1 <;> simp [hb.le])
    (fun k t ht hbad => by
      have hz : (P.corner h x k t).2.2 ∈ Icc blo bhi := by
        rw [← hM.height]
        exact hbad.2
      change (G (P.corner h x k t)).2 ∈ _ at hbad
      rw [hrest _ hz] at hbad
      exact (hbase k).2 t ht hbad)
    (fun c hc z hz hbad => by
      rw [← List.map_append] at hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      have hzb : z ∈ P.bandTimes h i m := hI.symm ▸ Ioo_subset_Icc_self (hbox hz)
      simp only [Function.comp_apply] at hbad
      rw [hrest _ (by rw [hline_height d hd z hzb]; exact hz)] at hbad
      have hfar := P.line_off_place h i m hzb d hd
      obtain ⟨b₁, b₂⟩ := hplace hbad
      rw [hm] at hfar
      exact (abs_lt.2 ⟨by linarith, by linarith⟩).not_gt hfar)
    ⟨hM.steep _ (hsteep h i (bif h then (m : ℕ) else m + 1) (by cases h <;> simp)),
      hM.steep _ (hsteep h i (bif h then (m : ℕ) + 1 else m) (by cases h <;> simp))⟩
    (fun r s hs hz => hM.annular_eq_false hann hs (hsub hz).1)
    (fun r s hs hz => by
      obtain ⟨y, hy, e, ey⟩ := hM.exists_point hs
      rw [← ey, ← ep, ← eq] at hz
      rw [← ey, e]
      rcases P.band_point h i m hy hz with ⟨c, hc, e'⟩ | ⟨hno, -⟩ | ⟨x', k, hx', -, t, ht, e'⟩
      · exact Or.inl ⟨(c.1, G ∘ c.2),
          by rw [← List.map_append]; exact List.mem_map.2 ⟨c, hc, rfl⟩, congrArg G e'⟩
      · exact absurd hi.symm (hno x hm)
      · obtain rfl : x' = x := by simpa using hx'.symm.trans hm
        exact Or.inr ⟨k, t, ht, congrArg G e'⟩)
  refine ⟨S, hSX, ?_, ?_, ?_, fun r r' s hs s' hs' e hz => hSd r r' s hs s' hs' e (hI ▸ hz),
    fun c q hq hz => ?_, fun r c s hs q hq hz e => hSa r c s hs q hq (hI ▸ hz) e⟩
  · rw [hSl, List.map_map]
    exact P.map_fst_bandLeft h i m
  · rw [hSr, List.map_map]
    exact P.map_fst_bandRight h i m
  · rw [hSc, hc₀, hcc]
  · obtain rfl := honly' c q hq (hI ▸ hz)
    exact ⟨el, er, blo, bhi, hel, hb, hplaque⟩

/-- **Beyond the last level of a run is its turn**: a death above the middle, a birth below. -/
theorem turnStep (hn : P.IsNested) (hA : A.IsCentred) (hB : B.IsCentred)
    (hann : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ P.outerTimes →
      D.graph.annular r = false)
    (hsteep : ∀ h i, ∀ n ≤ (regionOrder g).length, IsSteepLevel D (P.step h i n))
    (h : Bool) (i : Fin 2) {p q : ℝ}
    (hp : p = bif h then P.step h i (regionOrder g).length else P.runEnd h i)
    (hq : q = bif h then P.runEnd h i else P.step h i (regionOrder g).length) :
    (∀ W : Finset (ℝ × ℝ), (∀ z ∈ Icc p q, ∀ w ∈ W, z ∉ Icc w.1 w.2) →
      if h then IsDeathStep E W p q T
        (runWord T i false ++ (regionOrder g).map (regionFactor T sl)) (runWord T i true)
      else IsBirthStep E W p q T
        (runWord T i false ++ (regionOrder g).map (regionFactor T sl)) (runWord T i true)) ∧
    (∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, (E.strand r s).2 = (E.strand r' s').2 →
      (E.strand r s).2.2 ∈ Icc p q → (r, s) = (r', s')) ∧
    ∀ c, ∀ x ∈ unitSquare, (E.plaque c x).2.2 ∉ Icc p q := by
  subst hp hq
  obtain ⟨p, q, hp, hq, h0, hpq, h1, hout, htimes⟩ := P.turn_slab h i
  rw [← hp, ← hq]
  have hn1 : (regionOrder g).length - 1 + 1 = (regionOrder g).length :=
    Nat.sub_add_cancel (regionOrder_length_pos g)
  have hnear : P.step h i (regionOrder g).length ∈ Ioo (0 : ℝ) 1 :=
    (P.bandTimes_subset h i (Nat.sub_lt (regionOrder_length_pos g) one_pos)
      (by
        rw [P.bandTimes_eq h i (Nat.sub_lt (regionOrder_length_pos g) one_pos), hn1]
        exact ⟨P.step_mono h i (Nat.sub_le _ _) le_rfl, le_rfl⟩)).2
  obtain ⟨e₀, e₁, hall, t₀, ht₀, hsec, hup, hdown⟩ := P.apex_shape h i
  have hap := hM.shows (P.apex_shows h i)
  have hev : ∀ t ∈ Icc (0 : ℝ) 1, G ∘ P.apex h i =ᶠ[𝓝 t] P.apex h i := fun t ht =>
    (P.apex_shows h i t ht).1.continuousAt.tendsto.eventually (hM.rest_apex h i t ht)
  have hht : (fun t => (G (P.apex h i t)).2.2) = fun t => (P.apex h i t).2.2 :=
    funext fun t => hM.height _
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv (G ∘ P.apex h i) t = deriv (P.apex h i) t := fun t ht =>
    (hev t ht).deriv_eq
  have hside : (P.side i true (P.step h i (regionOrder g).length)).2.2 =
      P.step h i (regionOrder g).length := by
    refine (P.side_shows i true).2 _ ?_
    have := P.band_mem_sideSpan (h := h) (i := i) (Nat.sub_lt (regionOrder_length_pos g) one_pos)
      ((P.bandTimes_eq h i (Nat.sub_lt (regionOrder_length_pos g) one_pos)).2
        ⟨P.step_mono h i (Nat.sub_le _ _) le_rfl,
          by rw [hn1]⟩)
    exact this.1
  have hstart : (P.apex h i 0).2.2 = P.step h i (regionOrder g).length := by
    rw [e₀, P.point_height h i le_rfl]
  have hend : (P.apex h i 1).2.2 = P.step h i (regionOrder g).length := by rw [e₁, hside]
  have htop : outward h * P.step h i (regionOrder g).length <
      outward h * (P.apex h i t₀).2.2 := by
    have hm := ((P.apex_shows h i).mono (Icc_subset_Icc le_rfl ht₀.2.le)).strictMonoOn_height
      (fun t ht => hup t ⟨ht.1.le, ht.2⟩) (left_mem_Icc.2 ht₀.1.le) (right_mem_Icc.2 ht₀.1.le) ht₀.1
    simp only [hstart] at hm
    exact hm
  have hlt := (hall t₀ (Ioo_subset_Icc_self ht₀)).2.2.2
  have hlines : IsRowLines E.figure (Icc p q ∩ Ioo 0 1)
      ((P.turnLeft h i).map (fun c => (c.1, G ∘ c.2)) ++
        (P.outerSide i true).map fun c => (c.1, G ∘ c.2)) := by
    rw [← List.map_append, ← htimes]
    exact hM.rowLines (P.isRowLines_turn h i)
  have hheight : ∀ c ∈ P.turnLeft h i ++ P.outerSide i true, ∀ z ∈ P.turnTimes h i,
      (c.2 z).2.2 = z := fun c hc z hz => ((P.isRowLines_turn h i).1 c hc).2 z hz
  have hopen : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈ Ioo p q →
      (∃ c ∈ (P.turnLeft h i).map (fun c => (c.1, G ∘ c.2)) ++
          (P.outerSide i true).map (fun c => (c.1, G ∘ c.2)),
        E.strand r s = c.2 (E.strand r s).2.2) ∨
        E.strand r s ∈ (G ∘ P.apex h i) '' Icc 0 1 := fun r s hs hz => by
    obtain ⟨y, hy, e, ey⟩ := hM.exists_point hs
    rw [← ey] at hz ⊢
    rw [e]
    have hz' : y.1.2.2 ∈ P.turnTimes h i := htimes ▸ Ioo_subset_openUnit h0 h1 hz
    rcases P.turn_point h i hy hz' (by cases h <;> simp [hp, hq, outward] at hz ⊢ <;>
        linarith [hz.1, hz.2]) (fun hi => by
        subst hi
        rw [P.step_zero h 1]
        cases h <;> simp [hp, hq, runEnd, outward] at hz ⊢ <;> linarith [hz.1, hz.2]) with
      ⟨c, hc, e'⟩ | ⟨t, ht, e'⟩
    · exact Or.inl ⟨(c.1, G ∘ c.2),
        by rw [← List.map_append]; exact List.mem_map.2 ⟨c, hc, rfl⟩, congrArg G e'⟩
    · exact Or.inr ⟨t, ht, congrArg G e'⟩
  have hcoupon : ∀ c, ∀ x ∈ unitSquare, (E.plaque c x).2.2 ∉ Icc p q := fun c x hx hz => by
    obtain ⟨w, hw, -, hwq⟩ := hM.exists_square c
    refine P.turn_coupon h i hw ⟨x, hx⟩ ?_
    rw [htimes, (hwq ⟨x, hx⟩).2]
    exact ⟨hz, (E.plaque_mem_openCube c x hx).2⟩
  obtain ⟨hstep, hdouble⟩ := exists_turnBandStep hA hB h0 hpq h1 h
    (by cases h <;> simpa [hp, hq] using hnear) hlines hap ht₀
    (fun t ht => by rw [hd t ⟨ht.1, ht.2.le.trans ht₀.2.le⟩]; exact hup t ht)
    (fun t ht => by rw [hd t ⟨ht₀.1.le.trans ht.1.le, ht.2⟩]; exact hdown t ht)
    (by simpa only [Function.comp_apply, hht] using hsec)
    (fun t ht => by rw [hd t ht]; exact (hall t ht).1)
    (by rw [Function.comp_apply, hM.height, hstart]; cases h <;> simp [hp, hq])
    (by rw [Function.comp_apply, hM.height, hend]; cases h <;> simp [hp, hq])
    (by
      rw [Function.comp_apply, hM.height]
      cases h <;> simp [hp, hq, runEnd, outward] at htop hlt ⊢ <;> constructor <;> linarith)
    (fun c hc t ht => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      obtain ⟨hz, hlo, -⟩ := apex_between hn h i ht
      simp only [Function.comp_apply, hM.height]
      exact (hM.lt_iff _ _ (hheight d (List.mem_append_left _ hd) _ hz)).2 (hlo d hd))
    (fun c hc t ht => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      obtain ⟨hz, -, hhi⟩ := apex_between hn h i ht
      simp only [Function.comp_apply, hM.height]
      exact (hM.lt_iff _ _ (hheight d (List.mem_append_right _ hd) _ hz).symm).2 (hhi d hd))
    (fun z hz h01 => by
      have key : ∀ z', z' = P.step h i (regionOrder g).length ∨ z' = P.runEnd h i →
          z' ∈ Ioo (0 : ℝ) 1 → IsSteepLevel E z' := fun z' hz' h' => by
        rcases hz' with rfl | rfl
        · exact hM.steep _ (hsteep h i _ le_rfl)
        · fin_cases i
          · have e : P.runEnd h 0 = P.step h 1 0 := by
              rw [P.step_zero]
              cases h <;> rfl
            show IsSteepLevel E (P.runEnd h 0)
            rw [e]
            exact hM.steep _ (hsteep h 1 0 (Nat.zero_le _))
          · cases h <;> simp [runEnd] at h'
      refine key z ?_ h01
      cases h <;> simp [hp, hq] at hz ⊢ <;> tauto)
    (fun r s hs hz => hM.annular_eq_false hann hs (hout hz)) hopen hcoupon
  refine ⟨fun W hW => ?_, hdouble, hcoupon⟩
  have := hstep W hW
  simpa only [List.map_map, Function.comp_def, P.map_fst_turnLeft,
    P.map_fst_outerSide] using this

end IsRunMove

end FurtherProofs.Orbifold.StairPicture

end
