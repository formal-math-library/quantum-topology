/-
The rows of the two-point drawing at four heights.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Heights

/-!
# The rows of the two-point drawing

Between the events of the two-point drawing four heights are chosen. At each, the strokes through
it are listed from left to right with the side to which they run.

## Main definitions

* `DefectTQFT.TwoPointDisc.IsRow`: the strokes through a height, in their order.

## Main results

* `DefectTQFT.TwoPointDisc.exists_rows`: the four rows and the turns between them.
-/

open Set Real

noncomputable section

namespace DefectTQFT.TwoPointDisc

/-- The list `w` gives the strokes at the height `c` from left to right, `true` where the stroke
runs downwards in the disc. -/
def IsRow (c : ℝ) {n : ℕ} (w : Fin n → Fin 4 × Bool) : Prop :=
  ∃ s : Fin n → ℝ, (∀ k, s k ∈ Icc (0 : ℝ) 1 ∧ strokeHeight (w k).1 (s k) = c) ∧
    StrictMono (fun k => (stroke capParam (w k).1 (s k)).1) ∧
    (∀ k, if (w k).2 then deriv (strokeHeight (w k).1) (s k) < 0
      else 0 < deriv (strokeHeight (w k).1) (s k)) ∧
    ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, strokeHeight i u = c → ∃ k, i = (w k).1 ∧ u = s k

theorem strictAntiOn_strokeHeight {i : Fin 4} {p q : ℝ}
    (h : ∀ u ∈ Ioo p q, deriv (strokeHeight i) u < 0) : StrictAntiOn (strokeHeight i) (Icc p q) :=
  strictAntiOn_of_deriv_neg (convex_Icc p q) (contDiff_strokeHeight i).continuous.continuousOn
    (by rwa [interior_Icc])

theorem strictMonoOn_strokeHeight {i : Fin 4} {p q : ℝ}
    (h : ∀ u ∈ Ioo p q, 0 < deriv (strokeHeight i) u) : StrictMonoOn (strokeHeight i) (Icc p q) :=
  strictMonoOn_of_deriv_pos (convex_Icc p q) (contDiff_strokeHeight i).continuous.continuousOn
    (by rwa [interior_Icc])

theorem exists_crossing {i : Fin 4} {p q c : ℝ} (hpq : p ≤ q)
    (h : c ∈ Ioo (strokeHeight i q) (strokeHeight i p) ∨
      c ∈ Ioo (strokeHeight i p) (strokeHeight i q)) :
    ∃ u ∈ Ioo p q, strokeHeight i u = c := by
  rcases h with h | h
  · exact intermediate_value_Ioo' hpq (contDiff_strokeHeight i).continuous.continuousOn h
  · exact intermediate_value_Ioo hpq (contDiff_strokeHeight i).continuous.continuousOn h

theorem fst_leg_nonneg (b : Bool) (s : ℝ) :
    0 ≤ (legPt capParam b s).1 := by
  refine mul_nonneg (sqrt_nonneg _) (cos_nonneg_of_mem_Icc ?_)
  cases b
  exacts [southAngle_mem_half _, northAngle_mem_half _]

theorem fst_inner_arc_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < (arcPt true s).1 := by
  refine mul_pos (sqrt_pos.2 (radiusSq_pos_of_nonneg le_rfl (sin_sq_mem _))) (cos_pos_of_mem_Ioo ?_)
  have hm := arcAngle_mem true hs
  simp only [arcEnds, if_true, mem_Icc] at hm
  exact ⟨by linarith [neg_pi_div_two_lt_arctan (1 / 10 : ℝ)],
    by linarith [arctan_lt_pi_div_two (11 / 10 : ℝ)]⟩

/-- An arc is left of a leg at the same height. -/
theorem fst_arc_lt_leg (b b' : Bool) {u v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (h : (arcPt b u).2 = (legPt capParam b' v).2) (hne : (arcPt b u).2 ≠ 0) :
    (arcPt b u).1 < (legPt capParam b' v).1 :=
  fst_lt_of_snd_eq le_rfl (capLeg_mem b' hv).2.1 (capLeg_mem b' hv).2.2 h hne (fst_leg_nonneg b' v)

/-- Of two points of a leg at one height the earlier is on the right. -/
theorem fst_leg_lt (b : Bool) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (huv : v < u) (h : (legPt capParam b u).2 = (legPt capParam b v).2)
    (hne : (legPt capParam b u).2 ≠ 0) : (legPt capParam b u).1 < (legPt capParam b v).1 :=
  fst_lt_of_snd_eq (capLeg_mem b hu).2.1.le (strictAnti_capLeg b huv) (capLeg_mem b hv).2.2 h hne
    (fst_leg_nonneg b v)

theorem strictMono_three {f : Fin 3 → ℝ} (h : f 0 < f 1) (h' : f 1 < f 2) : StrictMono f :=
  Fin.strictMono_iff_lt_succ.2 fun k => by fin_cases k <;> assumption

theorem strictMono_four {f : Fin 4 → ℝ} (h : f 0 < f 1) (h' : f 1 < f 2) (h'' : f 2 < f 3) :
    StrictMono f :=
  Fin.strictMono_iff_lt_succ.2 fun k => by fin_cases k <;> assumption

theorem strokeHeight_ends :
    (strokeHeight 0 0 = 11 / 40 ∧ strokeHeight 1 0 = -(11 / 40) ∧
      strokeHeight 2 0 = 11 / 200 ∧ strokeHeight 3 0 = -(1 / 200)) ∧
    strokeHeight 0 1 = 13 / 200 ∧ strokeHeight 1 1 = 1 / 200 ∧
      strokeHeight 2 1 = 1 / 200 ∧ strokeHeight 3 1 = 13 / 200 := by
  have hR : √(radiusSq capParam 1) = 11 / 40 := by
    rw [radiusSq_capParam, sqrt_sq (by norm_num)]
  obtain ⟨a0, a1, a2, a3⟩ := stroke_zero (L := capParam) capParam_mem.1.le
  obtain ⟨b0, b1, b2, b3⟩ := stroke_one (L := capParam) (by linarith [capParam_mem.1])
  simp only [strokeHeight, a0, a1, a2, a3, b0, b1, b2, b3, hR, squarePt, squareHeight]
  norm_num

/-- **The rows between the events.** The heights are `1/10`, `3/100`, a height `c` between the
square and the turn of the lower leg, and `-1/20`. The only turns are one above `1/10`, one
between `c` and `3/100`, and one below `-1/20`. -/
theorem exists_rows : ∃ c ∈ Ioo (1 / 200 : ℝ) (1 / 50),
    IsRow (1 / 10) ![((3 : Fin 4), false), (3, true), (0, true)] ∧
    IsRow (3 / 100) ![((3 : Fin 4), false), (2, true)] ∧
    IsRow c ![((3 : Fin 4), false), (2, true), (1, true), (1, false)] ∧
    IsRow (-(1 / 20)) ![((3 : Fin 4), false), (3, true), (1, false)] ∧
    ∃ sU sA sB : ℝ, (c < strokeHeight 1 sU ∧ strokeHeight 1 sU < 1 / 50) ∧
      1 / 10 < strokeHeight 3 sB ∧ strokeHeight 3 sA < -(1 / 20) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, deriv (strokeHeight i) s = 0 →
        (i = 1 ∧ s = sU) ∨ (i = 3 ∧ s = sA) ∨ (i = 3 ∧ s = sB)) ∧
      deriv (deriv (strokeHeight 1)) sU ≠ 0 ∧ deriv (deriv (strokeHeight 3)) sA ≠ 0 ∧
        deriv (deriv (strokeHeight 3)) sB ≠ 0 := by
  obtain ⟨sU, sA, sB, ⟨hU0, hU1⟩, ⟨hA0, hAB, hB1⟩, hfall, hup, hdown,
    ⟨hzU, hnU, hyU, hyU'⟩, h3, ⟨hzA, hnA, hyA⟩, ⟨hzB, hnB, hyB⟩⟩ := exists_profile
  obtain ⟨⟨e0, e1, e2, e3⟩, f0, f1, f2, f3⟩ := strokeHeight_ends
  have hY := one_tenth_lt_loopHeight
  set Y := loopHeight 1
  have d0 := strictAntiOn_strokeHeight (i := 0) (p := 0) (q := 1)
    fun u hu => (hfall u (Ioo_subset_Icc_self hu)).1
  have d2 := strictAntiOn_strokeHeight (i := 2) (p := 0) (q := 1)
    fun u hu => (hfall u (Ioo_subset_Icc_self hu)).2
  have m1 := strictMonoOn_strokeHeight (i := 1) (p := 0) (q := sU)
    fun u hu => hup u (Ioo_subset_Ico_self hu)
  have d1 := strictAntiOn_strokeHeight (i := 1) (p := sU) (q := 1)
    fun u hu => hdown u (Ioo_subset_Ioc_self hu)
  have p3a := strictAntiOn_strokeHeight (i := 3) (p := 0) (q := sA)
    fun u hu => ((h3 u ⟨hu.1.le, by linarith [hu.2]⟩).1 (Or.inl hu.2)).1
  have p3b := strictMonoOn_strokeHeight (i := 3) (p := sA) (q := sB)
    fun u hu => ((h3 u ⟨by linarith [hu.1], by linarith [hu.2]⟩).2 hu).1
  have p3c := strictAntiOn_strokeHeight (i := 3) (p := sB) (q := 1)
    fun u hu => ((h3 u ⟨by linarith [hu.1], hu.2.le⟩).1 (Or.inr hu.1)).1
  -- the bounds of the pieces
  have r0 : ∀ u ∈ Icc (0 : ℝ) 1, 13 / 200 ≤ strokeHeight 0 u := fun u hu =>
    f0.ge.trans (d0.antitoneOn hu (right_mem_Icc.2 zero_le_one) hu.2)
  have r1 : ∀ u ∈ Icc (0 : ℝ) 1, strokeHeight 1 u ≤ strokeHeight 1 sU := fun u hu => by
    rcases le_total u sU with h | h
    · exact m1.monotoneOn ⟨hu.1, h⟩ (right_mem_Icc.2 hU0.le) h
    · exact d1.antitoneOn (left_mem_Icc.2 hU1.le) ⟨h, hu.2⟩ h
  have r1' : ∀ u ∈ Icc sU 1, 1 / 200 ≤ strokeHeight 1 u := fun u hu =>
    f1.ge.trans (d1.antitoneOn hu (right_mem_Icc.2 hU1.le) hu.2)
  have r2 : ∀ u ∈ Icc (0 : ℝ) 1, 1 / 200 ≤ strokeHeight 2 u ∧ strokeHeight 2 u ≤ 11 / 200 :=
    fun u hu => ⟨f2.ge.trans (d2.antitoneOn hu (right_mem_Icc.2 zero_le_one) hu.2),
      (d2.antitoneOn (left_mem_Icc.2 zero_le_one) hu hu.1).trans e2.le⟩
  have r3a : ∀ u ∈ Icc 0 sA, strokeHeight 3 u ≤ -(1 / 200) := fun u hu =>
    (p3a.antitoneOn (left_mem_Icc.2 hA0.le) hu hu.1).trans e3.le
  have r3c : ∀ u ∈ Icc sB 1, 13 / 200 ≤ strokeHeight 3 u := fun u hu =>
    f3.ge.trans (p3c.antitoneOn hu (right_mem_Icc.2 hB1.le) hu.2)
  have split3 : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
      u ∈ Icc 0 sA ∨ u ∈ Icc sA sB ∨ u ∈ Icc sB 1 := fun {u} hu => by
    rcases le_total u sA with h | h
    · exact Or.inl ⟨hu.1, h⟩
    rcases le_total u sB with h' | h'
    exacts [Or.inr (Or.inl ⟨h, h'⟩), Or.inr (Or.inr ⟨h', hu.2⟩)]
  -- the piece around the back at the left, met once at each height
  have left : ∀ {h : ℝ}, h ∈ Ioo (-(3 / 50)) (11 / 100) → h ≤ 1 / 10 → ∃ a ∈ Ioo sA sB,
      (a ∈ Icc (0 : ℝ) 1 ∧ strokeHeight 3 a = h) ∧ 0 < deriv (strokeHeight 3) a ∧
      (stroke capParam 3 a).1 < 0 ∧ ∀ u ∈ Icc sA sB, strokeHeight 3 u = h → u = a := by
    intro h hh hh'
    by_cases hlow : -Y < h
    · obtain ⟨a, ha, hya⟩ := exists_crossing (i := 3) hAB.le
        (Or.inr (show h ∈ Ioo (strokeHeight 3 sA) (strokeHeight 3 sB) from
          ⟨hyA ▸ hlow, hyB ▸ lt_of_le_of_lt hh' hY⟩))
      have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
      obtain ⟨h1, h2⟩ := (h3 a ha01).2 ha
      exact ⟨a, ha, ⟨ha01, hya⟩, h1, h2,
        fun u hu hyu => p3b.injOn hu (Ioo_subset_Icc_self ha) (hyu.trans hya.symm)⟩
    · linarith [hh.1]
  obtain ⟨c, hcU, hc⟩ : ∃ c, c < strokeHeight 1 sU ∧ 1 / 200 < c := by
    obtain ⟨c, h1, h2⟩ := exists_between hyU
    exact ⟨c, h2, h1⟩
  refine ⟨c, ⟨hc, hcU.trans hyU'⟩, ?_, ?_, ?_, ?_, sU, sA, sB, ⟨hcU, hyU'⟩, hyB ▸ hY,
    hyA ▸ by linarith, fun i s hs h0 => ?_, hnU, hnA, hnB⟩
  · obtain ⟨a, -, hya, ha', hxa, hua⟩ := left (h := 1 / 10) ⟨by norm_num, by norm_num⟩ le_rfl
    obtain ⟨b, hb, hyb⟩ := exists_crossing (i := 3) hB1.le (c := 1 / 10)
      (Or.inl ⟨by rw [f3]; norm_num, hyB ▸ hY⟩)
    obtain ⟨d, hd, hyd⟩ := exists_crossing (i := 0) zero_le_one (c := 1 / 10)
      (Or.inl ⟨by rw [f0]; norm_num, by rw [e0]; norm_num⟩)
    have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], hb.2.le⟩
    obtain ⟨hb', hxb⟩ := (h3 b hb01).1 (Or.inr hb.1)
    refine ⟨![a, b, d], ?_, strictMono_three (hxa.trans hxb) ?_, ?_, fun i u hu hyu => ?_⟩
    · intro k
      fin_cases k
      exacts [hya, ⟨hb01, hyb⟩, ⟨Ioo_subset_Icc_self hd, hyd⟩]
    · exact fst_arc_lt_leg false true (Ioo_subset_Icc_self hd) (hyb.trans hyd.symm)
        (hyb.trans_ne (by norm_num))
    · intro k
      fin_cases k
      exacts [ha', hb', (hfall d (Ioo_subset_Icc_self hd)).1]
    · rcases fin_four_eq i with rfl | rfl | rfl | rfl
      · exact ⟨2, rfl, d0.injOn hu (Ioo_subset_Icc_self hd) (hyu.trans hyd.symm)⟩
      · linarith [r1 u hu]
      · linarith [r2 u hu]
      · rcases split3 hu with h | h | h
        · linarith [r3a u h]
        · exact ⟨0, rfl, hua u h hyu⟩
        · exact ⟨1, rfl, p3c.injOn h (Ioo_subset_Icc_self hb) (hyu.trans hyb.symm)⟩
  · obtain ⟨a, -, hya, ha', hxa, hua⟩ := left (h := 3 / 100) ⟨by norm_num, by norm_num⟩
      (by norm_num)
    obtain ⟨n, hn, hyn⟩ := exists_crossing (i := 2) zero_le_one (c := 3 / 100)
      (Or.inl ⟨by rw [f2]; norm_num, by rw [e2]; norm_num⟩)
    refine ⟨![a, n], ?_, Fin.strictMono_iff_lt_succ.2 fun k => ?_, ?_, fun i u hu hyu => ?_⟩
    · intro k
      fin_cases k
      exacts [hya, ⟨Ioo_subset_Icc_self hn, hyn⟩]
    · fin_cases k
      exact hxa.trans (fst_inner_arc_pos (Ioo_subset_Icc_self hn))
    · intro k
      fin_cases k
      exacts [ha', (hfall n (Ioo_subset_Icc_self hn)).2]
    · rcases fin_four_eq i with rfl | rfl | rfl | rfl
      · linarith [r0 u hu]
      · linarith [r1 u hu]
      · exact ⟨1, rfl, d2.injOn hu (Ioo_subset_Icc_self hn) (hyu.trans hyn.symm)⟩
      · rcases split3 hu with h | h | h
        · linarith [r3a u h]
        · exact ⟨0, rfl, hua u h hyu⟩
        · linarith [r3c u h]
  · obtain ⟨a, -, hya, ha', hxa, hua⟩ := left (h := c) ⟨by linarith, by linarith⟩ (by linarith)
    obtain ⟨n, hn, hyn⟩ := exists_crossing (i := 2) zero_le_one (c := c)
      (Or.inl ⟨by rw [f2]; exact hc, by rw [e2]; linarith⟩)
    obtain ⟨p, hp, hyp⟩ := exists_crossing (i := 1) hU1.le (c := c)
      (Or.inl ⟨by rw [f1]; exact hc, hcU⟩)
    obtain ⟨q, hq, hyq⟩ := exists_crossing (i := 1) hU0.le (c := c)
      (Or.inr ⟨by rw [e1]; linarith, hcU⟩)
    have hp01 : p ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2.le⟩
    have hq01 : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le, by linarith [hq.2]⟩
    refine ⟨![a, n, p, q], ?_, strictMono_four (hxa.trans (fst_inner_arc_pos
      (Ioo_subset_Icc_self hn))) ?_ ?_, ?_, fun i u hu hyu => ?_⟩
    · intro k
      fin_cases k
      exacts [hya, ⟨Ioo_subset_Icc_self hn, hyn⟩, ⟨hp01, hyp⟩, ⟨hq01, hyq⟩]
    · exact fst_arc_lt_leg true false hp01 (hyn.trans hyp.symm) (hyn.trans_ne (by linarith))
    · exact fst_leg_lt false hp01 hq01 (hq.2.trans hp.1) (hyp.trans hyq.symm)
        (hyp.trans_ne (by linarith))
    · intro k
      fin_cases k
      exacts [ha', (hfall n (Ioo_subset_Icc_self hn)).2, hdown p ⟨hp.1, hp.2.le⟩,
        hup q ⟨hq.1.le, hq.2⟩]
    · rcases fin_four_eq i with rfl | rfl | rfl | rfl
      · linarith [r0 u hu]
      · rcases le_total u sU with h | h
        · exact ⟨3, rfl, m1.injOn ⟨hu.1, h⟩ (Ioo_subset_Icc_self hq) (hyu.trans hyq.symm)⟩
        · exact ⟨2, rfl, d1.injOn ⟨h, hu.2⟩ (Ioo_subset_Icc_self hp) (hyu.trans hyp.symm)⟩
      · exact ⟨1, rfl, d2.injOn hu (Ioo_subset_Icc_self hn) (hyu.trans hyn.symm)⟩
      · rcases split3 hu with h | h | h
        · linarith [r3a u h]
        · exact ⟨0, rfl, hua u h hyu⟩
        · linarith [r3c u h]
  · obtain ⟨a, -, hya, ha', hxa, hua⟩ := left (h := -(1 / 20)) ⟨by norm_num, by norm_num⟩
      (by norm_num)
    obtain ⟨b, hb, hyb⟩ := exists_crossing (i := 3) hA0.le (c := -(1 / 20))
      (Or.inl ⟨by rw [hyA]; linarith, by rw [e3]; norm_num⟩)
    obtain ⟨q, hq, hyq⟩ := exists_crossing (i := 1) hU0.le (c := -(1 / 20))
      (Or.inr ⟨by rw [e1]; norm_num, by linarith⟩)
    have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, by linarith [hb.2]⟩
    have hq01 : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le, by linarith [hq.2]⟩
    obtain ⟨hb', hxb⟩ := (h3 b hb01).1 (Or.inl hb.2)
    refine ⟨![a, b, q], ?_, strictMono_three (hxa.trans hxb) ?_, ?_, fun i u hu hyu => ?_⟩
    · intro k
      fin_cases k
      exacts [hya, ⟨hb01, hyb⟩, ⟨hq01, hyq⟩]
    · exact fst_arc_lt_leg false false hq01 (hyb.trans hyq.symm) (hyb.trans_ne (by norm_num))
    · intro k
      fin_cases k
      exacts [ha', hb', hup q ⟨hq.1.le, hq.2⟩]
    · rcases fin_four_eq i with rfl | rfl | rfl | rfl
      · linarith [r0 u hu]
      · rcases le_total u sU with h | h
        · exact ⟨2, rfl, m1.injOn ⟨hu.1, h⟩ (Ioo_subset_Icc_self hq) (hyu.trans hyq.symm)⟩
        · linarith [r1' u ⟨h, hu.2⟩]
      · linarith [r2 u hu]
      · rcases split3 hu with h | h | h
        · exact ⟨1, rfl, p3a.injOn h (Ioo_subset_Icc_self hb) (hyu.trans hyb.symm)⟩
        · exact ⟨0, rfl, hua u h hyu⟩
        · linarith [r3c u h]
  · rcases fin_four_eq i with rfl | rfl | rfl | rfl
    · exact absurd h0 (hfall s hs).1.ne
    · rcases lt_trichotomy s sU with h | h | h
      · exact absurd h0 (hup s ⟨hs.1, h⟩).ne'
      · exact Or.inl ⟨rfl, h⟩
      · exact absurd h0 (hdown s ⟨h, hs.2⟩).ne
    · exact absurd h0 (hfall s hs).2.ne
    · rcases lt_trichotomy s sA with h | h | h
      · exact absurd h0 ((h3 s hs).1 (Or.inl h)).1.ne
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
      rcases lt_trichotomy s sB with h' | h' | h'
      · exact absurd h0 ((h3 s hs).2 ⟨h, h'⟩).1.ne'
      · exact Or.inr (Or.inr ⟨rfl, h'⟩)
      · exact absurd h0 ((h3 s hs).1 (Or.inr h')).1.ne

end DefectTQFT.TwoPointDisc

end
