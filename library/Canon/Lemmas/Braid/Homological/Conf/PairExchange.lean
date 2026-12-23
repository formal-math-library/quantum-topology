import Canon.Lemmas.Braid.Homological.Conf.RayExchange

/-!
# The half twist on the classes of rays: rays at both exchanged punctures

Let `F` be the lift of the half twist `σ_i` that fixes a point above boundary points and let `J`
choose both `i` and `i + 1`.  The two parallel rays at one puncture give a class `P` with
`F^* G J = P + (qt)^* (P - G J)`, where `G J` is the class of the rays below the punctures `J k`
and `qt` adds one turn to both logarithms.  So at `qt = -1` the class `G J` is invariant.

## Main results

* `Braid.Config.lift_comp_rayClass_of_both`, with `P` on the left of the midpoint or at most a
  quarter unit right of it.
-/

open CategoryTheory Set Metric Function AlgebraicTopology UnorderedConfigurationSpace

namespace Braid

namespace Config

variable {n m : ℕ} (R : Type) [CommRing R]

/-- Pieces beside the two punctures have points with different real parts. -/
theorem re_lt_of_mem_halfRegion {i : Fin (n - 1)} {z w : ℂ} (hz : z ∈ leftHalfRegion i)
    (hw : w ∈ rightHalfRegion i) : z.re < w.re := by
  have h1 := hz.2.2
  have h2 := hw.2.1
  rw [twistCoord_re] at h1 h2
  nlinarith [n.cast_nonneg (α := ℝ)]

/-- The branch `lowerLog` on the product of the two half strips. -/
theorem isSepBranch_halfRegion (i : Fin (n - 1)) :
    IsSepBranch (leftHalfRegion i) (rightHalfRegion i) lowerSep :=
  isSepBranch_lowerSep fun _ hz _ hw => (re_lt_of_mem_halfRegion hz hw).ne'

/-- **A left window and a right window give the rays below both punctures.** -/
theorem TwistSetting.classOf_left_right (S : TwistSetting n m) (hne : S.fstIdx ≠ S.sndIdx)
    (h0 : (S.strand S.fstIdx : ℕ) = S.left) (h1 : (S.strand S.sndIdx : ℕ) = S.left + 1)
    (X : ActivePair S.left) {a b c a' b' c' : ℝ}
    (ha : -(Real.pi / 2) - angleTol n ≤ a) (hac : a < c) (hcb : c < b)
    (hb : b ≤ -(Real.pi / 2) + angleTol n) (hb0 : b ≤ -(Real.pi / 2))
    (ha' : -(Real.pi / 2) - angleTol n ≤ a') (hac' : a' < c') (hcb' : c' < b')
    (hb' : b' ≤ -(Real.pi / 2) + angleTol n) (ha0 : -(Real.pi / 2) ≤ a')
    (hfst : X.fst = leftPiece S.left a b c ha hac hcb hb)
    (hsnd : X.snd = rightPiece S.left a' b' c' ha' hac' hcb' hb')
    (hS : ∀ z ∈ leftHalfRegion S.left, ∀ w ∈ rightHalfRegion S.left, X.sep z w = lowerSep z w) :
    S.classOf X R = rayClass R S.strand S.injective_strand := by
  have := angleTol_lt n
  let H : ActivePair S.left :=
    ⟨leftHalfPiece S.left, rightHalfPiece S.left, leftHalfRegion_subset_activeStrip S.left,
      rightHalfRegion_subset_activeStrip S.left, disjoint_halfRegion S.left, lowerSep,
      isSepBranch_halfRegion S.left⟩
  let H' : ActivePair S.left :=
    ⟨leftHalfRayPiece S.left c (ha.trans hac.le) (hcb.trans_le hb0),
      rightHalfRayPiece S.left c' (ha0.trans_lt hac') (hcb'.le.trans hb'),
      leftHalfRegion_subset_activeStrip S.left, rightHalfRegion_subset_activeStrip S.left,
      disjoint_halfRegion S.left, lowerSep, isSepBranch_halfRegion S.left⟩
  let G : ActivePair S.left :=
    ⟨stripPiece (S.strand S.fstIdx), stripPiece (S.strand S.sndIdx),
      stripPiece_subset_activeStrip_left h0, stripPiece_subset_activeStrip_right h1,
      disjoint_stripPiece (S.injective_strand.ne hne), lowerSep,
      isSepBranch_lowerSep fun _ hz _ hw =>
        re_ne_of_mem_stripPiece (S.injective_strand.ne hne) hz hw⟩
  have e1 : S.classOf X R = S.classOf H' R := by
    refine S.classOf_eq_of_shrinks R ?_ ?_ fun z hz w hw _ _ => ?_
    · rw [hfst]
      exact leftPiece_shrinks_leftHalfRayPiece S.left ha hac hcb hb hb0
    · rw [hsnd]
      exact rightPiece_shrinks_rightHalfRayPiece S.left ha' hac' hcb' hb' ha0
    · rw [hfst] at hz
      rw [hsnd] at hw
      exact hS z (re_neg_of_mem_leftRegion S.left (by linarith) (hac.le.trans hcb.le) hb0 hz) w
        (re_pos_of_mem_rightRegion S.left ha0 (hac'.le.trans hcb'.le) (by linarith) hw)
  have e2 : S.classOf H' R = S.classOf H R :=
    S.classOf_eq_of_sameSign R
      (leftHalfRayPiece_sameSign S.left (ha.trans hac.le) (hcb.trans_le hb0))
      (rightHalfRayPiece_sameSign S.left (ha0.trans_lt hac') (hcb'.le.trans hb'))
      fun _ _ _ _ _ _ => rfl
  have e3 : S.classOf G R = S.classOf H R :=
    S.classOf_eq_of_shrinks R (stripPiece_shrinks_leftHalfPiece S.left h0)
      (stripPiece_shrinks_rightHalfPiece S.left h1) fun _ _ _ _ _ _ => rfl
  rw [e1, e2, ← e3]
  refine S.classOf_eq_rayClass R G _ _ (fun k => ?_) rfl
  rcases eq_or_ne k S.fstIdx with rfl | hk
  · exact S.pieces_fst _
  rcases eq_or_ne k S.sndIdx with rfl | hk'
  · exact S.pieces_snd _ hne.symm
  exact S.pieces_of_ne _ hk hk'

variable {i : Fin (n - 1)}
  {F : C(LogCover.Total (funs (P := standardPunctures n) (n := m)),
    LogCover.Total (funs (P := standardPunctures n) (n := m)))}

/-- A point of the disc of the two punctures and a point of a window are centred at the second. -/
theorem isCentred_of_discPiece {z w : ℂ} (hz : ‖twistCoord n i z‖ < 1)
    (hw : (twistCoord n i w).im < 0 ∧ 1 < ‖twistCoord n i w‖) :
    LKCover.IsCentred (twistCoord n i z) (twistCoord n i w) :=
  ⟨hw.1, Or.inl (hz.trans hw.2)⟩

/-- The disc of the two punctures does not meet the windows. -/
theorem disjoint_discPiece {A : Piece n}
    (hA : ∀ z ∈ A.region, 1 < ‖twistCoord n i z‖) :
    Disjoint (discPiece i).region A.region :=
  Set.disjoint_left.2 fun z hz hz' => lt_asymm (hA z hz') (hz : ‖twistCoord n i z‖ < 1)

/-- The points of a left window are at most a quarter unit right of the midpoint. -/
theorem re_le_of_mem_leftRegion {a b : ℝ} (ha : -Real.pi ≤ a) (hab : a ≤ b)
    (hb : b ≤ -(Real.pi / 2) + angleTol n) {z : ℂ} (hn : ‖z‖ ≤ 1)
    (hz : z ∈ leftRegion n i a b) : (twistCoord n i z).re ≤ 1 / 4 := by
  obtain ⟨⟨him, hr, -, h2⟩, -⟩ := hz
  set u := twistCoord n i z
  have htol := angleTol_lt n
  have g := Ray.leftGraph_mem (ha.trans hab) ‖u‖
  rw [Ray.side_neg_iff g.1 (by linarith [Real.pi_pos]) him] at h2
  obtain ⟨h3, h4⟩ := Ray.arg_mem_of_im_neg him
  have hR : ‖u‖ ≤ 2 * ((n : ℝ) + 1) := norm_twistCoord_le i.isLt hn
  have hcos : Real.cos (Complex.arg u) ≤ angleTol n := by
    rw [← Real.sin_add_pi_div_two]
    rcases le_or_gt (Complex.arg u + Real.pi / 2) 0 with h | h
    · exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith)).trans (angleTol_pos n).le
    · exact (Real.sin_le h.le).trans (by linarith [g.2])
  have h5 : 2 * ((n : ℝ) + 1) * angleTol n = 1 / 4 := by
    rw [angleTol]
    field_simp
    ring
  rw [← Complex.norm_mul_cos_arg u, ← h5]
  refine (mul_le_mul_of_nonneg_left hcos (norm_nonneg u)).trans ?_
  exact mul_le_mul_of_nonneg_right hR (angleTol_pos n).le

/-- **Rays at both exchanged punctures.** -/
theorem lift_comp_rayClass_of_both (hF : IsTwistLift i F) (J : Fin m → Fin n)
    (hJ : Function.Injective J) (k₀ k₁ : Fin m) (hlt : k₀ < k₁)
    (hbet : ∀ k, ¬(k₀ < k ∧ k < k₁)) (h0 : (J k₀ : ℕ) = i) (h1 : (J k₁ : ℕ) = i + 1)
    (hJi : ∀ k, k ≠ k₀ → k ≠ k₁ → (J k : ℕ) ≠ i ∧ (J k : ℕ) ≠ i + 1) :
    ∃ D : PlanarSlots (standardPunctures n) m,
      (∀ k, k = k₀ ∨ k = k₁ → ∀ z ∈ D.region k, ‖z‖ ≤ 1 → (twistCoord n i z).re ≤ 1 / 4) ∧
      coverMap R F ≫ rayClass R J hJ = D.toSlotData.chart.localClass R m +
        coverMap R (LogCover.deckMap ![1, 1]) ≫
          (D.toSlotData.chart.localClass R m - rayClass R J hJ) := by
  obtain ⟨x₀, w₀, hw₀, hx₀, hFx⟩ := hF.exists_fixed
  let S : TwistSetting n m := ⟨J, hJ, i, k₀, k₁, hlt.le, hJi⟩
  have := angleTol_lt n
  have hmono := rayAngle_strictMono n
  have hA : ∀ k : ℝ, -8 ≤ k → k ≤ 8 → -(Real.pi / 2) - angleTol n ≤ rayAngle n k :=
    fun k h h' => (rayAngle_bounds n h h').1
  have hB : ∀ k : ℝ, -8 ≤ k → k ≤ 8 → rayAngle n k ≤ -(Real.pi / 2) + angleTol n :=
    fun k h h' => (rayAngle_bounds n h h').2
  have hzero := rayAngle_zero n
  have lo : ∀ k : ℝ, -8 ≤ k → k ≤ 8 → -Real.pi < rayAngle n k ∧ rayAngle n k < 0 :=
    fun k h h' => rayAngle_mem n h h'
  -- the windows
  let Rm := rightPiece i (rayAngle n (-5)) (rayAngle n 0) (rayAngle n (-2))
    (hA (-5) (by norm_num) (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num))
    (hB 0 (by norm_num) (by norm_num))
  let Rp := rightPiece i (rayAngle n 0) (rayAngle n 5) (rayAngle n 2)
    (hA 0 (by norm_num) (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num))
    (hB 5 (by norm_num) (by norm_num))
  let Lm := leftPiece i (rayAngle n (-5)) (rayAngle n 0) (rayAngle n (-2))
    (hA (-5) (by norm_num) (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num))
    (hB 0 (by norm_num) (by norm_num))
  let Lp := leftPiece i (rayAngle n 0) (rayAngle n 5) (rayAngle n 2)
    (hA 0 (by norm_num) (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num))
    (hB 5 (by norm_num) (by norm_num))
  let W0 := leftPiece i (rayAngle n (-5)) (rayAngle n 5) (rayAngle n 2)
    (hA (-5) (by norm_num) (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num))
    (hB 5 (by norm_num) (by norm_num))
  let W1 := leftPiece i (rayAngle n (-5)) (rayAngle n 5) (rayAngle n (-2))
    (hA (-5) (by norm_num) (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num))
    (hB 5 (by norm_num) (by norm_num))
  let CR := cutPiece i (rayAngle n (-7)) (rayAngle n 0)
  let CL := cutPiece i (rayAngle n 0) (rayAngle n 7)
  -- centred pairs
  have cRp : ∀ z ∈ CR.region, ∀ w ∈ Rp.region,
      z ≠ w ∧ LKCover.IsCentred (twistCoord n i z) (twistCoord n i w) := fun z hz w hw =>
    isCentred_of_cutDomain_rightRegion i (lo 0 (by norm_num) (by norm_num)).1.le le_rfl
      (hmono (by norm_num)).le (lo 5 (by norm_num) (by norm_num)).2.le
      (lo 0 (by norm_num) (by norm_num)).2 hz hw
  have cLm : ∀ z ∈ CL.region, ∀ w ∈ Lm.region,
      z ≠ w ∧ LKCover.IsCentred (twistCoord n i z) (twistCoord n i w) := fun z hz w hw =>
    isCentred_of_cutDomain_leftRegion i (lo (-5) (by norm_num) (by norm_num)).1.le
      (hmono (by norm_num)).le le_rfl (lo 0 (by norm_num) (by norm_num)).1
      (lo 0 (by norm_num) (by norm_num)).2.le hz hw
  have sLp : Lp.region ⊆ CL.region :=
    leftRegion_subset_cutDomain i (lo 5 (by norm_num) (by norm_num)).1.le (hmono (by norm_num)).le
      (lo 7 (by norm_num) (by norm_num)).2.le
  have sR57 : ∀ {c : ℝ} {hac : rayAngle n 5 < c} {hcb : c < rayAngle n 7},
      (rightPiece i (rayAngle n 5) (rayAngle n 7) c (hA 5 (by norm_num) (by norm_num)) hac hcb
        (hB 7 (by norm_num) (by norm_num))).region ⊆ CL.region := fun {c hac hcb} =>
    rightRegion_subset_cutDomain i (lo 0 (by norm_num) (by norm_num)).1.le (hmono (by norm_num)).le
      (lo 5 (by norm_num) (by norm_num)).2.le
  -- the data
  let pairW : ∀ W : Piece n, (W.region ⊆ activeStrip n i) →
      (∀ w ∈ W.region, (twistCoord n i w).im < 0 ∧ 1 < ‖twistCoord n i w‖) →
      ∀ E : Piece n, E.region = (discPiece i).region → ActivePair i := fun W hW hW' E hE =>
    { fst := E
      snd := W
      fst_subset := hE ▸ discPiece_subset_activeStrip i
      snd_subset := hW
      disjoint_regions := hE ▸ disjoint_discPiece fun z hz => (hW' z hz).2
      sep := centredSep n i
      isSepBranch_sep := isSepBranch_centredSep i fun z hz w hw =>
        isCentred_of_discPiece (i := i) (hE ▸ hz : z ∈ (discPiece i).region) (hW' w hw) }
  let XR := pairW Rp inter_subset_right (fun w hw => ⟨hw.1.1, hw.1.2.1⟩) (discPiece i) rfl
  let XLn := pairW Lp inter_subset_right (fun w hw => ⟨hw.1.1, hw.1.2.1⟩) (discPiece i).neg rfl
  let XL := pairW Lp inter_subset_right (fun w hw => ⟨hw.1.1, hw.1.2.1⟩) (discPiece i) rfl
  let XL0 := pairW W0 inter_subset_right (fun w hw => ⟨hw.1.1, hw.1.2.1⟩) (discPiece i) rfl
  let XL1 := pairW W1 inter_subset_right (fun w hw => ⟨hw.1.1, hw.1.2.1⟩) (discPiece i) rfl
  let XLm := pairW Lm inter_subset_right (fun w hw => ⟨hw.1.1, hw.1.2.1⟩) (discPiece i) rfl
  let YR : ActivePair i :=
    ⟨CR, Rp, inter_subset_right, inter_subset_right,
      Set.disjoint_left.2 fun z hz hz' => (cRp z hz z hz').1 rfl, centredSep n i,
      isSepBranch_centredSep i fun z hz w hw => (cRp z hz w hw).2⟩
  let YL : ActivePair i :=
    ⟨CL, Lm, inter_subset_right, inter_subset_right,
      Set.disjoint_left.2 fun z hz hz' => (cLm z hz z hz').1 rfl, centredSep n i,
      isSepBranch_centredSep i fun z hz w hw => (cLm z hz w hw).2⟩
  let Pa : ActivePair i :=
    ⟨Lm, Lp, inter_subset_right, inter_subset_right,
      disjoint_leftRegion i (lo 0 (by norm_num) (by norm_num)).1.le le_rfl
        (lo 0 (by norm_num) (by norm_num)).2.le,
      swappedSep n i, isSepBranch_swappedSep i fun z hz w hw => (cLm w (sLp hw) z hz).2⟩
  -- the pull backs
  obtain ⟨hd1, hd2⟩ := pullback_disc (n := n) (i := i)
  obtain ⟨hp1, hp2⟩ := pullback_window (i := i) (a := rayAngle n 0) (b := rayAngle n 5)
    (c := rayAngle n 2) (hA 0 (by norm_num) (by norm_num)) (hmono (by norm_num))
    (hmono (by norm_num)) (hB 5 (by norm_num) (by norm_num))
  obtain ⟨hm1, hm2⟩ := pullback_window (i := i) (a := rayAngle n (-5)) (b := rayAngle n 0)
    (c := rayAngle n (-2)) (hA (-5) (by norm_num) (by norm_num)) (hmono (by norm_num))
    (hmono (by norm_num)) (hB 0 (by norm_num) (by norm_num))
  have himg : ∀ z : UnmarkedPoint (standardPunctures n), ∀ {a b : ℝ},
      ((pointMap (halfTwist n i) z).1 : ℂ) ∈ rightRegion n i a b →
        (Ray.halfTurn (twistCoord n i z.1)).im < 0 := fun z a b hz => by
    have h := hz.1.1
    rwa [show (pointMap (halfTwist n i) z).1 = (halfTwist n i).1 z.1 from rfl,
      twistCoord_halfTwist] at h
  have eR := S.lift_comp_classOf R (X := XLn) (X' := XR) hF.proj_eq hF.map_deck hw₀ hx₀ hFx 1
    hd1 (fun z hz _ => hd2 z hz) hp1 (fun z hz _ => hp2 z hz) fun _ z w hz hw => by
      have hne : z.1 ≠ w.1 := fun e => by
        have h1 : ‖twistCoord n i z.1‖ < 1 := hz
        have h2 : 1 < ‖twistCoord n i w.1‖ := hw.1.2.1
        rw [e] at h1
        linarith
      have hw' := himg w (hp1 w hw).1
      show centredSep n i z.1 w.1 + _ = centredSep n i (pointMap (halfTwist n i) z).1
        (pointMap (halfTwist n i) w).1
      rw [logChange_twistPath_comm i z.1 w.1 hne,
        logChange_twistPath_pair i z.1 w.1 fun s => ⟨(im_turn_neg hw.1.1 hw' s).1, Or.inl (by
          rw [norm_turn, norm_turn]
          exact (hz : ‖twistCoord n i z.1‖ < 1).trans hw.1.2.1)⟩]
      simp only [centredSep]
      show _ = 2 * pairLog n i ((halfTwist n i).1 z.1) ((halfTwist n i).1 w.1)
      ring
  have eP := S.lift_comp_classOf R (X := Pa)
    (X' := YR.withFst Rm (rightRegion_subset_cutDomain i (lo (-7) (by norm_num) (by norm_num)).1.le
      (hmono (by norm_num)).le (lo (-5) (by norm_num) (by norm_num)).2.le))
    hF.proj_eq hF.map_deck hw₀ hx₀ hFx 0
    (fun z hz => by
      obtain ⟨a1, a2, a3⟩ := hm1 z hz
      exact ⟨a1, a2, a3.trans (by simp [S])⟩)
    (fun z hz _ => hm2 z hz) hp1 (fun z hz _ => hp2 z hz) fun _ z w hz hw => by
      have hne : z.1 ≠ w.1 := fun e =>
        Set.disjoint_left.1 Pa.disjoint_regions hz (show (z.1 : ℂ) ∈ Lp.region by rw [e]; exact hw)
      have hz' := himg z (hm1 z hz).1
      have hw' := himg w (hp1 w hw).1
      have hzI : (pointMap (halfTwist n i) z).1 = (halfTwist n i).1 z.1 := rfl
      have hwI : (pointMap (halfTwist n i) w).1 = (halfTwist n i).1 w.1 := rfl
      have hzR : twistCoord n i (pointMap (halfTwist n i) z).1 ∈
          Ray.rightWindow (rayAngle n (-5)) (rayAngle n 0) := (hm1 z hz).1.1
      have hwR : twistCoord n i (pointMap (halfTwist n i) w).1 ∈
          Ray.rightWindow (rayAngle n 0) (rayAngle n 5) := (hp1 w hw).1.1
      rw [hzI, twistCoord_halfTwist] at hzR
      rw [hwI, twistCoord_halfTwist] at hwR
      have h0' := lo 0 (by norm_num) (by norm_num)
      have hl : ‖twistCoord n i z.1‖ ≤ ‖twistCoord n i w.1‖ →
          Complex.arg (twistCoord n i z.1) < Complex.arg (twistCoord n i w.1) := by
        intro hle
        obtain ⟨him, -, -, g2⟩ := hz.1
        obtain ⟨him', -, g1, -⟩ := hw.1
        rw [Ray.side_neg_iff (Ray.leftGraph_mem h0'.1.le _).1
          (by linarith [(Ray.leftGraph_mem h0'.1.le ‖twistCoord n i z.1‖).2]) him] at g2
        rw [Ray.side_pos_iff (Ray.leftGraph_mem h0'.1.le _).1
          (by linarith [(Ray.leftGraph_mem h0'.1.le ‖twistCoord n i w.1‖).2]) him'] at g1
        refine g2.trans_le (le_trans ?_ g1.le)
        unfold Ray.leftGraph
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by linarith))
        unfold Ray.ramp
        exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
      have hr : ‖twistCoord n i w.1‖ ≤ ‖twistCoord n i z.1‖ →
          Complex.arg (Ray.halfTurn (twistCoord n i z.1)) <
            Complex.arg (Ray.halfTurn (twistCoord n i w.1)) := by
        intro hle
        obtain ⟨him, -, -, g2⟩ := hzR
        obtain ⟨him', -, g1, -⟩ := hwR
        rw [Ray.side_neg_iff (by linarith [(Ray.rightGraph_mem h0'.2.le
          ‖Ray.halfTurn (twistCoord n i z.1)‖).1]) (Ray.rightGraph_mem h0'.2.le _).2 him] at g2
        rw [Ray.side_pos_iff (by linarith [(Ray.rightGraph_mem h0'.2.le
          ‖Ray.halfTurn (twistCoord n i w.1)‖).1]) (Ray.rightGraph_mem h0'.2.le _).2 him'] at g1
        rw [Ray.norm_halfTurn] at g1 g2
        refine g2.trans_le (le_trans ?_ g1.le)
        unfold Ray.rightGraph
        refine mul_le_mul_of_nonpos_left ?_ h0'.2.le
        unfold Ray.ramp
        exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
      show swappedSep n i z.1 w.1 + _ = centredSep n i (pointMap (halfTwist n i) z).1
        (pointMap (halfTwist n i) w).1
      rw [logChange_twistPath_comm i z.1 w.1 hne,
        logChange_twistPath_pair_window i z.1 w.1 hz.1.1 hz' hw.1.1 hw' hl hr, hzI, hwI]
      simp only [centredSep, swappedSep]
      ring
  rw [show (![0, 0] : Fin 2 → ℤ) = 0 by funext j; fin_cases j <;> rfl] at eP
  have eP' := hF.comp_eq 0 _ _ eP
  rw [coverMap_deckMap_zero, Category.id_comp] at eP'
  rw [S.classOf_neg_fst R (X := XL) (X' := XLn) rfl rfl (fun _ _ _ _ _ _ => rfl) fun _ _ => rfl]
    at eR
  have eR' := hF.comp_eq ![1, 0] _ _ eR
  -- the expansions
  have hR : S.classOf XR R = S.classOf YR R :=
    S.classOf_eq_of_shrinks R (discPiece_shrinks_cutPiece i _ _) (Piece.Shrinks.refl _)
      fun _ _ _ _ _ _ => rfl
  have hL0 : S.classOf XL R = S.classOf XL0 R :=
    S.classOf_eq_of_shrinks R (Piece.Shrinks.refl _)
      (leftPiece_shrinks i (hA 0 (by norm_num) (by norm_num)) (hmono (by norm_num))
        (hmono (by norm_num)) (hB 5 (by norm_num) (by norm_num))
        (hA (-5) (by norm_num) (by norm_num)) (hB 5 (by norm_num) (by norm_num))
        (hmono (by norm_num)).le le_rfl) fun _ _ _ _ _ _ => rfl
  have hL1 : S.classOf XL1 R = S.classOf XL0 R :=
    S.classOf_eq_of_sameSign R (Piece.SameSign.refl _)
      (leftPiece_sameSign i (hA (-5) (by norm_num) (by norm_num)) (hmono (by norm_num))
        (hmono (by norm_num)) (hB 5 (by norm_num) (by norm_num)) (hmono (by norm_num))
        (hmono (by norm_num))) fun _ _ _ _ _ _ => rfl
  have hL2 : S.classOf XLm R = S.classOf XL1 R :=
    S.classOf_eq_of_shrinks R (Piece.Shrinks.refl _)
      (leftPiece_shrinks i (hA (-5) (by norm_num) (by norm_num)) (hmono (by norm_num))
        (hmono (by norm_num)) (hB 0 (by norm_num) (by norm_num))
        (hA (-5) (by norm_num) (by norm_num)) (hB 5 (by norm_num) (by norm_num))
        le_rfl (hmono (by norm_num)).le) fun _ _ _ _ _ _ => rfl
  have hL3 : S.classOf XLm R = S.classOf YL R :=
    S.classOf_eq_of_shrinks R (discPiece_shrinks_cutPiece i _ _) (Piece.Shrinks.refl _)
      fun _ _ _ _ _ _ => rfl
  have splitR : S.classOf YR R =
      S.classOf (YR.withFst (leftPiece i (rayAngle n (-7)) (rayAngle n (-5)) (rayAngle n (-6))
        (hA (-7) (by norm_num) (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num))
        (hB (-5) (by norm_num) (by norm_num)))
        (leftRegion_subset_cutDomain i (lo (-5) (by norm_num) (by norm_num)).1.le
          (hmono (by norm_num)).le (lo 0 (by norm_num) (by norm_num)).2.le)) R -
      S.classOf (YR.withFst Rm (rightRegion_subset_cutDomain i
        (lo (-7) (by norm_num) (by norm_num)).1.le (hmono (by norm_num)).le
        (lo (-5) (by norm_num) (by norm_num)).2.le)) R :=
    S.classOf_cutPiece R YR rfl (hA (-7) (by norm_num) (by norm_num))
    (hmono (show (-7 : ℝ) < -6 by norm_num)) (hmono (show (-6 : ℝ) < -5 by norm_num))
    (hmono (show (-5 : ℝ) < -2 by norm_num)) (hmono (show (-2 : ℝ) < 0 by norm_num))
    (hB 0 (by norm_num) (by norm_num))
    (leftRegion_subset_cutDomain i (lo (-5) (by norm_num) (by norm_num)).1.le
      (hmono (by norm_num)).le (lo 0 (by norm_num) (by norm_num)).2.le)
    (rightRegion_subset_cutDomain i (lo (-7) (by norm_num) (by norm_num)).1.le
      (hmono (by norm_num)).le (lo (-5) (by norm_num) (by norm_num)).2.le)
  have splitL : S.classOf YL R = S.classOf (YL.withFst Lp sLp) R -
      S.classOf (YL.withFst (rightPiece i (rayAngle n 5) (rayAngle n 7) (rayAngle n 6)
        (hA (5) (by norm_num) (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num))
        (hB (7) (by norm_num) (by norm_num))) sR57) R :=
    S.classOf_cutPiece R YL rfl (hA 0 (by norm_num) (by norm_num))
    (hmono (show (0 : ℝ) < 2 by norm_num)) (hmono (show (2 : ℝ) < 5 by norm_num))
    (hmono (show (5 : ℝ) < 6 by norm_num)) (hmono (show (6 : ℝ) < 7 by norm_num))
    (hB 7 (by norm_num) (by norm_num)) sLp sR57
  -- the halves
  have hG : ∀ z ∈ leftHalfRegion i, ∀ w ∈ rightHalfRegion i,
      centredSep n i z w = lowerSep z w := fun z hz w hw =>
    centredSep_eq_lowerSep i (Or.inl ⟨hz, hw⟩)
  have hAR := S.classOf_left_right R hlt.ne h0 h1
    (YR.withFst (leftPiece i (rayAngle n (-7)) (rayAngle n (-5)) (rayAngle n (-6))
      (hA (-7) (by norm_num) (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num))
      (hB (-5) (by norm_num) (by norm_num)))
      (leftRegion_subset_cutDomain i (lo (-5) (by norm_num) (by norm_num)).1.le
        (hmono (by norm_num)).le (lo 0 (by norm_num) (by norm_num)).2.le))
    (hA (-7) (by norm_num) (by norm_num)) (hmono (show (-7 : ℝ) < -6 by norm_num))
    (hmono (show (-6 : ℝ) < -5 by norm_num)) (hB (-5) (by norm_num) (by norm_num))
    ((hmono (show (-5 : ℝ) < 0 by norm_num)).le.trans hzero.le)
    (hA (0) (by norm_num) (by norm_num)) (hmono (show (0 : ℝ) < 2 by norm_num))
    (hmono (show (2 : ℝ) < 5 by norm_num)) (hB (5) (by norm_num) (by norm_num)) hzero.ge rfl rfl hG
  have hALswap := S.classOf_swap R (X' := Pa) (X := YL.withFst Lp sLp) hlt.ne hbet rfl rfl 1
    fun z _ w _ => by
      show swappedSep n i z w = centredSep n i w z + _
      simp only [swappedSep, centredSep]
      push_cast
      ring
  have hR56 : (rightPiece i (rayAngle n 5) (rayAngle n 7) (rayAngle n 6)
      (hA 5 (by norm_num) (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num))
      (hB 7 (by norm_num) (by norm_num))).region ⊆ rightHalfRegion i := fun z hz =>
    re_pos_of_mem_rightRegion i (hzero.ge.trans (hmono (show (0 : ℝ) < 5 by norm_num)).le)
      (hmono (by norm_num)).le (lo 7 (by norm_num) (by norm_num)).2.le hz
  have hLmH : Lm.region ⊆ leftHalfRegion i := fun z hz =>
    re_neg_of_mem_leftRegion i (lo (-5) (by norm_num) (by norm_num)).1.le
      (hmono (by norm_num)).le hzero.le hz
  let B' : ActivePair i :=
    ⟨Lm, rightPiece i (rayAngle n 5) (rayAngle n 7) (rayAngle n 6)
        (hA 5 (by norm_num) (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num))
        (hB 7 (by norm_num) (by norm_num)),
      inter_subset_right, inter_subset_right, (disjoint_halfRegion i).mono hLmH hR56, lowerSep,
      (isSepBranch_halfRegion i).mono hLmH hR56⟩
  have hB' := S.classOf_left_right R hlt.ne h0 h1 B' (hA (-5) (by norm_num) (by norm_num))
    (hmono (show (-5 : ℝ) < -2 by norm_num)) (hmono (show (-2 : ℝ) < 0 by norm_num))
    (hB (0) (by norm_num) (by norm_num)) hzero.le (hA (5) (by norm_num) (by norm_num))
    (hmono (show (5 : ℝ) < 6 by norm_num)) (hmono (show (6 : ℝ) < 7 by norm_num))
    (hB (7) (by norm_num) (by norm_num)) (hzero.ge.trans (hmono (show (0 : ℝ) < 5 by norm_num)).le)
        rfl rfl
    fun _ _ _ _ => rfl
  have hBLswap := S.classOf_swap R (X' := B')
    (X := YL.withFst (rightPiece i (rayAngle n 5) (rayAngle n 7) (rayAngle n 6)
      (hA 5 (by norm_num) (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num))
      (hB 7 (by norm_num) (by norm_num))) sR57) hlt.ne hbet rfl rfl 1 fun z hz w hw => by
      show lowerSep z w = centredSep n i w z + _
      rw [centredSep_eq_lowerSep i (Or.inr ⟨hR56 hw, hLmH hz⟩),
        lowerSep_eq_of_re_lt (re_lt_of_mem_halfRegion (hLmH hz) (hR56 hw))]
      push_cast
      ring
  -- the algebra
  refine ⟨S.slots Pa, ?_, ?_⟩
  · intro k hk z hz hn
    change z ∈ (S.pieces Pa k).region at hz
    rcases hk with rfl | rfl
    · rw [S.pieces_fst] at hz
      exact re_le_of_mem_leftRegion (lo (-5) (by norm_num) (by norm_num)).1.le
        (hmono (by norm_num)).le (hB 0 (by norm_num) (by norm_num)) hn hz
    · rw [S.pieces_snd Pa hlt.ne'] at hz
      exact re_le_of_mem_leftRegion (lo 0 (by norm_num) (by norm_num)).1.le
        (hmono (by norm_num)).le (hB 5 (by norm_num) (by norm_num)) hn hz
  show coverMap R F ≫ rayClass R J hJ = S.classOf Pa R + _ ≫ (S.classOf Pa R - _)
  set T : Fin 2 → ℤ := ![0, 1] with hT
  have hcancel : coverMap R (LogCover.deckMap (g := funs (P := standardPunctures n) (n := m)) T) ≫
      coverMap R (LogCover.deckMap (-T)) = 𝟙 _ := by
    rw [← coverMap_deckMap_add, neg_add_cancel, coverMap_deckMap_zero]
  have hAL : coverMap R (LogCover.deckMap T) ≫ S.classOf Pa R =
      -S.classOf (YL.withFst Lp sLp) R := by
    rw [hALswap, Preadditive.comp_neg, ← Category.assoc, hcancel, Category.id_comp]
  have hBL : coverMap R (LogCover.deckMap T) ≫ rayClass R J hJ =
      -S.classOf (YL.withFst (rightPiece i (rayAngle n 5) (rayAngle n 7) (rayAngle n 6)
        (hA 5 (by norm_num) (by norm_num)) (hmono (by norm_num)) (hmono (by norm_num))
        (hB 7 (by norm_num) (by norm_num))) sR57) R := by
    show coverMap R (LogCover.deckMap T) ≫ rayClass R S.strand S.injective_strand = _
    rw [← hB', hBLswap, Preadditive.comp_neg, ← Category.assoc, hcancel, Category.id_comp]
  have hXL : S.classOf XL R = coverMap R (LogCover.deckMap T) ≫ rayClass R J hJ -
      coverMap R (LogCover.deckMap T) ≫ S.classOf Pa R := by
    rw [hL0, ← hL1, ← hL2, hL3, splitL, hAL, hBL, sub_neg_eq_add, neg_add_eq_sub]
  rw [hR, splitR, hAR, Preadditive.comp_sub, eP', hXL, Preadditive.comp_neg,
    Preadditive.comp_sub, ← Category.assoc, ← Category.assoc, ← coverMap_deckMap_add,
    sub_eq_iff_eq_add] at eR'
  refine eR'.trans ?_
  have e11 : (T + ![1, 0] : Fin 2 → ℤ) = ![1, 1] := by funext j; fin_cases j <;> simp [T]
  rw [e11, Preadditive.comp_sub]
  abel

end Config

end Braid
