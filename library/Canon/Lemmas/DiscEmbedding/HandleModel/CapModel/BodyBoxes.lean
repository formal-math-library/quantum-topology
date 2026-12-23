/-
The kinky handle fills the thin boxes.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Levelled
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Bands

/-!
# The boxes are filled by the kinky handle

Two points with the same invariants differ by a turn, and every orbit below the width of a box is
on the ray through a point of the face or of the side of the bay, or above the bay. So every point
of a box below its width is a place of the kinky handle less its twisted child.

## Main results

* `DiscEmbedding.CapModel.exists_turn_of_orbit_eq`: the orbits are the fibres of the invariants.
* `DiscEmbedding.CapModel.exists_boxChild_eq`: the bay is filled by the child.
* `DiscEmbedding.CapModel.exists_kinkPlace_eq_boxPlace`: the boxes are filled.
-/

open Set Metric ComplexConjugate

namespace DiscEmbedding.CapModel

open StageHandle SaddleBlock

noncomputable section

/-! ### Orbits -/

/-- Points with the same invariants differ by a turn. -/
theorem exists_turn_of_orbit_eq {a b : ℂ × ℂ} (h : orbit a = orbit b) :
    ∃ x : ℂ, ‖x‖ = 1 ∧ a = (x * b.1, x * b.2) := by
  have h1 : ‖a.1‖ = ‖b.1‖ := by
    have := congrArg orbitSq h
    rw [orbitSq_orbit, orbitSq_orbit] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  obtain ⟨hd, hw⟩ := Prod.ext_iff.1 h
  simp only [orbit] at hd hw
  have h2 : ‖a.2‖ = ‖b.2‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
    rw [h1] at hd
    linarith)
  rcases eq_or_ne b.1 0 with hb | hb
  · have ha : a.1 = 0 := norm_eq_zero.1 (by rw [h1, hb, norm_zero])
    rcases eq_or_ne b.2 0 with hb' | hb'
    · exact ⟨1, norm_one, Prod.ext (by simp [ha, hb])
        (by simp [hb', norm_eq_zero.1 (h2.trans (by rw [hb', norm_zero]))])⟩
    · exact ⟨a.2 / b.2, by rw [norm_div, h2, div_self (norm_ne_zero_iff.2 hb')],
        Prod.ext (by simp [ha, hb]) (div_mul_cancel₀ _ hb').symm⟩
  · refine ⟨a.1 / b.1, by rw [norm_div, h1, div_self (norm_ne_zero_iff.2 hb)],
      Prod.ext (div_mul_cancel₀ _ hb).symm ?_⟩
    have hne : conj (a.1 / b.1) * (a.1 / b.1) = 1 := by
      rw [Complex.conj_mul', norm_div, h1, div_self (norm_ne_zero_iff.2 hb), Complex.ofReal_one,
        one_pow]
    have : conj b.2 = (a.1 / b.1) * conj a.2 := by
      field_simp
      linear_combination -hw
    have := congrArg conj this
    rw [map_mul, Complex.conj_conj, Complex.conj_conj] at this
    show a.2 = a.1 / b.1 * b.2
    rw [this, ← mul_assoc, mul_comm (a.1 / b.1), hne, one_mul]

/-- Points whose invariants are a multiple of others' differ by a factor. -/
theorem exists_factor_of_orbit_eq {a b : ℂ × ℂ} {s : ℝ} (hs : 0 ≤ s)
    (h : orbit a = s • orbit b) : ∃ x : ℂ, ‖x‖ ^ 2 = s ∧ a = (x * b.1, x * b.2) := by
  have hb : s • orbit b = orbit ((Real.sqrt s : ℂ) * b.1, (Real.sqrt s : ℂ) * b.2) := by
    rw [orbit_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs]
  obtain ⟨u, hu, e⟩ := exists_turn_of_orbit_eq (h.trans hb)
  exact ⟨u * Real.sqrt s, by rw [norm_mul, hu, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs], by rw [e, mul_assoc, mul_assoc]⟩

/-- An orbit below the width of the box is over a height and a point of the square. -/
theorem exists_boxOrbit_eq {q : ℝ × ℂ} (hw : ‖q.2‖ ≤ boxWidth) : ∃ (Y : ℝ) (v : ℝ × ℝ),
    ‖v‖ ≤ 1 ∧ q = boxOrbit Y v ∧ boxDepth q = v.1 - faceLevel Y := by
  set v := square ((boxWidth⁻¹ : ℝ) • (Complex.I * q.2))
  have hv : ‖v‖ ≤ 1 := by
    rw [norm_square, norm_smul, norm_inv, Real.norm_of_nonneg boxWidth_pos.le, norm_mul,
      Complex.norm_I, one_mul, inv_mul_le_iff₀ boxWidth_pos, mul_one]
    exact hw
  have hf : boxFibre v = q.2 := by
    rw [boxFibre, round_square, mul_smul_comm, smul_inv_smul₀ boxWidth_pos.ne', ← mul_assoc,
      neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have h1 : 0 < 1 - ‖q.2‖ ^ 2 := by
    rw [← hf]
    linarith [norm_sq_boxFibre_lt hv]
  refine ⟨q.1 / (1 - ‖q.2‖ ^ 2), v, hv, ?_⟩
  have e : q = boxOrbit (q.1 / (1 - ‖q.2‖ ^ 2)) v := by
    rw [boxOrbit, hf, div_mul_cancel₀ _ h1.ne']
  exact ⟨e, (congrArg boxDepth e).trans (boxDepth_boxOrbit _ hv)⟩

/-- The height has every value. -/
theorem exists_boxHeight_eq {Y : ℝ} (hY : |Y| ≤ 1) : ∃ y : ℝ, |y| ≤ 1 ∧ boxHeight y = Y := by
  obtain ⟨h1, h2⟩ := abs_le.1 hY
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    continuous_boxHeight.continuousOn
    (show Y ∈ Icc (boxHeight (-1)) (boxHeight 1) by
      rw [boxHeight_neg, boxHeight_one]; exact ⟨h1, h2⟩)
  exact ⟨y, abs_le.2 hy, e⟩

/-! ### The boxes -/

/-- Every boundary orbit of the bay is on the face or on the side. -/
theorem exists_bayPoint {q : ℝ × ℂ} (hq : q ∈ bayBoundary) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ (orbit (facePoint z) = q ∨ sideOrbit z = q) := by
  obtain ⟨hw, hd, hor⟩ := hq
  obtain ⟨Y, v, hv, hqv, hdv⟩ := exists_boxOrbit_eq hw
  obtain ⟨v1, v2⟩ := max_le_iff.1 hv
  rw [Real.norm_eq_abs] at v1 v2
  have hfl : -1 ≤ v.1 ∧ v.1 ≤ faceLevel Y := ⟨(abs_le.1 v1).1, by linarith⟩
  have hY : |Y| ≤ 1 := by
    obtain ⟨a, b⟩ := hfl
    simp only [faceLevel] at b
    linarith
  obtain ⟨y, hy, hyY⟩ := exists_boxHeight_eq hY
  rcases eq_or_lt_of_le hfl.2 with he | hlt
  · refine ⟨-Complex.I * round (y, v.2), ?_, Or.inl ?_⟩
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_round]
      exact norm_pair_le hy v2
    · have hs : square (Complex.I * (-Complex.I * round (y, v.2))) = (y, v.2) := by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, square_round]
      rw [orbit_facePoint (by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_round]
        exact norm_pair_le hy v2), hs, hyY, ← he, hqv]
  · -- the side
    have hn : ‖v‖ = 1 := by
      rcases hor with h | h
      · linarith
      · rw [hqv, boxOrbit, norm_boxFibre] at h
        exact mul_left_cancel₀ boxWidth_pos.ne' (h.trans (mul_one _).symm)
    have h12 : 1 ≤ 2 - |Y| := by linarith
    obtain ⟨U, hU, hUv⟩ : ∃ U : ℝ, |U| ≤ 1 ∧ sideSquare Y U = v := by
      rcases eq_or_ne v.1 (-1) with h | h
      · refine ⟨v.2 / (2 - |Y|), ?_, Prod.ext ?_ ?_⟩
        · rw [abs_div, abs_of_pos (by linarith : 0 < 2 - |Y|), div_le_one (by linarith)]
          linarith
        · simp only [sideSquare, abs_div, abs_of_pos (by linarith : 0 < 2 - |Y|),
            mul_div_cancel₀ _ (by linarith : 2 - |Y| ≠ 0), h]
          rw [max_eq_left (by linarith)]
          ring
        · simp only [sideSquare, mul_div_cancel₀ _ (by linarith : 2 - |Y| ≠ 0)]
          rw [min_eq_right (abs_le.1 v2).2, max_eq_right (abs_le.1 v2).1]
      · have h2 : |v.2| = 1 :=
          ((norm_square_eq_one_iff v1 v2).1 hn).resolve_left fun e => by
            rcases (abs_eq zero_le_one).1 e with e | e
            · rw [e] at hlt
              simp only [faceLevel] at hlt
              linarith [abs_nonneg Y]
            · exact h e
        set m := 2 / 3 * (v.1 + 1)
        have hm : 0 ≤ m ∧ 1 + m ≤ 2 - |Y| := by
          simp only [faceLevel] at hlt
          constructor <;> simp only [m] <;> linarith [hfl.1]
        refine ⟨v.2 * ((1 + m) / (2 - |Y|)), ?_, Prod.ext ?_ ?_⟩
        · rw [abs_mul, h2, one_mul, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
          exact (div_le_one (by linarith)).2 hm.2
        · simp only [sideSquare, abs_mul, h2, one_mul,
            abs_of_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ 1 + m)
              (by linarith : (0 : ℝ) ≤ 2 - |Y|)),
            mul_div_cancel₀ _ (by linarith : 2 - |Y| ≠ 0)]
          rw [max_eq_right (by linarith)]
          simp only [m]
          ring
        · simp only [sideSquare]
          rw [mul_left_comm, mul_div_cancel₀ _ (by linarith : 2 - |Y| ≠ 0)]
          rcases (abs_eq zero_le_one).1 h2 with e | e <;> rw [e]
          · rw [one_mul, min_eq_left (by linarith), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have hr : ‖round (y, U)‖ ≤ 1 := by rw [norm_round]; exact norm_pair_le hy hU
    refine ⟨conj (-Complex.I * round (y, U)), ?_, Or.inr ?_⟩
    · rwa [Complex.norm_conj, norm_mul, norm_neg, Complex.norm_I, one_mul]
    · rw [sideOrbit, Complex.conj_conj, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul,
        square_round, hyY, hUv, hqv]

/-- The bay is filled by the child. -/
theorem exists_boxChild_eq {a : ℂ × ℂ} (hw : ‖(orbit a).2‖ ≤ boxWidth)
    (hd : boxDepth (orbit a) ≤ 0) : ∃ p : ℂ × ℂ, ‖p‖ ≤ 1 ∧ boxChild p = a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by simp, boxChild_eq_zero_iff.2 rfl⟩
  set q := orbit a
  -- the boundary of the bay on the ray through the orbit
  obtain ⟨k, hk, hkq⟩ : ∃ k : ℝ, 1 ≤ k ∧ k • q ∈ bayBoundary := by
    rcases hd.eq_or_lt with h | h
    · exact ⟨1, le_rfl, by rw [one_smul]; exact ⟨hw, h.le, Or.inl h⟩⟩
    rcases hw.eq_or_lt with h' | h'
    · exact ⟨1, le_rfl, by rw [one_smul]; exact ⟨hw, hd, Or.inr h'⟩⟩
    rcases eq_or_ne q.2 0 with hq2 | hq2
    · have hq1 : q.1 ≠ 0 := fun e => ha (by
        simp only [q, orbit] at hq2 e
        rcases mul_eq_zero.1 hq2 with h0 | h0
        · rw [h0, norm_zero] at e
          exact Prod.ext h0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
        · rw [map_eq_zero] at h0
          rw [h0, norm_zero] at e
          exact Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))) h0)
      simp only [boxDepth, hq2, mul_zero, smul_zero, norm_zero, zero_pow two_ne_zero, sub_zero,
        div_one] at h
      simp only [square, rescale_zero, Prod.fst_zero] at h
      refine ⟨1 / (3 * |q.1|), (le_div_iff₀ (by positivity)).2 (by linarith), ?_, ?_, Or.inl ?_⟩
      · simp [hq2, boxWidth_pos.le]
      all_goals
        simp only [boxDepth, Prod.smul_fst, Prod.smul_snd, hq2, smul_zero, mul_zero, norm_zero,
          zero_pow two_ne_zero, sub_zero, div_one, square, rescale_zero, Prod.fst_zero,
          smul_eq_mul, abs_mul, abs_of_pos (show 0 < 1 / (3 * |q.1|) by positivity)]
        field_simp
        norm_num
    · set K := boxWidth / ‖q.2‖
      have hn : 0 < ‖q.2‖ := norm_pos_iff.2 hq2
      have hK : 1 ≤ K := (one_le_div hn).2 hw
      have hlt : ∀ k ∈ Icc 1 K, ‖(k • q).2‖ ≤ boxWidth ∧ 1 - ‖(k • q).2‖ ^ 2 ≠ 0 := by
        intro k hk
        have : ‖(k • q).2‖ ≤ boxWidth := by
          rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg (by linarith [hk.1])]
          exact (le_div_iff₀ hn).1 hk.2
        refine ⟨this, ne_of_gt ?_⟩
        have h8 : boxWidth = 1 / 8 := rfl
        nlinarith [norm_nonneg (k • q).2]
      have hc : ContinuousOn (fun k : ℝ => boxDepth (k • q)) (Icc 1 K) := by
        have hsq : Continuous fun k : ℝ =>
            (square ((boxWidth⁻¹ : ℝ) • (Complex.I * (k • q).2))).1 := by
          have := continuous_square
          fun_prop
        refine ((hsq.sub continuous_const).continuousOn).add (continuousOn_const.mul
          (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
            (Continuous.continuousOn (by fun_prop)) fun k hk => (hlt k hk).2))
      rcases le_total (boxDepth (K • q)) 0 with hKd | hKd
      · refine ⟨K, hK, (hlt K (right_mem_Icc.2 hK)).1, hKd, Or.inr ?_⟩
        rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg (by linarith),
          div_mul_cancel₀ _ hn.ne']
      · obtain ⟨k, hk, e⟩ := intermediate_value_Icc hK hc
          (show (0 : ℝ) ∈ Icc (boxDepth ((1 : ℝ) • q)) (boxDepth (K • q)) from
            ⟨by rw [one_smul]; exact hd, hKd⟩)
        exact ⟨k, hk.1, (hlt k hk).1, e.le, Or.inl e⟩
  obtain ⟨z, hz, hzq⟩ := exists_bayPoint hkq
  have hk0 : 0 < k := by linarith
  have hs1 : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  have hnx : ∀ x : ℂ, ‖x‖ ^ 2 = k⁻¹ → ‖x‖ ≤ 1 ∧ x ≠ 0 := fun x e =>
    ⟨(pow_le_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 (e ▸ hs1), fun h0 => by
      rw [h0, norm_zero, zero_pow two_ne_zero] at e
      linarith [inv_pos.2 hk0]⟩
  rcases hzq with hz' | hz'
  · obtain ⟨x, hx, hax⟩ := exists_factor_of_orbit_eq (inv_nonneg.2 hk0.le)
      (show orbit a = k⁻¹ • orbit (facePoint z) by rw [hz', inv_smul_smul₀ hk0.ne'])
    obtain ⟨hx1, hx0⟩ := hnx x hx
    refine ⟨(x, x * z), ?_, ?_⟩
    · exact max_le hx1 (by rw [norm_mul]; exact mul_le_one₀ hx1 (norm_nonneg _) hz)
    · rw [boxChild, if_pos (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hz),
        mul_div_cancel_left₀ _ hx0, hax]
  · obtain ⟨x, hx, hax⟩ := exists_factor_of_orbit_eq (inv_nonneg.2 hk0.le)
      (show orbit a = k⁻¹ • orbit (sidePoint z) by
        rw [orbit_sidePoint hz, hz', inv_smul_smul₀ hk0.ne'])
    obtain ⟨hx1, hx0⟩ := hnx x hx
    refine ⟨(x * z, x), max_le (by rw [norm_mul]; exact mul_le_one₀ hx1 (norm_nonneg _) hz) hx1, ?_⟩
    rw [boxChild]
    split_ifs with h
    · have hz1 : ‖z‖ = 1 := by
        rw [norm_mul] at h
        nlinarith [norm_pos_iff.2 hx0]
      have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz1]; exact one_ne_zero)
      have hzc : x / (x * z) = conj z := by
        rw [← div_div, div_self hx0, one_div, Complex.inv_def, Complex.normSq_eq_norm_sq, hz1,
          one_pow, inv_one, Complex.ofReal_one, mul_one]
      rw [hzc, hax, sidePoint_of_norm_eq_one hz1]
      simp only [mul_assoc]
    · rw [mul_div_cancel_left₀ _ hx0, hax]

/-- The coordinates of the chart turn back. -/
theorem boxTurn_boxTurn (n : ℤ) (a : ℂ × ℂ) : boxTurn n (boxTurn n a) = a := by
  simp only [boxTurn]
  split_ifs <;> simp

/-- A point with a given phase round the hole at a given place across. -/
theorem exists_stripPhase_eq {α : ℂ} (hα : ‖α‖ = 1) {y : ℝ} (hy : |y| ≤ 1) :
    rimPoint (Complex.I * α) y ∈ stripA ∧ stripPhase (rimPoint (Complex.I * α) y) = α := by
  have hc : ‖Complex.I * α‖ = 1 := by rw [norm_mul, Complex.norm_I, one_mul, hα]
  have hp := rimPoint_mem hc hy
  refine ⟨hp, ?_⟩
  have hsec : stripSection (rimPoint (Complex.I * α) y) = sectionPoint (Complex.I * α) := by
    rw [stripSection, move_rimPoint hc.le y hy]
    apply Complex.ext <;> simp [holePoint]
  rw [← (sectionPhase_of_eq hp hsec).2, hc, inv_one, one_smul, ← mul_assoc, neg_mul,
    Complex.I_mul_I, neg_neg, one_mul]

/-- **The boxes.** -/
theorem exists_kinkPlace_eq_boxPlace {n : ℤ} (hn : n = 1 ∨ n = -1) {a : ℂ × ℂ} (h1 : ‖a.1‖ ≤ 1)
    (h2 : ‖a.2‖ ≤ 1) (hw : ‖a.1‖ * ‖a.2‖ ≤ boxWidth) :
    ∃ w ∈ kinkBody n, kinkPlace n w = boxPlace a := by
  set a₀ := boxTurn n a
  obtain ⟨n1, n2⟩ : ‖a₀.1‖ = ‖a.1‖ ∧ ‖a₀.2‖ = ‖a.2‖ := norm_boxTurn n a
  have hw0 : ‖(orbit a₀).2‖ ≤ boxWidth := by
    rw [orbit, norm_mul, Complex.norm_conj, n1, n2]
    exact hw
  rcases le_total (boxDepth (orbit a₀)) 0 with hd | hd
  · obtain ⟨p, hp, hpa⟩ := exists_boxChild_eq hw0 hd
    set μ := unitPoint (‖p.1‖ * phaseTurns (-Complex.I * (‖p.1‖⁻¹ • (Complex.I * p.1))))
    have hμ : μ ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_unitPoint]; exact one_ne_zero)
    set f := (Complex.I * μ)⁻¹ * p.2
    set g : ℂ := if n = 1 then f else -conj f
    have hg : fibreSign n g = f := by
      simp only [g, fibreSign]
      split_ifs <;> simp
    have hz1 : ‖Complex.I * p.1‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_fst_le p).trans hp
    have hz2 : ‖-g‖ ≤ 1 := by
      rw [norm_neg, ← norm_fibreSign n g, hg, norm_mul, norm_inv, norm_mul, Complex.norm_I,
        norm_unitPoint, one_mul, inv_one, one_mul]
      exact (norm_snd_le p).trans hp
    have hspin : childSpin n (Complex.I * p.1, -g) = p := by
      refine Prod.ext ?_ ?_
      · show -Complex.I * (Complex.I * p.1) = p.1
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      · show Complex.I * _ * fibreSign n (- -g) = p.2
        rw [neg_neg, hg]
        simp only [norm_mul, Complex.norm_I, one_mul]
        exact mul_inv_cancel_left₀ (mul_ne_zero Complex.I_ne_zero hμ) _
    refine ⟨childCore false (Complex.I * p.1, -g), Or.inr ⟨_, ⟨mem_closedBall_zero_iff.2 hz1,
      mem_closedBall_zero_iff.2 hz2⟩, rfl⟩, ?_⟩
    rw [kinkPlace_childCore n hz1 hz2, boxBase, hspin, hpa, boxTurn_boxTurn]
  · obtain ⟨Y, v, hv, hqv, hdv⟩ := exists_boxOrbit_eq hw0
    have hY : |Y| ≤ 1 := by
      have h0 := congrArg Prod.fst hqv
      simp only [orbit, boxOrbit, n1, n2] at h0
      have hn : ‖boxFibre v‖ = ‖a.1‖ * ‖a.2‖ := by
        have := congrArg (fun q : ℝ × ℂ => ‖q.2‖) hqv
        simp only [orbit, boxOrbit, norm_mul, Complex.norm_conj, n1, n2] at this
        exact this.symm
      have hpos : 0 < 1 - ‖boxFibre v‖ ^ 2 := by linarith [norm_sq_boxFibre_lt hv]
      have s1 : ‖a.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
      have s2 : ‖a.2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
      have hle : |Y * (1 - ‖boxFibre v‖ ^ 2)| ≤ 1 - ‖boxFibre v‖ ^ 2 := by
        rw [← h0, hn, abs_le]
        constructor <;> nlinarith [sq_nonneg ‖a.1‖, sq_nonneg ‖a.2‖]
      rw [abs_mul, abs_of_pos hpos] at hle
      exact le_of_mul_le_mul_right (hle.trans_eq (one_mul _).symm) hpos
    obtain ⟨y, hy, hyY⟩ := exists_boxHeight_eq hY
    obtain ⟨v1, v2⟩ := max_le_iff.1 hv
    rw [Real.norm_eq_abs] at v1 v2
    have hl : faceLevel Y ≤ v.1 := by linarith
    have hk : 0 < 1 - faceLevel Y := by
      simp only [faceLevel]
      linarith [abs_nonneg Y]
    set t := 2 * (v.1 - faceLevel Y) / (1 - faceLevel Y) - 1
    have ht : |t| ≤ 1 := by
      have ha : 0 ≤ 2 * (v.1 - faceLevel Y) / (1 - faceLevel Y) := div_nonneg (by linarith) hk.le
      have hb : 2 * (v.1 - faceLevel Y) / (1 - faceLevel Y) ≤ 2 :=
        (div_le_iff₀ hk).2 (by linarith [(abs_le.1 v1).2])
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hu : |(n : ℝ) * v.2| ≤ 1 := by rcases hn with rfl | rfl <;> simpa using v2
    set e := round (t, (n : ℝ) * v.2)
    have he : ‖e‖ ≤ 1 := by rw [norm_round]; exact norm_pair_le ht hu
    have hlev : (stageLevel Y (square e).1, (n : ℝ) * (square e).2) = v := by
      rw [square_round]
      refine Prod.ext ?_ ?_
      · simp only [stageLevel, t]
        field_simp
        ring
      · show (n : ℝ) * ((n : ℝ) * v.2) = v.2
        rcases hn with rfl | rfl <;> push_cast <;> ring
    obtain ⟨α, hα, hαa⟩ := exists_turn_of_orbit_eq
      (show orbit a₀ = orbit (boxPoint Y v) by
        rw [orbit_boxPoint hv (ne_zero_of_faceLevel_le hl), hqv])
    obtain ⟨hp, hph⟩ := exists_stripPhase_eq hα hy
    have hstage : boxStage n (rimPoint (Complex.I * α) y, e) = a := by
      rw [boxStage]
      simp only [hph, show (rimPoint (Complex.I * α) y).2.1 = y from rfl, hyY]
      rw [hlev, ← hαa, boxTurn_boxTurn]
    refine ⟨_, Or.inl ⟨(rimPoint (Complex.I * α) y, e),
      ⟨Or.inl hp, mem_closedBall_zero_iff.2 he⟩, rfl⟩, ?_⟩
    rw [kinkPlace_twistedStage hn (Or.inl hp) he, stagePlace, if_pos hp, hstage]

end

end DiscEmbedding.CapModel
