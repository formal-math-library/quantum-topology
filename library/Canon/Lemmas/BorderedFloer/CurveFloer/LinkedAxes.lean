/-
When lifted lines have linked ends, read from their axes and corners.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.EndSides
import Canon.Lemmas.BorderedFloer.CurvePairing.Crossing
import Canon.Lemmas.BorderedFloer.CurvePairing.Turning
import Canon.Lemmas.BorderedFloer.CurvePosition.PeriodicTight

/-!
# Linked ends of axes

Two elements with axes have linked ends exactly when their axes, one translated, cross.  Both ends
of a horocycle are at one ideal point, so an element without an axis has its ends linked with
those of no element.  For the products of two words these are the crossing classes.

## Main results

* `BorderedFloer.CurveFloer.linkedEnds_iff_abs_form_lt`: linked ends of two axes.
* `BorderedFloer.CurveFloer.not_linkedEnds_of_isEmpty_axis`: no linked ends without an axis.
* `BorderedFloer.CurveFloer.linkedEnds_iff_crosses`: the form for two words.
* `BorderedFloer.CurveFloer.not_linkedEnds_of_isTurning`: turning words.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer

open CurvePosition

/-! ### Signs at both ends -/

/-- With the `sinh` the bigger a combination of `cosh` and `sinh` changes its sign. -/
theorem tendsto_hyperbola {P R : ℝ} (h : P ^ 2 < R ^ 2) :
    Tendsto (fun u => R * (P * cosh u + R * sinh u)) atTop atTop := by
  have h1 : 0 < R * (P + R) := by nlinarith [sq_nonneg (P + R), sq_nonneg (P - R)]
  have h2 : Tendsto (fun u => R * (P - R) / 2 * exp (-u)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul (R * (P - R) / 2))
  refine ((tendsto_exp_atTop.const_mul_atTop (half_pos h1)).atTop_add h2).congr fun u => ?_
  rw [cosh_eq, sinh_eq]
  ring

/-- With the `cosh` the bigger it does not. -/
theorem mul_hyperbola_nonneg {P R : ℝ} (h : R ^ 2 ≤ P ^ 2) (u v : ℝ) :
    0 ≤ (P * cosh u + R * sinh u) * (P * cosh v + R * sinh v) := by
  rcases eq_or_ne P 0 with rfl | hP
  · have : R = 0 := by nlinarith
    simp [this]
  have key : ∀ x, 0 ≤ P * (P * cosh x + R * sinh x) := fun x => by
    have hs : |sinh x| ≤ cosh x := abs_le.2 ⟨by linarith [exp_pos x, cosh_add_sinh x],
      by linarith [exp_pos (-x), cosh_sub_sinh x]⟩
    have hR : |R| ≤ |P| := sq_le_sq.1 h
    have h3 : |P * R * sinh x| ≤ P ^ 2 * cosh x := by
      rw [abs_mul, abs_mul]
      calc |P| * |R| * |sinh x| ≤ |P| * |P| * cosh x :=
            mul_le_mul (mul_le_mul_of_nonneg_left hR (abs_nonneg P)) hs (abs_nonneg _)
              (mul_self_nonneg |P|)
        _ = P ^ 2 * cosh x := by rw [← sq, sq_abs]
    nlinarith [(abs_le.1 h3).1]
  nlinarith [mul_nonneg (key u) (key v), sq_pos_of_ne_zero hP]

/-- A positive combination with a non-negligible difference grows at both ends. -/
theorem tendsto_hyperbola_of_pos {P R : ℝ} (hP : 0 < P) (h : R ^ 2 < P ^ 2) :
    Tendsto (fun u => P * cosh u + R * sinh u) atTop atTop := by
  have h1 : 0 < (P + R) / 2 := by
    have := abs_lt_of_sq_lt_sq h hP.le
    linarith [neg_abs_le R]
  have h2 : Tendsto (fun u => (P - R) / 2 * exp (-u)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul ((P - R) / 2))
  refine ((tendsto_exp_atTop.const_mul_atTop h1).atTop_add h2).congr fun u => ?_
  rw [cosh_eq, sinh_eq]
  ring

/-- A quadratic function has the sign of its leading coefficient at both ends. -/
theorem tendsto_quadratic {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    Tendsto (fun t => a * (a * t ^ 2 + b * t + c)) atTop atTop := by
  have h1 : Tendsto (fun t => t * (a * a * t + a * b)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right atTop (a * b)
      (tendsto_id.const_mul_atTop (mul_self_pos.2 ha)))
  refine (tendsto_atTop_add_const_right atTop (a * c) h1).congr fun t => ?_
  ring

/-! ### The forms along axes and horocycles -/

variable {V V' : FreeGroup (Fin 2)}

/-- The form along an axis is a combination of `cosh` and `sinh`. -/
theorem form_pt (A : Axis V) (v : Space) (t : ℝ) :
    form (A.pt t) v = form A.f v * cosh (A.ℓ * t) + form A.h v * sinh (A.ℓ * t) := by
  simp [Axis.pt, form_add_left, form_smul_left]
  ring

/-- The gram determinant of a vector in the frame of an axis. -/
theorem sq_sub_sq (A : Axis V) (v : Space) :
    form A.f v ^ 2 - form A.h v ^ 2 = form v v + form A.e v ^ 2 := by
  rw [A.form_eq v v, form_comm A.f, form_comm A.h, form_comm A.e]
  ring

/-- The form along a horocycle at height zero is quadratic. -/
theorem form_cuspPoint (v : Space) (s : ℝ) : form (cuspPoint (s, 0)) v =
    16 * form corner₀ v * s ^ 2 + 4 * form (0, 1, -1) v * s +
      (form corner₀ v / 2 + form (1 / 4, -(1 / 4), -(1 / 4)) v) := by
  simp only [cuspPoint, form_add_left, form_smul_left, exp_zero]
  ring

/-- A translate of the vertex is not orthogonal to the normal of an axis. -/
theorem form_boost_corner_ne_zero (A : Axis V) (g : FreeGroup (Fin 2)) :
    form (boost g corner₀) A.e ≠ 0 := fun h => by
  have h0 := A.eq_zero_of_null (isIntegral_boost g causal_corner.2.2) h
    (by rw [form_boost, causal_corner.2.1])
  have := (causal_boost g causal_corner.1).1
  rw [h0] at this
  exact lt_irrefl _ this

/-- Along an axis the height over any translate of the vertex grows at both ends. -/
theorem tendsto_form_pt_corner (A : Axis V) (g : FreeGroup (Fin 2)) :
    Tendsto (fun t => form (A.pt t) (boost g corner₀)) atTop atTop ∧
      Tendsto (fun t => form (A.pt t) (boost g corner₀)) atBot atTop := by
  set v := boost g corner₀
  have hP : 0 < form A.f v := form_pos_of_timelike A.timelike_f (causal_boost g causal_corner.1)
  have h0 : form v v = 0 := by rw [form_boost, causal_corner.2.1]
  have hne : form A.e v ≠ 0 := by
    rw [form_comm]
    exact form_boost_corner_ne_zero A g
  have hlt : form A.h v ^ 2 < form A.f v ^ 2 := by
    nlinarith [sq_sub_sq A v, sq_pos_of_ne_zero hne]
  have h1 := tendsto_hyperbola_of_pos hP hlt
  have h2 := tendsto_hyperbola_of_pos (R := -form A.h v) hP (by rwa [neg_sq])
  simp only [form_pt]
  rcases A.ℓ_ne.lt_or_gt with hl | hl
  · refine ⟨(h2.comp (tendsto_id.const_mul_atTop (neg_pos.2 hl))).congr fun t => ?_,
      h1.comp (tendsto_id.const_mul_atBot_of_neg hl)⟩
    simp
  · refine ⟨h1.comp (tendsto_id.const_mul_atTop hl),
      (h2.comp (tendsto_id.const_mul_atBot_of_neg (neg_neg_of_pos hl))).congr fun t => ?_⟩
    simp

/-- Along a horocycle the height over another translate of the vertex grows at both ends, or it is
constant. -/
theorem tendsto_form_cuspPoint_corner (g : FreeGroup (Fin 2)) :
    (Tendsto (fun s => form (cuspPoint (s, 0)) (boost g corner₀)) atTop atTop ∧
        Tendsto (fun s => form (cuspPoint (-s, 0)) (boost g corner₀)) atTop atTop) ∨
      ∀ s, form (cuspPoint (s, 0)) (boost g corner₀) =
        form (cuspPoint (0, 0)) (boost g corner₀) := by
  set v := boost g corner₀
  by_cases ha : form corner₀ v = 0
  · right
    have hv : v = v.1 • corner₀ := by
      by_contra hne
      have := one_le_form_corner (isIntegral_boost g causal_corner.2.2)
        (by rw [form_boost, causal_corner.2.1]) hne
      rw [ha, abs_zero] at this
      linarith
    have hb : form ((0 : ℝ), (1 : ℝ), (-1 : ℝ)) v = 0 := by
      rw [hv, form_smul_right]
      simp [form, corner₀]
    intro s
    simp [form_cuspPoint, ha, hb]
  · left
    have hq : ∀ s, 0 < form (cuspPoint (s, 0)) v := fun s =>
      form_pos_of_timelike (cuspPoint_spec (s, 0)).2.2.2 (causal_boost g causal_corner.1)
    have h16 : 16 * form corner₀ v ≠ 0 := mul_ne_zero (by norm_num) ha
    have h := tendsto_quadratic h16 (4 * form (0, 1, -1) v)
      (form corner₀ v / 2 + form (1 / 4, -(1 / 4), -(1 / 4)) v)
    have h' := tendsto_quadratic h16 (-(4 * form (0, 1, -1) v))
      (form corner₀ v / 2 + form (1 / 4, -(1 / 4), -(1 / 4)) v)
    have hpos : 0 < 16 * form corner₀ v := by
      obtain ⟨s, hs⟩ := (h.eventually (eventually_gt_atTop 0)).exists
      rw [← form_cuspPoint] at hs
      exact (mul_pos_iff.1 hs).elim (fun h => h.1) fun h => absurd h.2 (hq s).not_gt
    refine ⟨(h.const_mul_atTop (inv_pos.2 hpos)).congr fun s => ?_,
      (h'.const_mul_atTop (inv_pos.2 hpos)).congr fun s => ?_⟩
    · rw [form_cuspPoint]
      field_simp
    · rw [form_cuspPoint]
      field_simp

/-- Along a horocycle the side of an axis is the same at both ends. -/
theorem eventually_pos_form_cuspPoint (A : Axis V) (g : FreeGroup (Fin 2)) :
    ∀ᶠ s in atTop, 0 < form (cuspPoint (s, 0)) (boost g A.e) *
      form (cuspPoint (-s, 0)) (boost g A.e) := by
  set v := boost g A.e
  have ha : form corner₀ v ≠ 0 := by
    rw [show form corner₀ v = form (boost g⁻¹ corner₀) A.e by
      rw [← form_boost g⁻¹, boost_inv_boost]]
    exact form_boost_corner_ne_zero A g⁻¹
  have h16 : 16 * form corner₀ v ≠ 0 := mul_ne_zero (by norm_num) ha
  have h1 := tendsto_quadratic h16 (4 * form (0, 1, -1) v)
    (form corner₀ v / 2 + form (1 / 4, -(1 / 4), -(1 / 4)) v)
  have h2 := tendsto_quadratic h16 (-(4 * form (0, 1, -1) v))
    (form corner₀ v / 2 + form (1 / 4, -(1 / 4), -(1 / 4)) v)
  filter_upwards [h1.eventually (eventually_gt_atTop 0), h2.eventually (eventually_gt_atTop 0)]
    with s e1 e2
  rw [form_cuspPoint, form_cuspPoint]
  nlinarith [mul_pos e1 e2, sq_pos_of_ne_zero h16]

/-- An element is a translation along an axis or along horocycles at a translate of the vertex. -/
theorem nonempty_axis_or_exists_cusp_strip {W : FreeGroup (Fin 2)} (hW : W ≠ 1) :
    Nonempty (Axis W) ∨ ∃ (g : FreeGroup (Fin 2)) (κ : ℝ) (S : Strip W), κ ≠ 0 ∧
      (∀ z ∈ disc, (S.coord z).2 = height (act g⁻¹ z)) ∧
      ∀ t, S.toFun (t, 0) = pr (boost g (cuspPoint (κ * t, 0))) := by
  obtain ⟨U, n, hn, hU, rfl⟩ := exists_isPrimitive_pow hW
  rcases isPeripheral_or_nonempty_axis hU with ⟨g, hg | hg⟩ | ⟨⟨A⟩⟩
  · subst hg
    refine Or.inr ⟨g, n, (cuspStrip.conj g).pow hn, Nat.cast_ne_zero.2 hn, fun z _ => rfl,
      fun t => ?_⟩
    exact act_pr (cuspPoint_spec _).2.2.2.1.ne'
  · subst hg
    refine Or.inr ⟨g, -n, (cuspStrip.reverse.conj g).pow hn, by simpa using hn, fun z _ => rfl,
      fun t => ?_⟩
    show act g (pr (cuspPoint (-(n * t), 0))) = _
    rw [act_pr (cuspPoint_spec _).2.2.2.1.ne', neg_mul]
  · exact Or.inl ⟨A.pow hn⟩

/-- An element with an axis fixes no translate of the vertex. -/
theorem boost_boost_corner_ne (A : Axis V) (g : FreeGroup (Fin 2)) :
    boost V (boost g corner₀) ≠ boost g corner₀ := fun h => by
  have h1 := A.eq_smul_of_fix one_ne_zero (by rwa [zpow_one] : boost (V ^ (1 : ℤ)) _ = _)
  refine form_boost_corner_ne_zero A g ?_
  have h2 : form (boost g corner₀) (boost g corner₀) = 0 := by
    rw [form_boost, causal_corner.2.1]
  nth_rw 1 2 [h1] at h2
  simp only [form_smul_left, form_smul_right, A.form_ee] at h2
  nlinarith

/-! ### Charts of strips -/

/-- The coordinates of a strip are a chart, if need be after a reflection. -/
theorem exists_discChart_strip {W : FreeGroup (Fin 2)} (S : Strip W) :
    ∃ (Φ : DiscChart W) (ε : ℝ), ε * ε = 1 ∧
      ∀ z, Φ.toFun z = ((S.coord z).1, ε * (S.coord z).2) :=
  exists_discChart_of_inverse S.coord S.toFun S.contDiffAt_coord S.contDiff_toFun S.mem_disc
    S.toFun_coord S.coord_toFun fun z hz => by rw [S.coord_act hz]; ext <;> simp

variable {W W' g : FreeGroup (Fin 2)}

/-- Linked ends leave no common period. -/
theorem LinkedEnds.hasNoCommonPeriod (h : LinkedEnds W W' g) : HasNoCommonPeriod W W' g := by
  obtain ⟨Φ, L, hL, T, hT⟩ := h
  intro m n e
  by_contra hn
  set y : ℝ → ℝ := fun t => (Φ.toFun (act g (L t))).2
  have hper : Function.Periodic y n := fun t => by
    simp only [y]
    rw [act_zpow_apply hL, ← act_mul _ _ (hL.2.1 t), ← e, act_mul _ _ (hL.2.1 t),
      Φ.height_act_zpow m (act_mem_disc _ (hL.2.1 t))]
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * |T|)
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hlarge : 2 * |T| < |(n : ℝ)| * k := by nlinarith [abs_nonneg T]
  have key := hT |T| (le_abs_self T) (|T| - |(n : ℝ)| * k) (by linarith [le_abs_self T])
  have e2 : y (|T| - |(n : ℝ)| * k) = y |T| := by
    rcases abs_choice (n : ℝ) with h | h <;> rw [h]
    · rw [mul_comm, hper.sub_nat_mul_eq]
    · rw [neg_mul, sub_neg_eq_add, mul_comm, hper.nat_mul k]
  simp only [y] at e2
  rw [e2] at key
  exact (mul_self_nonneg _).not_gt key

/-- In the chart of a strip the ends separate when the second coordinates of the strip do. -/
theorem exists_mul_neg_of_linkedEnds (h : LinkedEnds W W' g) (S : Strip W) {L : ℝ → ℝ × ℝ}
    (hL : IsEquivariantCurve W' L) : ∃ T : ℝ, ∀ s ≥ T, ∀ t ≤ -T,
      (S.coord (act g (L s))).2 * (S.coord (act g (L t))).2 < 0 := by
  obtain ⟨Φ, ε, hε, hΦ⟩ := exists_discChart_strip S
  obtain ⟨T, hT⟩ := (linkedEnds_iff_separates h.hasNoCommonPeriod Φ hL).1 h
  refine ⟨T, fun s hs t ht => ?_⟩
  have := hT s hs t ht
  simp only [hΦ] at this
  rwa [mul_mul_mul_comm, hε, one_mul] at this

/-- The side of one axis along another. -/
theorem coord_act_axis_line (A : Axis W) (A' : Axis W') (g : FreeGroup (Fin 2)) (t : ℝ) :
    (A.strip.coord (act g (A'.strip.line (fun _ => 0) t))).2 =
      -form (A'.pt t) (boost g⁻¹ A.e) := by
  have e : A'.point (t, 0) = A'.pt t := by simp [Axis.point]
  rw [Strip.line, A'.strip_toFun, e, act_pr (A'.timelike_pt t).1.ne',
    A.strip_coord_pr (timelike_boost g (A'.timelike_pt t)) (by rw [form_boost, A'.form_pt_pt]),
    ← form_boost g (A'.pt t) (boost g⁻¹ A.e), boost_boost_inv]

/-- **Linked ends of two axes.**  They are linked exactly when the axes cross. -/
theorem linkedEnds_iff_abs_form_lt (A : Axis W) (A' : Axis W') (g : FreeGroup (Fin 2)) :
    LinkedEnds W W' g ↔ |form A.e (boost g A'.e)| < 1 := by
  set v := boost g⁻¹ A.e
  have hL := A'.strip.isEquivariantCurve_line (σ := fun _ => 0) continuous_const fun _ => rfl
  have hS : form A'.e v = form A.e (boost g A'.e) := by
    rw [← form_boost g, boost_boost_inv, form_comm]
  have hgram : form A'.f v ^ 2 - form A'.h v ^ 2 = form A.e (boost g A'.e) ^ 2 - 1 := by
    rw [sq_sub_sq A' v, hS, form_boost, A.form_ee]
    ring
  rw [← sq_lt_one_iff_abs_lt_one]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hle
    obtain ⟨T, hT⟩ := exists_mul_neg_of_linkedEnds h A.strip hL
    have := hT T le_rfl (-T) le_rfl
    rw [coord_act_axis_line, coord_act_axis_line, neg_mul_neg, form_pt, form_pt] at this
    exact this.not_ge (mul_hyperbola_nonneg (by linarith [not_lt.1 hle]) _ _)
  · obtain ⟨Φ, ε, hε, hΦ⟩ := exists_discChart_strip A.strip
    refine ⟨Φ, _, hL, ?_⟩
    set P := form A'.f v
    set R := form A'.h v
    have h1 := tendsto_hyperbola (P := P) (R := R) (by linarith)
    have h2 := tendsto_hyperbola (P := P) (R := -R) (by rw [neg_sq]; linarith)
    obtain ⟨U, hU⟩ := eventually_atTop.1
      ((h1.eventually (eventually_gt_atTop 0)).and (h2.eventually (eventually_gt_atTop 0)))
    refine ⟨|U| / |A'.ℓ|, fun s hs t ht => ?_⟩
    simp only [hΦ]
    rw [mul_mul_mul_comm, hε, one_mul, coord_act_axis_line, coord_act_axis_line, neg_mul_neg,
      form_pt, form_pt]
    have hl := abs_pos.2 A'.ℓ_ne
    have hs' : |U| ≤ |A'.ℓ| * s := by rw [mul_comm]; exact (div_le_iff₀ hl).1 hs
    have ht' : |U| ≤ |A'.ℓ| * -t := by rw [mul_comm]; exact (div_le_iff₀ hl).1 (by linarith)
    have a := hU _ (le_trans (le_abs_self U) hs')
    have b := hU _ (le_trans (le_abs_self U) ht')
    rcases abs_choice A'.ℓ with e | e <;> rw [e] at a b
    · rw [mul_neg, cosh_neg, sinh_neg] at b
      nlinarith [mul_pos a.1 b.2, sq_nonneg R]
    · rw [neg_mul, cosh_neg, sinh_neg] at a
      rw [neg_mul_neg] at b
      nlinarith [mul_pos a.2 b.1, sq_nonneg R]

/-- Functions that grow at both ends have logarithms of one sign there. -/
theorem log_mul_log_nonneg {q : ℝ → ℝ} (h : Tendsto q atTop atTop)
    (h' : Tendsto (fun s => q (-s)) atTop atTop) :
    ∀ᶠ s in atTop, 0 ≤ log (q s) * log (q (-s)) := by
  filter_upwards [h.eventually (eventually_ge_atTop 1), h'.eventually (eventually_ge_atTop 1)]
    with s e e' using mul_nonneg (log_nonneg e) (log_nonneg e')

/-- An element without an axis has linked ends with none. -/
theorem not_linkedEnds_of_isEmpty_axis (hW : W ≠ 1) (hW' : W' ≠ 1)
    (h : IsEmpty (Axis W) ∨ IsEmpty (Axis W')) (g : FreeGroup (Fin 2)) :
    ¬ LinkedEnds W W' g := by
  intro hl
  -- the unit vectors over the points of a horocycle
  have hheight : ∀ (k : FreeGroup (Fin 2)) {x : Space}, Timelike x → form x x = 1 →
      height (act k (pr x)) = log (form x (boost k⁻¹ corner₀)) := fun k x hx hx1 => by
    rw [act_pr hx.1.ne', height_pr (timelike_boost k hx) (by rw [form_boost, hx1]),
      ← form_boost k x (boost k⁻¹ corner₀), boost_boost_inv]
  have large : ∀ {κ T : ℝ} {p : ℝ → ℝ}, κ ≠ 0 → (∀ᶠ s in atTop, 0 ≤ p s * p (-s)) →
      ∃ t, T ≤ t ∧ 0 ≤ p (κ * t) * p (κ * -t) := by
    intro κ T p hκ hp
    obtain ⟨U, hU⟩ := eventually_atTop.1 hp
    have hk := abs_pos.2 hκ
    refine ⟨max T (U / |κ|), le_max_left _ _, ?_⟩
    set t := max T (U / |κ|)
    have ht : U ≤ |κ| * t := by rw [mul_comm]; exact (div_le_iff₀ hk).1 (le_max_right _ _)
    rcases abs_choice κ with e | e <;> rw [e] at ht
    · simpa [mul_neg] using hU _ ht
    · simpa [mul_neg, neg_mul, mul_comm] using hU _ ht
  rcases nonempty_axis_or_exists_cusp_strip hW with ⟨⟨A⟩⟩ | ⟨k, κ, S, hκ, hcoord, -⟩
  · rcases nonempty_axis_or_exists_cusp_strip hW' with hA' | ⟨k', κ', S', hκ', -, hline⟩
    · exact h.elim (fun h => h.false A) fun h => h.false hA'.some
    have hL := S'.isEquivariantCurve_line (σ := fun _ => 0) continuous_const fun _ => rfl
    obtain ⟨T, hT⟩ := exists_mul_neg_of_linkedEnds hl A.strip hL
    have key : ∀ t, (A.strip.coord (act g (S'.line (fun _ => 0) t))).2 =
        -form (cuspPoint (κ' * t, 0)) (boost (g * k')⁻¹ A.e) := fun t => by
      obtain ⟨h1, -, -, h4⟩ := cuspPoint_spec (κ' * t, 0)
      have ht := timelike_boost k' h4
      rw [Strip.line, hline, act_pr ht.1.ne', ← boost_mul_apply,
        A.strip_coord_pr (timelike_boost _ h4) (by rw [form_boost, h1]),
        ← form_boost (g * k') _ (boost (g * k')⁻¹ A.e), boost_boost_inv]
    obtain ⟨t, ht, hnn⟩ := large (T := T)
      (p := fun s => -form (cuspPoint (s, 0)) (boost (g * k')⁻¹ A.e)) hκ'
      ((eventually_pos_form_cuspPoint A (g * k')⁻¹).mono fun s hs => by
        rw [neg_mul_neg]; exact hs.le)
    have := hT t ht (-t) (by linarith)
    rw [key, key] at this
    exact hnn.not_gt this
  · rcases nonempty_axis_or_exists_cusp_strip hW' with ⟨⟨A'⟩⟩ | ⟨k', κ', S', hκ', -, hline⟩
    · have hL := A'.strip.isEquivariantCurve_line (σ := fun _ => 0) continuous_const fun _ => rfl
      obtain ⟨T, hT⟩ := exists_mul_neg_of_linkedEnds hl S hL
      have key : ∀ t, (S.coord (act g (A'.strip.line (fun _ => 0) t))).2 =
          log (form (A'.pt t) (boost (k⁻¹ * g)⁻¹ corner₀)) := fun t => by
        have e : A'.point (t, 0) = A'.pt t := by simp [Axis.point]
        rw [hcoord _ (act_mem_disc _ (hL.2.1 t)), ← act_mul _ _ (hL.2.1 t), Strip.line,
          A'.strip_toFun, e, hheight _ (A'.timelike_pt t) (A'.form_pt_pt t)]
      obtain ⟨hp, hm⟩ := tendsto_form_pt_corner A' (k⁻¹ * g)⁻¹
      obtain ⟨t, ht, hnn⟩ := large (T := T) one_ne_zero
        (log_mul_log_nonneg hp (hm.comp tendsto_neg_atTop_atBot))
      rw [one_mul, one_mul] at hnn
      have := hT t ht (-t) (by linarith)
      rw [key, key] at this
      exact hnn.not_gt this
    · have hL := S'.isEquivariantCurve_line (σ := fun _ => 0) continuous_const fun _ => rfl
      obtain ⟨T, hT⟩ := exists_mul_neg_of_linkedEnds hl S hL
      have key : ∀ t, (S.coord (act g (S'.line (fun _ => 0) t))).2 =
          log (form (cuspPoint (κ' * t, 0)) (boost (k⁻¹ * g * k')⁻¹ corner₀)) := fun t => by
        obtain ⟨h1, -, -, h4⟩ := cuspPoint_spec (κ' * t, 0)
        rw [hcoord _ (act_mem_disc _ (hL.2.1 t)), ← act_mul _ _ (hL.2.1 t), Strip.line, hline,
          ← act_pr h4.1.ne', ← act_mul _ _ (pr_mem_disc h4), hheight _ h4 h1]
      have hev : ∀ᶠ s in atTop,
          0 ≤ log (form (cuspPoint (s, 0)) (boost (k⁻¹ * g * k')⁻¹ corner₀)) *
            log (form (cuspPoint (-s, 0)) (boost (k⁻¹ * g * k')⁻¹ corner₀)) := by
        rcases tendsto_form_cuspPoint_corner (k⁻¹ * g * k')⁻¹ with ⟨hp, hm⟩ | hc
        · exact log_mul_log_nonneg hp hm
        · exact Eventually.of_forall fun s => by rw [hc s, hc (-s)]; exact mul_self_nonneg _
      obtain ⟨t, ht, hnn⟩ := large (T := T)
        (p := fun s => log (form (cuspPoint (s, 0)) (boost (k⁻¹ * g * k')⁻¹ corner₀))) hκ' hev
      have := hT t ht (-t) (by linarith)
      rw [key, key] at this
      exact hnn.not_gt this

/-! ### Words -/

open CurvePairing CurveUniqueness PuncturedTorus

variable {k k' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4}

/-- The product of the letters of a turning word fixes a translate of the vertex. -/
theorem exists_boost_corner_of_isTurning (h : IsTurning w) :
    ∃ g, boost (periodWord w) (boost g corner₀) = boost g corner₀ := by
  obtain ⟨ε, hε, hstep⟩ := h
  have hall : ∀ n : ℕ, w (stepIdx k n) = w (stepIdx k 0) + ε * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, stepIdx_add_one, hstep, ih]
      push_cast
      ring
  obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 3 := by
    have e := hall (k + 1)
    rw [show stepIdx k ((k + 1 : ℕ) : ℤ) = stepIdx k 0 from Fin.ext (by simp [stepIdx]),
      left_eq_add] at e
    have h4 : ((k + 1 : ℕ) : ZMod 4) = 0 := by
      rcases hε with rfl | rfl
      · rwa [one_mul] at e
      · rwa [neg_one_mul, neg_eq_zero] at e
    obtain ⟨c, hc⟩ := (CharP.cast_eq_zero_iff (ZMod 4) 4 (k + 1)).1 h4
    exact ⟨c - 1, by omega⟩
  have hw : w = squareLoop (w (stepIdx _ 0)) ε m := funext fun i => by
    have e := hall i
    rwa [stepIdx_val] at e
  have key : ∀ b ε : ZMod 4, ε = 1 ∨ ε = -1 → ∃ j : Fin 4,
      let X := [dirLetter b, dirLetter (b + ε), dirLetter (b + 2 * ε), dirLetter (b + 3 * ε)]
      FreeGroup.mk X = FreeGroup.mk (X.take j) * commutator₀ * (FreeGroup.mk (X.take j))⁻¹ ∨
        FreeGroup.mk X =
          FreeGroup.mk (X.take j) * commutator₀⁻¹ * (FreeGroup.mk (X.take j))⁻¹ := by
    decide +kernel
  obtain ⟨p, hp⟩ : ∃ p, boost (FreeGroup.mk [dirLetter (w (stepIdx _ 0)),
      dirLetter (w (stepIdx _ 0) + ε), dirLetter (w (stepIdx _ 0) + 2 * ε),
      dirLetter (w (stepIdx _ 0) + 3 * ε)]) (boost p corner₀) = boost p corner₀ := by
    obtain ⟨j, e | e⟩ := key (w (stepIdx _ 0)) ε hε
    · exact ⟨_, by rw [e, boost_mul_apply, boost_mul_apply, boost_inv_boost, cusp₀.boost_corner]⟩
    · exact ⟨_, by rw [e, boost_mul_apply, boost_mul_apply, boost_inv_boost,
        cusp₀.reverse.boost_corner]⟩
  refine ⟨p, ?_⟩
  rw [hw, periodWord_squareLoop]
  generalize m + 1 = n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, boost_mul_apply, hp, ih]

/-- **Linked ends of two words** are their crossings. -/
theorem linkedEnds_iff_crosses (A : Axis (periodWord w)) (A' : Axis (periodWord w'))
    (g : FreeGroup (Fin 2)) :
    LinkedEnds (periodWord w) (periodWord w') g ↔ Crosses A A' g :=
  linkedEnds_iff_abs_form_lt A A' g

/-- A turning word has linked ends with no word. -/
theorem not_linkedEnds_of_isTurning (hw : IsReducedWord w) (hw' : IsReducedWord w')
    (h : IsTurning w ∨ IsTurning w') (g : FreeGroup (Fin 2)) :
    ¬ LinkedEnds (periodWord w) (periodWord w') g :=
  not_linkedEnds_of_isEmpty_axis (periodWord_ne_one hw) (periodWord_ne_one hw')
    (h.imp (fun h => ⟨fun A => (exists_boost_corner_of_isTurning h).elim (boost_boost_corner_ne A)⟩)
      fun h => ⟨fun A => (exists_boost_corner_of_isTurning h).elim (boost_boost_corner_ne A)⟩) g

end BorderedFloer.CurveFloer
