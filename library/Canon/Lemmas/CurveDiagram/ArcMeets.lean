/-
Rounding arcs of the example chains and the points where they meet their diagrams.
-/
import Canon.Lemmas.CurveDiagram.WeakBigon
import Canon.Lemmas.CurveDiagram.KinkGon
import Canon.Lemmas.CurveDiagram.KinkedChain
import Canon.Lemmas.CurveDiagram.PuncturedLens
import Canon.Lemmas.CurveDiagram.TurnArcs

/-!
# Where the rounding arcs of the example chains meet their diagrams

The arcs that round the corners of the example chains on the monogon, the kinked loop, the
kinked arc and the lens meet the curves of their diagrams at their two ends only.  On the
monogon there is also an arc that crosses the arc of the monogon once more than the chord does,
although it represents the same turn.

## Main results

* `CurveDiagram.curve_monogonArc_eq_of_mem_range`: an arc at the marked point of the monogon
  that meets the circle of the monogon at its ends only.
* `CurveDiagram.zigArc`, `CurveDiagram.mk_chordArc_eq_mk_zigArc`,
  `CurveDiagram.three_le_encard_range_zigArc_inter`: the arc with a detour across the circle.
* `CurveDiagram.curve_kinkedLoop_eq_of_mem_range_kinkTurn`,
  `CurveDiagram.curve_kinkedArc_eq_of_mem_range_nearArc`,
  `CurveDiagram.curve_lensArcs_eq_of_mem_range_lensArc`: the rounding arcs of the kink, of the
  kinked arc and of the lens.
* `CurveDiagram.wideArc`: the chord near the marked point of the kinked arc, in a disc that
  contains the crossing.
-/

open Set Topology

namespace CurveDiagram

/-! ### Straight paths in a disc -/

/-- A straight path from a point of a closed disc to a point of the open disc lies in the open
disc after its start. -/
theorem norm_linePath_sub_lt {c p q : ℂ} {r : ℝ} (hp : ‖p - c‖ ≤ r) (hq : ‖q - c‖ < r)
    {t : unitInterval} (ht : t ≠ 0) : ‖linePath p q t - c‖ < r := by
  have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e ↦ ht (Subtype.ext e.symm)
  have e : linePath p q t - c = (1 - (t : ℝ)) • (p - c) + (t : ℝ) • (q - c) := by
    change p + (t : ℝ) • (q - p) - c = _
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [e]
  calc ‖(1 - (t : ℝ)) • (p - c) + (t : ℝ) • (q - c)‖
      ≤ ‖(1 - (t : ℝ)) • (p - c)‖ + ‖(t : ℝ) • (q - c)‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖p - c‖ + (t : ℝ) * ‖q - c‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2),
        Real.norm_of_nonneg t.2.1]
    _ < (1 - (t : ℝ)) * r + (t : ℝ) * r := by
      nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.2 t.2.2), mul_lt_mul_of_pos_left hq h0]
    _ = r := by ring

/-- A straight path from a point of an open disc to a point of the closed disc lies in the open
disc before its end. -/
theorem norm_linePath_sub_lt' {c p q : ℂ} {r : ℝ} (hp : ‖p - c‖ < r) (hq : ‖q - c‖ ≤ r)
    {t : unitInterval} (ht : t ≠ 1) : ‖linePath p q t - c‖ < r := by
  have h1 : (0 : ℝ) < 1 - t := sub_pos.2 (lt_of_le_of_ne t.2.2 fun e ↦ ht (Subtype.ext e))
  have e : linePath p q t - c = (1 - (t : ℝ)) • (p - c) + (t : ℝ) • (q - c) := by
    change p + (t : ℝ) • (q - p) - c = _
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [e]
  calc ‖(1 - (t : ℝ)) • (p - c) + (t : ℝ) • (q - c)‖
      ≤ ‖(1 - (t : ℝ)) • (p - c)‖ + ‖(t : ℝ) • (q - c)‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖p - c‖ + (t : ℝ) * ‖q - c‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2),
        Real.norm_of_nonneg t.2.1]
    _ < (1 - (t : ℝ)) * r + (t : ℝ) * r := by
      nlinarith [mul_lt_mul_of_pos_left hp h1, mul_le_mul_of_nonneg_left hq t.2.1]
    _ = r := by ring

/-! ### The monogon -/

/-- An arc at the marked point of the monogon which meets the circle of the monogon at its two
ends only: a point of the arc of the monogon that lies on it is one of its two ends. -/
theorem curve_monogonArc_eq_of_mem_range {σ τ : monogonArc.WeakSegment} {e₁ e₂ : Bool}
    (T : σ.TurnArc τ e₁ e₂) (hT : ∀ t : unitInterval, ‖T.arc t - 1‖ = 1 → t = 0 ∨ t = 1)
    (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s : ℝ}
    (h : monogonArc.curve c s ∈ range T.arc) :
    monogonArc.curve c s = monogonArc.curve σ.comp T.fst ∨
      monogonArc.curve c s = monogonArc.curve τ.comp T.snd := by
  obtain ⟨t, ht⟩ := h
  rcases hT t (by rw [ht]; exact norm_curve_monogonArc_sub c s) with rfl | rfl
  · exact .inl (by rw [← ht, Path.source])
  · exact .inr (by rw [← ht, Path.target])

/-- An arc at the marked point of the monogon which meets the circle of the monogon at its two
ends only meets it in as few points as any arc between the same two points. -/
theorem encard_range_inter_sphere_le {σ τ : monogonArc.WeakSegment} {e₁ e₂ : Bool}
    (T T' : σ.TurnArc τ e₁ e₂) (hT : ∀ t : unitInterval, ‖T.arc t - 1‖ = 1 → t = 0 ∨ t = 1)
    (hf : T'.fst = T.fst) (hs : T'.snd = T.snd) :
    (range T.arc ∩ Metric.sphere 1 1).encard ≤ (range T'.arc ∩ Metric.sphere 1 1).encard := by
  refine WeakSegment.TurnArc.encard_range_arc_inter_le T T' hf hs
    (mem_sphere_iff_norm.2 (norm_curve_monogonArc_sub _ _))
    (mem_sphere_iff_norm.2 (norm_curve_monogonArc_sub _ _)) ?_
  rintro _ ⟨⟨t, rfl⟩, hz⟩
  rcases hT t (mem_sphere_iff_norm.1 hz) with rfl | rfl
  · exact .inl T.arc.source
  · exact .inr T.arc.target

/-- The points `1 - i` and `1 + i` are different. -/
theorem one_sub_I_ne_one_add_I : (1 - Complex.I : ℂ) ≠ 1 + Complex.I := fun h ↦ by
  have h1 := congrArg Complex.im h
  norm_num at h1

/-- The chord meets the circle of the monogon at its two ends only. -/
theorem eq_zero_or_eq_one_of_norm_chordArc {t : unitInterval} (h : ‖chordArc.arc t - 1‖ = 1) :
    t = 0 ∨ t = 1 :=
  eq_zero_or_eq_one_of_norm_linePath_sub (c := 1) (p := 1 - Complex.I) (q := 1 + Complex.I)
    (by simp) (by simp) one_sub_I_ne_one_add_I h

/-- The chord run backwards meets the circle of the monogon at its two ends only. -/
theorem eq_zero_or_eq_one_of_norm_backArc {t : unitInterval} (h : ‖backArc.arc t - 1‖ = 1) :
    t = 0 ∨ t = 1 :=
  eq_zero_or_eq_one_of_norm_linePath_sub (c := 1) (p := 1 + Complex.I) (q := 1 - Complex.I)
    (by simp) (by simp) one_sub_I_ne_one_add_I.symm h

/-- A chord of the circle of the monogon between two different parameters meets the circle at
its two ends only. -/
theorem eq_zero_or_eq_one_of_norm_chordTurnArc (σ τ : monogonArc.WeakSegment) (e₁ e₂ : Bool)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a ≠ b) {t : unitInterval}
    (h : ‖(chordTurnArc σ τ e₁ e₂ a b ha hb).arc t - 1‖ = 1) : t = 0 ∨ t = 1 :=
  eq_zero_or_eq_one_of_norm_linePath_sub (norm_curve_monogonArc_sub _ a)
    (norm_curve_monogonArc_sub _ b) (fun e ↦ hab (eq_of_curve_monogonArc_eq _ _ ha hb e)) h

/-- A point of the circle of the monogon on the path with a curl is one of its two ends. -/
theorem eq_of_mem_range_curlPath {z : ℂ} (hz : z ∈ range curlPath) (h : ‖z - 1‖ = 1) :
    z = 1 - Complex.I ∨ z = 1 + Complex.I := by
  have hA : ‖(1 - Complex.I : ℂ) - 1‖ ≤ 1 := by simp
  have hB : ‖(1 + Complex.I / 2 : ℂ) - 1‖ < 1 := by
    rw [add_sub_cancel_left, norm_div, Complex.norm_I, Complex.norm_two]
    norm_num
  have hC : ‖(1 / 2 : ℂ) - 1‖ < 1 := by
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by ring, norm_neg, norm_div, norm_one, Complex.norm_two]
    norm_num
  have hD : ‖(3 / 2 : ℂ) - 1‖ < 1 := by
    rw [show (3 / 2 : ℂ) - 1 = 1 / 2 by ring, norm_div, norm_one, Complex.norm_two]
    norm_num
  have hE : ‖(1 + Complex.I : ℂ) - 1‖ ≤ 1 := by simp
  rw [curlPath, Path.trans_range, Path.trans_range, Path.trans_range] at hz
  rcases hz with (⟨t, rfl⟩ | ⟨t, rfl⟩) | (⟨t, rfl⟩ | ⟨t, rfl⟩)
  · by_cases ht : t = 0
    · exact .inl (by rw [ht, Path.source])
    · exact absurd h (norm_linePath_sub_lt hA hB ht).ne
  · exact absurd h (mem_ball_iff_norm.1 (linePath_mem (convex_ball (1 : ℂ) 1)
      (mem_ball_iff_norm.2 hB) (mem_ball_iff_norm.2 hC) t)).ne
  · exact absurd h (mem_ball_iff_norm.1 (linePath_mem (convex_ball (1 : ℂ) 1)
      (mem_ball_iff_norm.2 hC) (mem_ball_iff_norm.2 hD) t)).ne
  · by_cases ht : t = 1
    · exact .inr (by rw [ht, Path.target])
    · exact absurd h (norm_linePath_sub_lt' hD hE ht).ne

/-- A point of the arc of the monogon on the arc with a curl is one of the two ends of this
arc. -/
theorem curve_monogonArc_eq_of_mem_range_curlArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL)
    {s : ℝ} (h : monogonArc.curve c s ∈ range curlArc.arc) :
    monogonArc.curve c s = monogonArc.curve monogonSeg.comp curlArc.fst ∨
      monogonArc.curve c s = monogonArc.curve monogonSeg.comp curlArc.snd := by
  have h' : monogonArc.curve c s ∈ range curlPath := h
  rcases eq_of_mem_range_curlPath h' (norm_curve_monogonArc_sub c s) with e | e
  · exact .inl (e.trans (curve_monogonArc_three_quarters _).symm)
  · exact .inr (e.trans (curve_monogonArc_quarter _).symm)

/-- Every point of the circle of centre `1` and radius `1` lies on the arc of the monogon. -/
theorem mem_image_curve_monogonArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {z : ℂ}
    (h : ‖z - 1‖ = 1) : z ∈ monogonArc.curve c '' uIcc (0 : ℝ) 1 := by
  obtain ⟨u, hu, he⟩ := exists_mem_Ico_exp_two_pi_I_mul_eq h
  rw [uIcc_of_le zero_le_one]
  refine ⟨u, Ico_subset_Icc_self hu, ?_⟩
  rw [curve_monogonArc c (Ico_subset_Icc_self hu), he]
  ring

/-! ### The monogon: an arc with a detour across the circle -/

/-- Two arcs at the marked point of the monogon which give the same loop have the same ends on
the arc of the monogon and the same path. -/
theorem eq_of_monogonLoop_eq {T T' : monogonSeg.TurnArc monogonSeg true false}
    (h : ∀ s : unitInterval, monogonLoop T s = monogonLoop T' s) :
    T.fst = T'.fst ∧ T.snd = T'.snd ∧ ∀ u, T.arc u = T'.arc u := by
  have h0 : monogonArc.curve monogonSeg.comp T.snd = monogonArc.curve monogonSeg.comp T'.snd := by
    have h2 := h 0
    rwa [Path.source, Path.source] at h2
  have h1 : monogonArc.curve monogonSeg.comp T.fst = monogonArc.curve monogonSeg.comp T'.fst := by
    have h2 := h ⟨1 / 2, by norm_num, by norm_num⟩
    rw [monogonLoop, monogonLoop, trans_half_left _ _ 1 _ (by norm_num),
      trans_half_left _ _ 1 _ (by norm_num), Path.target, Path.target] at h2
    exact h2
  refine ⟨injOn_curve_monogonArc _ (Ioo_subset_Ico_self (fst_turnArc_monogonArc_mem T))
    (Ioo_subset_Ico_self (fst_turnArc_monogonArc_mem T')) h1,
    injOn_curve_monogonArc _ (Ioo_subset_Ico_self (snd_turnArc_monogonArc_mem T))
      (Ioo_subset_Ico_self (snd_turnArc_monogonArc_mem T')) h0, fun u ↦ ?_⟩
  have hu : ((1 : ℝ) + u) / 2 ∈ unitInterval := ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
  rw [← trans_half_right (monogonArc.strandPath monogonSeg.comp T.snd T.fst) T.arc u
    ⟨_, hu⟩ rfl, ← trans_half_right (monogonArc.strandPath monogonSeg.comp T'.snd T'.fst)
    T'.arc u ⟨_, hu⟩ rfl]
  exact h _

/-- The point `6 / 5 + 6 i / 5` lies in `CurveDiagram.leftDisc`. -/
theorem six_fifths_mem_leftDisc : (6 / 5 + 6 / 5 * Complex.I : ℂ) ∈ leftDisc :=
  mem_leftDisc (by norm_num [abs_of_neg]) (by norm_num)

/-- A path from `1 - i` to `1 + i` with a detour: two straight pieces through the point
`6 / 5 + 6 i / 5`, which lies outside the circle of the monogon.  The first piece crosses the
circle at the point `72 / 61 + 60 i / 61`. -/
noncomputable def zigPath : Path (1 - Complex.I) (1 + Complex.I) :=
  (linePath (1 - Complex.I) (6 / 5 + 6 / 5 * Complex.I)).trans
    (linePath (6 / 5 + 6 / 5 * Complex.I) (1 + Complex.I))

/-- The path with a detour stays in `CurveDiagram.leftDisc`. -/
theorem zigPath_mem (t : unitInterval) : zigPath t ∈ leftDisc :=
  Path.trans_mem (linePath_mem convex_leftDisc one_sub_I_mem_leftDisc six_fifths_mem_leftDisc)
    (linePath_mem convex_leftDisc six_fifths_mem_leftDisc one_add_I_mem_leftDisc) t

/-- The path with a detour passes through the point `72 / 61 + 60 i / 61` of the circle of the
monogon. -/
theorem mem_range_zigPath : (72 / 61 + 60 / 61 * Complex.I : ℂ) ∈ range zigPath := by
  rw [zigPath, Path.trans_range]
  refine .inl ⟨⟨55 / 61, by norm_num, by norm_num⟩, ?_⟩
  change (1 - Complex.I : ℂ) + ((55 / 61 : ℝ)) • ((6 / 5 + 6 / 5 * Complex.I) - (1 - Complex.I))
    = _
  rw [Complex.real_smul]
  push_cast
  ring

/-- The arc at the puncture of the monogon along the path with a detour, between the same two
points as the chord. -/
noncomputable def zigArc : monogonSeg.TurnArc monogonSeg true false :=
  monogonTurn (3 / 4) (1 / 4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (zigPath.cast (curve_monogonArc_three_quarters _) (curve_monogonArc_quarter _))
    fun t ↦ mem_closedBall_of_mem_leftDisc (zigPath_mem t)

/-- The arc with a detour represents the same turn as the chord: the two arcs have the same ends
and lie in a convex part of their disc which misses the marked point. -/
theorem mk_chordArc_eq_mk_zigArc :
    Quot.mk WeakSegment.TurnArc.Slides chordArc = Quot.mk _ zigArc := by
  have hc : ∀ t, chordArc.arc t ∈ leftDisc := fun t ↦
    linePath_mem convex_leftDisc one_sub_I_mem_leftDisc one_add_I_mem_leftDisc t
  have h1 : ∀ t, monogonArc.strandPath monogonSeg.comp chordArc.fst zigArc.fst t ∈ leftDisc := by
    intro t
    change monogonArc.curve monogonSeg.comp ((3 / 4 : ℝ) + t * (3 / 4 - 3 / 4)) ∈ leftDisc
    rw [sub_self, mul_zero, add_zero, curve_monogonArc_three_quarters]
    exact one_sub_I_mem_leftDisc
  have h2 : ∀ t, monogonArc.strandPath monogonSeg.comp zigArc.snd chordArc.snd t ∈ leftDisc := by
    intro t
    change monogonArc.curve monogonSeg.comp ((1 / 4 : ℝ) + t * (1 / 4 - 1 / 4)) ∈ leftDisc
    rw [sub_self, mul_zero, add_zero, curve_monogonArc_quarter]
    exact one_add_I_mem_leftDisc
  obtain ⟨F, hF⟩ := exists_homotopy_of_convex convex_leftDisc chordArc.arc
    ((monogonArc.strandPath monogonSeg.comp chordArc.fst zigArc.fst).trans
      (zigArc.arc.trans (monogonArc.strandPath monogonSeg.comp zigArc.snd chordArc.snd))) hc
    (Path.trans_mem h1 (Path.trans_mem (fun t ↦ zigPath_mem t) h2))
  exact Quot.sound ⟨subset_rfl, F, fun x ↦ ⟨(mem_closedBall_of_mem_leftDisc (hF x)).1, fun h ↦
    (mem_closedBall_of_mem_leftDisc (hF x)).2 (Finset.mem_singleton.1 h)⟩⟩

/-- The arc with a detour meets the circle of the monogon in three points at least: its two
ends and the point where its first piece leaves the disc of the monogon. -/
theorem three_le_encard_range_zigArc_inter {X : Set ℂ} (hX : ∀ z : ℂ, ‖z - 1‖ = 1 → z ∈ X) :
    3 ≤ (range zigArc.arc ∩ X).encard := by
  have h3 : ({1 - Complex.I, 72 / 61 + 60 / 61 * Complex.I, 1 + Complex.I} : Set ℂ).encard = 3 :=
    encard_eq_three.2 ⟨_, _, _, fun h ↦ by
      have h1 := congrArg Complex.im h
      norm_num at h1, one_sub_I_ne_one_add_I, fun h ↦ by
      have h1 := congrArg Complex.im h
      norm_num at h1, rfl⟩
  rw [← h3]
  refine encard_le_encard ?_
  rintro z (rfl | rfl | rfl)
  · exact ⟨⟨0, zigPath.source⟩, hX _ (by simp)⟩
  · refine ⟨mem_range_zigPath, hX _ ?_⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  · exact ⟨⟨1, zigPath.target⟩, hX _ (by simp)⟩

/-- The arc with a detour leaves the arc of the monogon at the parameter `3 / 4`. -/
theorem fst_zigArc : zigArc.fst = 3 / 4 :=
  rfl

/-- The arc with a detour comes back to the arc of the monogon at the parameter `1 / 4`. -/
theorem snd_zigArc : zigArc.snd = 1 / 4 :=
  rfl

/-- The arc with a detour comes back to the arc of the monogon before the point where it leaves
it. -/
theorem snd_zigArc_mem : zigArc.snd ∈ uIcc (0 : ℝ) zigArc.fst \ {zigArc.fst} := by
  rw [fst_zigArc, snd_zigArc, uIcc_of_le (by norm_num)]
  exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The real part of a point of the first piece of the path with a detour. -/
theorem re_linePath_zig_left (u : unitInterval) :
    (linePath (1 - Complex.I) (6 / 5 + 6 / 5 * Complex.I) u).re = 1 + u / 5 := by
  rw [re_linePath]
  norm_num
  ring

/-- The real part of a point of the second piece of the path with a detour. -/
theorem re_linePath_zig_right (u : unitInterval) :
    (linePath (6 / 5 + 6 / 5 * Complex.I) (1 + Complex.I) u).re = 6 / 5 - u / 5 := by
  rw [re_linePath]
  norm_num
  ring

/-- The path with a detour lies on the right of the line `re z = 1`. -/
theorem one_le_re_zigPath (t : unitInterval) : 1 ≤ (zigPath t).re := by
  rw [zigPath, Path.trans_apply]
  split_ifs with h
  · rw [re_linePath_zig_left]
    change 1 ≤ 1 + 2 * (t : ℝ) / 5
    linarith [t.2.1]
  · rw [re_linePath_zig_right]
    change 1 ≤ 6 / 5 - (2 * (t : ℝ) - 1) / 5
    linarith [t.2.2]

/-- The path with a detour meets the line `re z = 1` at its two ends only. -/
theorem eq_zero_or_eq_one_of_re_zigPath {t : unitInterval} (h : (zigPath t).re = 1) :
    t = 0 ∨ t = 1 := by
  rw [zigPath, Path.trans_apply] at h
  split_ifs at h with h1
  · rw [re_linePath_zig_left] at h
    exact .inl (Subtype.ext (by
      change 1 + 2 * (t : ℝ) / 5 = 1 at h
      change (t : ℝ) = 0
      linarith))
  · rw [re_linePath_zig_right] at h
    exact .inr (Subtype.ext (by
      change 6 / 5 - (2 * (t : ℝ) - 1) / 5 = 1 at h
      change (t : ℝ) = 1
      linarith))

/-- The path with a detour has no double point. -/
theorem injective_zigPath : Function.Injective zigPath := by
  refine injective_trans _ _ (injective_linePath fun h ↦ ?_) (injective_linePath fun h ↦ ?_)
    fun s t h ↦ ?_
  · have h1 := congrArg Complex.im h
    norm_num at h1
  · have h1 := congrArg Complex.re h
    norm_num at h1
  · have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    rw [re_linePath_zig_left, re_linePath_zig_right] at hr
    rw [im_linePath, im_linePath] at hi
    norm_num at hi
    exact ⟨Subtype.ext (by change (s : ℝ) = 1; linarith),
      Subtype.ext (by change (t : ℝ) = 0; linarith)⟩

/-- A corner on the monogon without double point: a stretch of the arc of the monogon up to the
parameter `a`, then an injective path on the right of the line `re z = 1` that meets this line
at its two ends only, then a stretch of the arc from the parameter `b` on, when the two
stretches lie on the left of the line, meet it only at their ends `a` and `b`, and lie at
different heights. -/
theorem injective_corner_of_le_re (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {a b a₀ b₀ : ℝ}
    (L : Path (monogonArc.curve c a) (monogonArc.curve c b)) (hL : Function.Injective L)
    (hre : ∀ t, 1 ≤ (L t).re) (hre' : ∀ t, (L t).re = 1 → t = 0 ∨ t = 1)
    (hab : monogonArc.curve c a ≠ monogonArc.curve c b)
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hne : a₀ ≠ a)
    (hb : b ∈ Ioo (0 : ℝ) 1) (hb₀ : b₀ ∈ Ioo (0 : ℝ) 1) (hne' : b ≠ b₀)
    (hle1 : ∀ t : unitInterval, (monogonArc.curve c (a₀ + t * (a - a₀))).re ≤ 1)
    (hle3 : ∀ t : unitInterval, (monogonArc.curve c (b + t * (b₀ - b))).re ≤ 1)
    (h1 : ∀ t : unitInterval, (monogonArc.curve c (a₀ + t * (a - a₀))).re = 1 →
      a₀ + t * (a - a₀) = a)
    (h3 : ∀ t : unitInterval, (monogonArc.curve c (b + t * (b₀ - b))).re = 1 →
      b + t * (b₀ - b) = b)
    (him : ∀ s t : unitInterval, (monogonArc.curve c (a₀ + s * (a - a₀))).im ≠
      (monogonArc.curve c (b + t * (b₀ - b))).im) :
    Function.Injective ((monogonArc.strandPath c a₀ a).trans
      (L.trans (monogonArc.strandPath c b b₀))) := by
  have i1 := injective_strandPath_monogonArc c ha₀ ha hne
  have i3 := injective_strandPath_monogonArc c hb hb₀ hne'
  refine injective_trans _ _ i1 (injective_trans _ _ hL i3 fun s t h ↦ ?_) fun s t h ↦ ?_
  · have hs1 : (L s).re = 1 := le_antisymm (by rw [h]; exact hle3 t) (hre s)
    have ht : b + t * (b₀ - b) = b := h3 t (by
      rw [← hs1]
      exact congrArg Complex.re h.symm)
    have ht0 : t = 0 := Subtype.ext ((mul_eq_zero.1 (by linarith :
      (t : ℝ) * (b₀ - b) = 0)).resolve_right (sub_ne_zero.2 hne'.symm))
    rcases hre' s hs1 with rfl | rfl
    · refine absurd ?_ hab
      rw [← L.source, h, ht0, Path.source]
    · exact ⟨rfl, ht0⟩
  · rw [Path.trans_apply] at h
    split_ifs at h with ht
    · have hs1 : (L ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩).re = 1 :=
        le_antisymm (by rw [← h]; exact hle1 s) (hre _)
      have hs : a₀ + s * (a - a₀) = a := h1 s (by
        rw [← hs1]
        exact congrArg Complex.re h)
      have hs' : s = 1 := Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 (by
        change ((s : ℝ) - 1) * (a - a₀) = 0
        linarith)).resolve_right (sub_ne_zero.2 hne.symm)))
      rcases hre' _ hs1 with h0 | h0
      · exact ⟨hs', Subtype.ext (by
          have h2 := congrArg Subtype.val h0
          change 2 * (t : ℝ) = 0 at h2
          change (t : ℝ) = 0
          linarith)⟩
      · refine absurd ?_ hab
        rw [h0, hs', Path.target, Path.target] at h
        exact h
    · exact absurd (congrArg Complex.im h) (him s _)

/-- The corner of the monogon rounded along the arc with a detour has no double point: the
stretch of the arc of the monogon from the parameter `5 / 8` to the arc with a detour, this arc,
and the stretch of the arc of the monogon from it to the parameter `3 / 8`.  The detour crosses
the arc of the monogon farther off. -/
theorem injective_corner_zigArc :
    Function.Injective ((monogonArc.strandPath monogonSeg.comp (5 / 8) zigArc.fst).trans
      (zigArc.arc.trans (monogonArc.strandPath monogonSeg.comp zigArc.snd (3 / 8)))) := by
  have hJ : ∀ t : unitInterval, (5 / 8 : ℝ) + t * (3 / 4 - 5 / 8) ∈ Icc (5 / 8 : ℝ) (3 / 4) :=
    fun t ↦ strandParam_mem (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ t
  have hJ' : ∀ t : unitInterval, (1 / 4 : ℝ) + t * (3 / 8 - 1 / 4) ∈ Icc (1 / 4 : ℝ) (3 / 8) :=
    fun t ↦ strandParam_mem (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ t
  have hab : monogonArc.curve monogonSeg.comp (3 / 4) ≠
      monogonArc.curve monogonSeg.comp (1 / 4) := by
    rw [curve_monogonArc_three_quarters, curve_monogonArc_quarter]
    exact one_sub_I_ne_one_add_I
  change Function.Injective ((monogonArc.strandPath monogonSeg.comp (5 / 8) (3 / 4)).trans
    (zigArc.arc.trans (monogonArc.strandPath monogonSeg.comp (1 / 4) (3 / 8))))
  exact injective_corner_of_le_re (a := 3 / 4) (b := 1 / 4) _ zigArc.arc injective_zigPath
    one_le_re_zigPath
    (fun _ ↦ eq_zero_or_eq_one_of_re_zigPath) hab
    (⟨by norm_num, by norm_num⟩ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (⟨by norm_num, by norm_num⟩ : (5 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (by norm_num : (5 / 8 : ℝ) ≠ 3 / 4)
    (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (⟨by norm_num, by norm_num⟩ : (3 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (by norm_num : (1 / 4 : ℝ) ≠ 3 / 8)
    (fun t ↦ re_curve_monogonArc_le_one _ ⟨by linarith [(hJ t).1], (hJ t).2⟩)
    (fun t ↦ re_curve_monogonArc_le_one _ ⟨(hJ' t).1, by linarith [(hJ' t).2]⟩)
    (fun t h ↦ eq_three_quarters_of_re_curve_monogonArc _
      ⟨by linarith [(hJ t).1], by linarith [(hJ t).2]⟩ h)
    (fun t h ↦ eq_quarter_of_re_curve_monogonArc _
      ⟨by linarith [(hJ' t).1], by linarith [(hJ' t).2]⟩ h)
    fun s t ↦ ((im_curve_monogonArc_neg _ ⟨by linarith [(hJ s).1], by linarith [(hJ s).2]⟩).trans
      (im_curve_monogonArc_pos _ ⟨by linarith [(hJ' t).1], by linarith [(hJ' t).2]⟩)).ne

/-- The corner of the monogon can be rounded along the arc with a detour without double point,
between two parameters of the arc of the monogon on the two sides of this arc. -/
theorem exists_injective_corner_zigArc :
    ∃ c ∈ uIcc zigArc.snd zigArc.fst \ {zigArc.fst},
      ∃ d ∈ uIcc zigArc.snd zigArc.fst \ {zigArc.snd}, Function.Injective
        ((monogonArc.strandPath monogonSeg.comp c zigArc.fst).trans
          (zigArc.arc.trans (monogonArc.strandPath monogonSeg.comp zigArc.snd d))) := by
  refine ⟨5 / 8, ?_, 3 / 8, ?_, injective_corner_zigArc⟩
  · rw [fst_zigArc, snd_zigArc, uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · rw [fst_zigArc, snd_zigArc, uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The chord meets the circle of the monogon in two points at most. -/
theorem encard_range_chordArc_inter_le_two {X : Set ℂ} (hX : ∀ z ∈ X, ‖z - 1‖ = 1) :
    (range chordArc.arc ∩ X).encard ≤ 2 := by
  refine (encard_le_encard (t := {chordArc.arc 0, chordArc.arc 1}) ?_).trans
    ((encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num))
  rintro _ ⟨⟨t, rfl⟩, hz⟩
  rcases eq_zero_or_eq_one_of_norm_chordArc (hX _ hz) with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- A point of the arc of the monogon on the chord is one of the two ends of the chord. -/
theorem curve_monogonArc_eq_of_mem_range_chordArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL)
    {s : ℝ} (h : monogonArc.curve c s ∈ range chordArc.arc) :
    monogonArc.curve c s = monogonArc.curve monogonSeg.comp chordArc.fst ∨
      monogonArc.curve c s = monogonArc.curve monogonSeg.comp chordArc.snd :=
  curve_monogonArc_eq_of_mem_range chordArc (fun _ ↦ eq_zero_or_eq_one_of_norm_chordArc) c h

/-- A point of the arc of the monogon on the chord run backwards is one of the two ends of the
chord. -/
theorem curve_monogonArc_eq_of_mem_range_backArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL)
    {s : ℝ} (h : monogonArc.curve c s ∈ range backArc.arc) :
    monogonArc.curve c s = monogonArc.curve monogonSeg.comp backArc.fst ∨
      monogonArc.curve c s = monogonArc.curve monogonSeg.comp backArc.snd :=
  curve_monogonArc_eq_of_mem_range backArc (fun _ ↦ eq_zero_or_eq_one_of_norm_backArc) c h

/-- A point of the arc of the monogon on a chord of the weak bigon is one of the two ends of
this chord. -/
theorem curve_monogonArc_eq_of_mem_range_weakBigonArc (i : Fin 2)
    (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s : ℝ}
    (h : monogonArc.curve c s ∈ range (weakBigonArc i).arc) :
    monogonArc.curve c s = monogonArc.curve (weakBigonSeg i).comp (weakBigonArc i).fst ∨
      monogonArc.curve c s =
        monogonArc.curve (weakBigonSeg (finRotate 2 i)).comp (weakBigonArc i).snd :=
  curve_monogonArc_eq_of_mem_range (weakBigonArc i) (fun _ ht ↦
    eq_zero_or_eq_one_of_norm_chordTurnArc _ _ _ _ _ _ (by fin_cases i <;> norm_num) ht) c h

/-! ### The kink of the kinked loop -/

/-- A point of the kinked loop in the closed disc of centre `-1` and radius `1` has an angle
whose cosine is not positive: the rest of the kinked loop lies outside this disc. -/
theorem cos_nonpos_of_curve_kinkedLoop_mem (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) {s : ℝ}
    (h : kinkedLoop.curve c s ∈ Metric.closedBall (-1 : ℂ) 1) :
    Real.cos (2 * Real.pi * s) ≤ 0 := by
  have h1 : ‖kinkedLoop.curve c s + 1‖ ≤ 1 := by
    have h' := mem_closedBall_iff_norm.1 h
    rwa [sub_neg_eq_add] at h'
  have h2 : ‖kinkedLoop.curve c s + 1‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (kinkedLoop.curve c s + 1)]
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, re_curve_kinkedLoop, im_curve_kinkedLoop] at h2
  have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have e : (2 * Real.cos (2 * Real.pi * s) ^ 2 + Real.cos (2 * Real.pi * s) - 1 + 1) *
      (2 * Real.cos (2 * Real.pi * s) ^ 2 + Real.cos (2 * Real.pi * s) - 1 + 1) +
      (Real.sin (2 * Real.pi * s) * (1 + 2 * Real.cos (2 * Real.pi * s)) + 0) *
        (Real.sin (2 * Real.pi * s) * (1 + 2 * Real.cos (2 * Real.pi * s)) + 0) =
      (2 * Real.cos (2 * Real.pi * s) + 1) ^ 2 *
        (Real.sin (2 * Real.pi * s) ^ 2 + Real.cos (2 * Real.pi * s) ^ 2) := by
    ring
  rw [e, hsq, mul_one] at h2
  by_contra hc
  rw [not_le] at hc
  nlinarith

/-- A point of the kinked loop on the arc that rounds the corner of the kink is one of the two
ends of this arc: the kinked loop meets the vertical line of the arc inside the disc of the arc
at the parameters `7 / 12` and `5 / 12` only, up to a whole number of turns. -/
theorem curve_kinkedLoop_eq_of_mem_range_kinkTurn (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL)
    {s : ℝ} (h : kinkedLoop.curve c s ∈ range kinkTurn.arc) :
    kinkedLoop.curve c s = kinkedLoop.curve kinkSeg.comp kinkTurn.fst ∨
      kinkedLoop.curve c s = kinkedLoop.curve kinkSeg.comp kinkTurn.snd := by
  have hb : kinkedLoop.curve c s ∈ Metric.closedBall (-1 : ℂ) 1 := (kinkTurn.range_arc h).1
  obtain ⟨t, ht⟩ := h
  have hre : (kinkedLoop.curve c s).re = (kinkedLoop.curve kinkSeg.comp (7 / 12)).re := by
    rw [← ht, re_kinkTurn]
  rw [re_curve_kinkedLoop, re_curve_kinkedLoop] at hre
  have h0 := cos_nonpos_of_curve_kinkedLoop_mem c hb
  have h1 := cos_lt_of_mem_kink (s := 7 / 12) ⟨by norm_num, by norm_num⟩
  have hc : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * (7 / 12)) := by
    have h2 : (Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * (7 / 12))) *
        (2 * (Real.cos (2 * Real.pi * s) + Real.cos (2 * Real.pi * (7 / 12))) + 1) = 0 := by
      linear_combination hre
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · linarith
  rw [fst_kinkTurn, snd_kinkTurn, curve_kinkedLoop, curve_kinkedLoop, curve_kinkedLoop]
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hc
  · have hs : s = 7 / 12 - k := mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination -hk)
    have he : Complex.exp (2 * Real.pi * Complex.I * s) =
        Complex.exp (2 * Real.pi * Complex.I * (7 / 12 : ℝ)) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, by
        rw [hs]
        push_cast
        ring⟩
    exact .inl (by rw [he])
  · have hs : s = k - 7 / 12 := mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hk)
    have he : Complex.exp (2 * Real.pi * Complex.I * s) =
        Complex.exp (2 * Real.pi * Complex.I * (5 / 12 : ℝ)) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨k - 1, by
        rw [hs]
        push_cast
        ring⟩
    exact .inr (by rw [he])

/-! ### The kinked arc -/

/-- The cosine of the angle of the kinked curve at the parameter `1 / 24` is greater than
`1 / 2`. -/
theorem half_lt_cos_near : 1 / 2 < Real.cos (2 * Real.pi * (1 / 24)) := by
  rw [← Real.cos_pi_div_three]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

/-- The kinked curve meets the vertical line through its point of parameter `1 / 24` at the
parameters `1 / 24` and `23 / 24` only. -/
theorem eq_of_re_kinkedCurve_near {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (kinkedCurve.curve s).re = (kinkedCurve.curve (1 / 24)).re) :
    s = 1 / 24 ∨ s = 23 / 24 := by
  rw [re_kinkedCurve, re_kinkedCurve] at h
  have h0 := half_lt_cos_near
  have hc : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * (1 / 24)) := by
    have h1 : (Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * (1 / 24))) *
        (2 * (Real.cos (2 * Real.pi * s) + Real.cos (2 * Real.pi * (1 / 24))) + 1) = 0 := by
      linear_combination h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · linarith [Real.neg_one_le_cos (2 * Real.pi * s)]
  rcases le_total s (1 / 2) with h1 | h1
  · have h2 := Real.injOn_cos ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ hc
    exact .inl (by nlinarith [Real.pi_pos])
  · have hc' : Real.cos (2 * Real.pi * (1 - s)) = Real.cos (2 * Real.pi * (1 / 24)) := by
      rw [show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring,
        Real.cos_two_pi_sub, hc]
    have h2 := Real.injOn_cos ⟨by nlinarith [Real.pi_pos, hs.2], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ hc'
    exact .inr (by nlinarith [Real.pi_pos])

/-- A point of the kinked arc on the chord near the marked point is one of the two ends of this
chord. -/
theorem curve_kinkedArc_eq_of_mem_range_nearArc (c : Fin kinkedArc.nA ⊕ Fin kinkedArc.nL)
    {s : ℝ} (hs : s ∈ dom c) (h : kinkedArc.curve c s ∈ range nearArc.arc) :
    kinkedArc.curve c s = kinkedArc.curve kinkedSeg.comp nearArc.fst ∨
      kinkedArc.curve c s = kinkedArc.curve kinkedSeg.comp nearArc.snd := by
  rcases c with i | j
  · have hs' : s ∈ Icc (0 : ℝ) 1 := hs
    obtain ⟨t, ht⟩ := h
    have hre : (kinkedCurve.curve s).re = (kinkedCurve.curve (1 / 24)).re := by
      rw [← curve_kinkedArc (.inl i) hs', ← ht, re_nearArc]
    rw [curve_kinkedArc (.inl i) hs']
    rcases eq_of_re_kinkedCurve_near hs' hre with h3 | h3
    · exact .inr (by rw [h3]; exact (curve_kinkedArc _ ⟨by norm_num, by norm_num⟩).symm)
    · exact .inl (by rw [h3]; exact (curve_kinkedArc _ ⟨by norm_num, by norm_num⟩).symm)
  · exact j.elim0

/-- The chord near the marked point `2` of the kinked arc, as an arc at the marked point inside
the closed disc of centre `0` and radius `3`, which contains the whole kinked arc and its
crossing: the same chord as `CurveDiagram.nearArc`, in a disc that is not small. -/
noncomputable def wideArc : kinkedSeg.TurnArc kinkedSeg true false :=
  .mk (Metric.closedBall 0 3) (23 / 24) (1 / 24) nearArc.arc
    ⟨crossArc.isClosedDisc, crossArc.mem_nhds, crossArc.inter_marks, nearArc.endpoint_eq,
      nearArc.fst_mem, nearArc.snd_mem,
      image_subset_iff.2 fun s _ ↦ mem_closedBall_zero_iff.2
        ((norm_curve_kinkedArc_le _ s).trans (by norm_num)),
      image_subset_iff.2 fun s _ ↦ mem_closedBall_zero_iff.2
        ((norm_curve_kinkedArc_le _ s).trans (by norm_num)), by
      rintro _ ⟨t, rfl⟩
      have h := nearArc.range_arc ⟨t, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ?_, h.2⟩
      have h1 : ‖nearArc.arc t - 2‖ ≤ 1 := mem_closedBall_iff_norm.1 h.1
      calc ‖nearArc.arc t‖ = ‖(nearArc.arc t - 2) + 2‖ := by rw [sub_add_cancel]
        _ ≤ ‖nearArc.arc t - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 + 2 := by rw [Complex.norm_two]; linarith
        _ = 3 := by norm_num⟩

/-- The disc of `CurveDiagram.wideArc` contains the crossing `-1` of the kinked arc. -/
theorem neg_one_mem_nhd_wideArc : (-1 : ℂ) ∈ wideArc.nhd :=
  mem_closedBall_zero_iff.2 (by rw [norm_neg, norm_one]; norm_num)

/-! ### The kinked arc: a chord inside the small loop -/

/-- The kinked arc and the kinked loop run along the same curve. -/
theorem curve_kinkedArc_eq_curve_kinkedLoop (c : Fin kinkedArc.nA ⊕ Fin kinkedArc.nL)
    (c' : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    kinkedArc.curve c s = kinkedLoop.curve c' s :=
  (curve_kinkedArc c hs).trans (curve_kinkedLoop c' s).symm

/-- The chord inside the small loop of the kinked arc, as an arc at the marked point `2` from
the end of the kinked arc to its start, inside the closed disc of centre `0` and radius `3`: the
path of `CurveDiagram.kinkTurn`, from the parameter `7 / 12` to the parameter `5 / 12`.  The
stretch of the kinked arc that it cuts off passes through the crossing. -/
noncomputable def innerArc : kinkedSeg.TurnArc kinkedSeg true false :=
  .mk (Metric.closedBall 0 3) (7 / 12) (5 / 12)
    (kinkTurn.arc.cast
      (curve_kinkedArc_eq_curve_kinkedLoop _ _ ⟨by norm_num, by norm_num⟩)
      (curve_kinkedArc_eq_curve_kinkedLoop _ _ ⟨by norm_num, by norm_num⟩))
    ⟨crossArc.isClosedDisc, crossArc.mem_nhds, crossArc.inter_marks, crossArc.endpoint_eq, by
      change (7 / 12 : ℝ) ∈ uIcc (0 : ℝ) 1 \ {1}
      rw [uIcc_of_le zero_le_one]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by
      change (5 / 12 : ℝ) ∈ uIcc (0 : ℝ) 1 \ {0}
      rw [uIcc_of_le zero_le_one]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩,
      image_subset_iff.2 fun s _ ↦ mem_closedBall_zero_iff.2
        ((norm_curve_kinkedArc_le _ s).trans (by norm_num)),
      image_subset_iff.2 fun s _ ↦ mem_closedBall_zero_iff.2
        ((norm_curve_kinkedArc_le _ s).trans (by norm_num)), by
      rintro _ ⟨t, rfl⟩
      have h : ‖kinkTurn.arc t + 1‖ ≤ 1 := by
        have h' := mem_closedBall_iff_norm.1 (kinkTurn.range_arc ⟨t, rfl⟩).1
        rwa [sub_neg_eq_add] at h'
      refine ⟨mem_closedBall_zero_iff.2 ?_, fun hP ↦ ?_⟩
      · calc ‖kinkTurn.arc t‖ = ‖(kinkTurn.arc t + 1) - 1‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖kinkTurn.arc t + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by rw [norm_one]; linarith
          _ ≤ 3 := by norm_num
      · have h2 : kinkTurn.arc t = 2 := Finset.mem_singleton.1 hP
        rw [h2, show (2 : ℂ) + 1 = 3 by norm_num, Complex.norm_ofNat] at h
        norm_num at h⟩

/-- The chord inside the small loop leaves the kinked arc at the parameter `7 / 12`. -/
theorem fst_innerArc : innerArc.fst = 7 / 12 :=
  rfl

/-- The chord inside the small loop comes back to the kinked arc at the parameter `5 / 12`. -/
theorem snd_innerArc : innerArc.snd = 5 / 12 :=
  rfl

/-- The chord inside the small loop comes back to the kinked arc before the point where it
leaves it. -/
theorem snd_innerArc_mem : innerArc.snd ∈ uIcc (0 : ℝ) innerArc.fst \ {innerArc.fst} := by
  rw [fst_innerArc, snd_innerArc, uIcc_of_le (by norm_num)]
  exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The corner of the kinked arc rounded along the chord inside the small loop has no double
point: the corner of the kink rounded along `CurveDiagram.kinkTurn`, on the same curve. -/
theorem exists_injective_corner_innerArc :
    ∃ c ∈ uIcc innerArc.snd innerArc.fst \ {innerArc.fst},
      ∃ d ∈ uIcc innerArc.snd innerArc.fst \ {innerArc.snd}, Function.Injective
        ((kinkedArc.strandPath kinkedSeg.comp c innerArc.fst).trans
          (innerArc.arc.trans (kinkedArc.strandPath kinkedSeg.comp innerArc.snd d))) := by
  refine ⟨13 / 24, ?_, 11 / 24, ?_, fun s t h ↦ injective_corner_kinkTurn ?_⟩
  · rw [fst_innerArc, snd_innerArc, uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · rw [fst_innerArc, snd_innerArc, uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · have hJ : ∀ u : unitInterval, (13 / 24 : ℝ) + u * (7 / 12 - 13 / 24) ∈ Icc (0 : ℝ) 1 :=
      fun u ↦ strandParam_mem (convex_Icc _ _) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ u
    have hJ' : ∀ u : unitInterval, (5 / 12 : ℝ) + u * (11 / 24 - 5 / 12) ∈ Icc (0 : ℝ) 1 :=
      fun u ↦ strandParam_mem (convex_Icc _ _) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ u
    have key : ∀ u : unitInterval,
        ((kinkedArc.strandPath kinkedSeg.comp (13 / 24) innerArc.fst).trans
          (innerArc.arc.trans (kinkedArc.strandPath kinkedSeg.comp innerArc.snd (11 / 24)))) u =
        ((kinkedLoop.strandPath kinkSeg.comp (13 / 24) kinkTurn.fst).trans
          (kinkTurn.arc.trans (kinkedLoop.strandPath kinkSeg.comp kinkTurn.snd (11 / 24)))) u := by
      have e1 : ∀ v : unitInterval,
          kinkedArc.strandPath kinkedSeg.comp (13 / 24) innerArc.fst v =
            kinkedLoop.strandPath kinkSeg.comp (13 / 24) kinkTurn.fst v := fun v ↦ by
        change kinkedArc.curve kinkedSeg.comp ((13 / 24 : ℝ) + v * (7 / 12 - 13 / 24)) =
          kinkedLoop.curve kinkSeg.comp ((13 / 24 : ℝ) + v * (7 / 12 - 13 / 24))
        exact curve_kinkedArc_eq_curve_kinkedLoop _ _ (hJ v)
      have e2 : ∀ v : unitInterval,
          kinkedArc.strandPath kinkedSeg.comp innerArc.snd (11 / 24) v =
            kinkedLoop.strandPath kinkSeg.comp kinkTurn.snd (11 / 24) v := fun v ↦ by
        change kinkedArc.curve kinkedSeg.comp ((5 / 12 : ℝ) + v * (11 / 24 - 5 / 12)) =
          kinkedLoop.curve kinkSeg.comp ((5 / 12 : ℝ) + v * (11 / 24 - 5 / 12))
        exact curve_kinkedArc_eq_curve_kinkedLoop _ _ (hJ' v)
      intro u
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with h1
      · exact e1 _
      · rw [Path.trans_apply, Path.trans_apply]
        split_ifs with h2
        · rfl
        · exact e2 _
    rw [← key s, ← key t]
    exact h

/-- A point of the kinked arc on the chord inside the small loop is one of the two ends of this
chord. -/
theorem curve_kinkedArc_eq_of_mem_range_innerArc (c : Fin kinkedArc.nA ⊕ Fin kinkedArc.nL)
    {s : ℝ} (hs : s ∈ dom c) (h : kinkedArc.curve c s ∈ range innerArc.arc) :
    kinkedArc.curve c s = kinkedArc.curve kinkedSeg.comp innerArc.fst ∨
      kinkedArc.curve c s = kinkedArc.curve kinkedSeg.comp innerArc.snd := by
  rcases c with i | j
  · have hs' : s ∈ Icc (0 : ℝ) 1 := hs
    rw [curve_kinkedArc_eq_curve_kinkedLoop (.inl i) kinkSeg.comp hs',
      curve_kinkedArc_eq_curve_kinkedLoop kinkedSeg.comp kinkSeg.comp
        (⟨by norm_num [fst_innerArc], by norm_num [fst_innerArc]⟩ : innerArc.fst ∈ Icc (0 : ℝ) 1),
      curve_kinkedArc_eq_curve_kinkedLoop kinkedSeg.comp kinkSeg.comp
        (⟨by norm_num [snd_innerArc], by norm_num [snd_innerArc]⟩ : innerArc.snd ∈ Icc (0 : ℝ) 1)]
    rw [curve_kinkedArc_eq_curve_kinkedLoop (.inl i) kinkSeg.comp hs'] at h
    exact curve_kinkedLoop_eq_of_mem_range_kinkTurn kinkSeg.comp h
  · exact j.elim0

/-- The loop of the kinked arc along the chord inside the small loop misses the crossing `-1`:
it runs along the far side of the small loop and back along the chord. -/
theorem neg_one_notMem_range_innerArc :
    (-1 : ℂ) ∉ range ((kinkedArc.strandPath kinkedSeg.comp innerArc.snd innerArc.fst).trans
      innerArc.arc) := by
  rw [Path.trans_range]
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · have hJ : (5 / 12 : ℝ) + t * (7 / 12 - 5 / 12) ∈ Icc (5 / 12 : ℝ) (7 / 12) :=
      strandParam_mem (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ t
    have h1 : kinkedCurve.curve ((5 / 12 : ℝ) + t * (7 / 12 - 5 / 12)) = -1 := by
      rw [← curve_kinkedArc kinkedSeg.comp ⟨by linarith [hJ.1], by linarith [hJ.2]⟩]
      exact ht
    rcases (kinkedCurve_curve_eq_neg_one_iff ⟨by linarith [hJ.1], by linarith [hJ.2]⟩).1 h1
      with h2 | h2
    · linarith [hJ.1]
    · linarith [hJ.2]
  · have h1 : (kinkTurn.arc t).re = -1 := by
      have h2 := congrArg Complex.re ht
      rwa [Complex.neg_re, Complex.one_re] at h2
    rw [re_kinkTurn, re_curve_kinkedLoop] at h1
    have h3 := cos_lt_of_mem_kink (s := 7 / 12) ⟨by norm_num, by norm_num⟩
    nlinarith

/-! ### The lens -/

/-- The chord of a corner of the lens lies on a vertical line. -/
theorem re_lensArc (i : Fin 2) (t : unitInterval) :
    ((lensArc i).arc t).re = 6 * lensTime i - 3 := by
  have h : ∀ j : Fin 2, (lensArcs.curve (.inl j) (lensTime i)).re = 6 * lensTime i - 3 :=
    fun j ↦ re_curve_lensArcs j (by fin_cases i <;> constructor <;> norm_num [lensTime])
  have hi : ∃ j : Fin 2, (lensSeg i).comp = .inl j := by fin_cases i <;> exact ⟨_, rfl⟩
  have hi' : ∃ j : Fin 2, (lensSeg (finRotate 2 i)).comp = .inl j := by
    fin_cases i <;> exact ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := hi
  obtain ⟨j', hj'⟩ := hi'
  change (linePath (lensArcs.curve (lensSeg i).comp (lensTime i))
    (lensArcs.curve (lensSeg (finRotate 2 i)).comp (lensTime i)) t).re = _
  rw [re_linePath, hj, hj', h j, h j', sub_self, mul_zero, add_zero]

/-- A point of an arc of the lens on the chord of a corner is one of the two ends of this
chord: the arcs of the lens meet the vertical line of the chord once each. -/
theorem curve_lensArcs_eq_of_mem_range_lensArc (i : Fin 2)
    (c : Fin lensArcs.nA ⊕ Fin lensArcs.nL) {s : ℝ} (hs : s ∈ dom c)
    (h : lensArcs.curve c s ∈ range (lensArc i).arc) :
    lensArcs.curve c s = lensArcs.curve (lensSeg i).comp (lensArc i).fst ∨
      lensArcs.curve c s = lensArcs.curve (lensSeg (finRotate 2 i)).comp (lensArc i).snd := by
  rcases c with j | j
  · have hs' : s ∈ Icc (0 : ℝ) 1 := hs
    obtain ⟨t, ht⟩ := h
    have hre : 6 * s - 3 = 6 * lensTime i - 3 := by
      rw [← re_curve_lensArcs j hs', ← ht, re_lensArc]
    have e : s = lensTime i := by linarith
    have key : ∀ j' : Fin 2,
        lensArcs.curve (.inl j') (lensTime i) = lensArcs.curve (lensSeg i).comp (lensArc i).fst ∨
          lensArcs.curve (.inl j') (lensTime i) =
            lensArcs.curve (lensSeg (finRotate 2 i)).comp (lensArc i).snd := by
      intro j'
      fin_cases i <;> fin_cases j'
      · exact .inl rfl
      · exact .inr rfl
      · exact .inr rfl
      · exact .inl rfl
    rw [e]
    exact key j
  · exact j.elim0

/-- A point of an arc of the punctured lens on the chord of a corner is one of the two ends of
this chord, as on the lens. -/
theorem curve_puncturedLens_eq_of_mem_range_puncturedArc (i : Fin 2)
    (c : Fin puncturedLens.nA ⊕ Fin puncturedLens.nL) {s : ℝ} (hs : s ∈ dom c)
    (h : puncturedLens.curve c s ∈ range (puncturedArc i).arc) :
    puncturedLens.curve c s =
        puncturedLens.curve (puncturedSeg i).comp (puncturedArc i).fst ∨
      puncturedLens.curve c s =
        puncturedLens.curve (puncturedSeg (finRotate 2 i)).comp (puncturedArc i).snd := by
  rcases c with j | j
  · have key : ∀ j' : Fin 2, puncturedLens.curve (.inl j') s ∈ range (puncturedArc i).arc →
        (puncturedLens.curve (.inl j') s =
            puncturedLens.curve (puncturedSeg i).comp (puncturedArc i).fst ∨
          puncturedLens.curve (.inl j') s =
            puncturedLens.curve (puncturedSeg (finRotate 2 i)).comp (puncturedArc i).snd) := by
      intro j' h'
      fin_cases i <;> fin_cases j'
      · exact curve_lensArcs_eq_of_mem_range_lensArc 0 (.inl (0 : Fin 2)) hs h'
      · exact curve_lensArcs_eq_of_mem_range_lensArc 0 (.inl (1 : Fin 2)) hs h'
      · exact curve_lensArcs_eq_of_mem_range_lensArc 1 (.inl (0 : Fin 2)) hs h'
      · exact curve_lensArcs_eq_of_mem_range_lensArc 1 (.inl (1 : Fin 2)) hs h'
    exact key j h
  · exact j.elim0

end CurveDiagram
