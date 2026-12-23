/-
The planar maps which fill a fold.
-/
import Canon.Lemmas.BordismPresentation.Model.FoldExists.FillSpec

/-!
# Fillings of a fold exist

The rays from the middle `(1, 1/2)` of the upper edge of the square meet each U-turn of radius
less than `1/4` once, and the three other edges once.  In the resulting coordinates, the position
of a ray on the three edges and the fraction along it, the part inside a U-turn is the cone over
it, and the part outside is filled by moving linearly from the edges to the U-turn.

## Main results

* `BordismPresentation.Fold.exists_isMidFill`: a filling inside the U-turn of radius `1/8`.
* `BordismPresentation.Fold.exists_isEdgeFill`: a filling outside the U-turn of radius `3/16`.
-/

open Set Function

noncomputable section

namespace BordismPresentation.Fold

/-- The three edges of the square away from the upper one, run through as `[0, 1]`. -/
private def outerEdge (σ : ℝ) : ℝ × ℝ :=
  (max 0 (max (1 - 4 * σ) (4 * σ - 3)), max 0 (min 1 (2 * σ - 1 / 2)))

/-- The point at the fraction `m` of the ray through `outerEdge σ`. -/
private def rayPoint (σ m : ℝ) : ℝ × ℝ :=
  (1 - m * (1 - (outerEdge σ).1), 1 / 2 + m * ((outerEdge σ).2 - 1 / 2))

/-- The fraction of a point along its ray. -/
private def rayFraction (z : ℝ × ℝ) : ℝ := max (1 - z.1) (2 * |z.2 - 1 / 2|)

/-- The position of the ray of a point on the three edges. -/
private def rayAngle (z : ℝ × ℝ) : ℝ :=
  1 / 2 + (z.2 - 1 / 2) * (2 * rayFraction z - (1 - z.1)) / (2 * rayFraction z ^ 2)

private theorem continuous_rayPoint : Continuous fun p : ℝ × ℝ => rayPoint p.1 p.2 := by
  unfold rayPoint outerEdge
  fun_prop

private theorem continuous_rayFraction : Continuous rayFraction := by
  unfold rayFraction
  fun_prop

private theorem continuousOn_rayAngle : ContinuousOn rayAngle {z | rayFraction z ≠ 0} := by
  refine continuousOn_const.add ((Continuous.continuousOn ?_).div (Continuous.continuousOn ?_)
    fun z hz => mul_ne_zero two_ne_zero (pow_ne_zero 2 hz))
  · exact (continuous_snd.sub continuous_const).mul
      ((continuous_const.mul continuous_rayFraction).sub (continuous_const.sub continuous_fst))
  · exact continuous_const.mul (continuous_rayFraction.pow 2)

private theorem outerEdge_cases {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (σ ≤ 1 / 4 ∧ outerEdge σ = (1 - 4 * σ, 0)) ∨
      ((1 / 4 ≤ σ ∧ σ ≤ 3 / 4) ∧ outerEdge σ = (0, 2 * σ - 1 / 2)) ∨
        (3 / 4 ≤ σ ∧ outerEdge σ = (4 * σ - 3, 1)) := by
  obtain ⟨h0, h1⟩ := hσ
  unfold outerEdge
  rcases le_total σ (1 / 4) with h | h
  · exact .inl ⟨h, Prod.ext (by grind) (by grind)⟩
  rcases le_total σ (3 / 4) with h' | h'
  · exact .inr (.inl ⟨⟨h, h'⟩, Prod.ext (by grind) (by grind)⟩)
  · exact .inr (.inr ⟨h', Prod.ext (by grind) (by grind)⟩)

private theorem rayFraction_outerEdge {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    rayFraction (outerEdge σ) = 1 := by
  obtain ⟨h0, h1⟩ := hσ
  rcases outerEdge_cases ⟨h0, h1⟩ with ⟨h, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨h, e⟩ <;>
    rw [rayFraction, e] <;> grind [abs_le]

private theorem rayFraction_rayPoint {σ m : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hm : 0 ≤ m) :
    rayFraction (rayPoint σ m) = m := by
  conv_rhs => rw [← mul_one m, ← rayFraction_outerEdge hσ, rayFraction, mul_max_of_nonneg _ _ hm]
  rw [rayFraction, rayPoint, show (1 : ℝ) / 2 + m * ((outerEdge σ).2 - 1 / 2) - 1 / 2 =
    m * ((outerEdge σ).2 - 1 / 2) by ring, abs_mul, abs_of_nonneg hm]
  ring_nf

private theorem rayAngle_rayPoint {σ m : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hm : 0 < m) :
    rayAngle (rayPoint σ m) = σ := by
  rw [rayAngle, rayFraction_rayPoint hσ hm.le, rayPoint]
  rcases outerEdge_cases hσ with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
    · rw [e]
      field_simp
      ring

private theorem rayPoint_mem {σ m : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1) :
    rayPoint σ m ∈ unitSquare := by
  obtain ⟨h0, h1⟩ := hσ
  obtain ⟨hm0, hm1⟩ := hm
  rcases outerEdge_cases ⟨h0, h1⟩ with ⟨h, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨h, e⟩ <;>
    rw [rayPoint, e] <;>
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

private theorem outerEdge_eq {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : -(1 / 2) ≤ b)
    (hb1 : b ≤ 1 / 2) (h : a = 1 ∨ b = 1 / 2 ∨ b = -(1 / 2)) :
    outerEdge (1 / 2 + b * (2 - a) / 2) = (1 - a, 1 / 2 + b) ∧
      1 / 2 + b * (2 - a) / 2 ∈ Icc (0 : ℝ) 1 := by
  unfold outerEdge
  rcases h with rfl | rfl | rfl <;>
    exact ⟨Prod.ext (by grind) (by grind), by constructor <;> linarith⟩

/-- Every point but the middle of the upper edge is on one of the rays. -/
private theorem rayPoint_rayAngle {z : ℝ × ℝ} (hz : z ∈ unitSquare) (hz0 : z ≠ (1, 1 / 2)) :
    rayPoint (rayAngle z) (rayFraction z) = z ∧ rayAngle z ∈ Icc (0 : ℝ) 1 ∧
      rayFraction z ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨v, w⟩ := z
  obtain ⟨⟨hv0, hv1⟩, hw0, hw1⟩ := hz
  set g := rayFraction (v, w) with hg
  have hga : 1 - v ≤ g := le_max_left _ _
  have hgb : 2 * |w - 1 / 2| ≤ g := le_max_right _ _
  obtain ⟨hb1, hb2⟩ := abs_le.1 (show |w - 1 / 2| ≤ g / 2 by linarith)
  have hg1 : g ≤ 1 := max_le (by linarith) (by
    have : |w - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith)
  have hg0 : 0 < g := by
    by_contra! h
    refine hz0 (Prod.ext ?_ ?_) <;> show (_ : ℝ) = _ <;> linarith
  set σ := rayAngle (v, w) with hσdef
  have key : ∀ a b : ℝ, 1 - v = a * g → w - 1 / 2 = b * g → σ = 1 / 2 + b * (2 - a) / 2 := by
    intro a b ha hb
    rw [hσdef, rayAngle, ← hg]
    simp only [ha, hb]
    field_simp
  have fin : ∀ a b : ℝ, 1 - v = a * g → w - 1 / 2 = b * g →
      (outerEdge σ = (1 - a, 1 / 2 + b) ∧ σ ∈ Icc (0 : ℝ) 1) →
      rayPoint σ g = (v, w) ∧ σ ∈ Icc (0 : ℝ) 1 ∧ g ∈ Ioc (0 : ℝ) 1 := by
    rintro a b ha hb ⟨he, hσ⟩
    refine ⟨?_, hσ, hg0, hg1⟩
    rw [rayPoint, he]
    exact Prod.ext (show 1 - g * (1 - (1 - a)) = v by linarith)
      (show 1 / 2 + g * (1 / 2 + b - 1 / 2) = w by linarith)
  have ha : 1 - v = (1 - v) / g * g := (div_mul_cancel₀ _ hg0.ne').symm
  have hb : w - 1 / 2 = (w - 1 / 2) / g * g := (div_mul_cancel₀ _ hg0.ne').symm
  set a := (1 - v) / g with hadef
  set b := (w - 1 / 2) / g with hbdef
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hg0.le
  have ha1 : a ≤ 1 := (div_le_one hg0).2 hga
  have hb0 : -(1 / 2) ≤ b := by rw [hbdef, le_div_iff₀ hg0]; linarith
  have hb3 : b ≤ 1 / 2 := by rw [hbdef, div_le_iff₀ hg0]; linarith
  refine fin a b ha hb ?_
  rw [key a b ha hb]
  have hcase : a = 1 ∨ b = 1 / 2 ∨ b = -(1 / 2) := by
    rcases max_choice (1 - v) (2 * |w - 1 / 2|) with h | h
    · refine .inl ?_
      rw [hadef, show 1 - v = g from h.symm, div_self hg0.ne']
    · have h' : g = 2 * |w - 1 / 2| := h
      rcases abs_cases (w - 1 / 2) with ⟨h2, -⟩ | ⟨h2, -⟩
      · refine .inr (.inl ?_)
        rw [hbdef, div_eq_iff hg0.ne']
        linarith
      · refine .inr (.inr ?_)
        rw [hbdef, div_eq_iff hg0.ne']
        linarith
  exact outerEdge_eq ha0 ha1 hb0 hb3 hcase

/-- The radius does not decrease along a ray, and grows where it is positive. -/
private theorem bendRadius_rayPoint_mono {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {m m' : ℝ} (hm : 0 ≤ m)
    (hmm : m ≤ m') : bendRadius (rayPoint σ m) ≤ bendRadius (rayPoint σ m') ∧
      (bendRadius (rayPoint σ m) = bendRadius (rayPoint σ m') →
        0 < bendRadius (rayPoint σ m') → m = m') := by
  have hab : 0 ≤ 1 - (outerEdge σ).1 ∧
      ((outerEdge σ).2 - 1 / 2 = 0 → 0 < 1 - (outerEdge σ).1) := by
    obtain ⟨h0, h1⟩ := hσ
    rcases outerEdge_cases ⟨h0, h1⟩ with ⟨h, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨h, e⟩ <;>
      rw [e] <;> exact ⟨by linarith, fun _ => by grind⟩
  set a := 1 - (outerEdge σ).1
  set b := (outerEdge σ).2 - 1 / 2
  have hx : ∀ t, bendRadius (rayPoint σ t) ^ 2 = (t * b) ^ 2 + bendWidth (1 - t * a) := fun t => by
    rw [bendRadius_sq]
    simp [rayPoint, a, b]
  have h1 : (m * b) ^ 2 ≤ (m' * b) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hmm 2) (sq_nonneg b)
  have h2 : bendWidth (1 - m * a) ≤ bendWidth (1 - m' * a) :=
    antitone_bendWidth (by nlinarith [hab.1])
  refine ⟨(pow_le_pow_iff_left₀ (bendRadius_nonneg _) (bendRadius_nonneg _) two_ne_zero).1
    (by rw [hx, hx]; exact add_le_add h1 h2), fun he hpos => hmm.antisymm ?_⟩
  by_contra! hlt
  have hsum := hx m'
  rw [← he, hx] at hsum
  have e1 : (m * b) ^ 2 = (m' * b) ^ 2 := by linarith
  have e2 : bendWidth (1 - m * a) = bendWidth (1 - m' * a) := by linarith
  have hb0 : b = 0 := by
    by_contra hb
    rw [mul_pow, mul_pow] at e1
    have := mul_right_cancel₀ (pow_ne_zero 2 hb) e1
    nlinarith
  have ha := hab.2 hb0
  rcases le_or_gt (7 / 8) (1 - m' * a) with h7 | h7
  · have h0 := hx m'
    rw [hb0, bendWidth_eq_zero h7] at h0
    nlinarith
  · exact (bendWidth_strictAnti (show 1 - m' * a < 1 - m * a by nlinarith) h7).ne e2

/-- The U-turn of radius `r` in the square. -/
private def turn (r : ℝ) : Set (ℝ × ℝ) := {z ∈ unitSquare | bendRadius z = r}

private theorem ne_middle_of_mem_turn {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ} (hz : z ∈ turn r) :
    z ≠ (1, 1 / 2) := by
  rintro rfl
  have := hz.2
  rw [bendRadius_of_le (by norm_num)] at this
  norm_num at this
  linarith

/-- Every ray meets a U-turn of radius less than `1/4`. -/
private theorem exists_rayPoint_mem_turn {r σ : ℝ} (hr : 0 < r) (hr' : r < 1 / 4)
    (hσ : σ ∈ Icc (0 : ℝ) 1) : ∃ m ∈ Ioo (0 : ℝ) 1, rayPoint σ m ∈ turn r := by
  have h0 : bendRadius (rayPoint σ 0) = 0 := by
    rw [bendRadius_of_le (by simp [rayPoint]; norm_num)]
    simp [rayPoint]
  have h1 : 1 / 4 ≤ bendRadius (rayPoint σ 1) := by
    by_contra! h
    have h5 := five_eighths_lt_of_bendRadius_lt h
    have h6 := quarter_lt_of_bendRadius_lt h
    obtain ⟨hσ0, hσ1⟩ := hσ
    rcases outerEdge_cases ⟨hσ0, hσ1⟩ with ⟨hs, e⟩ | ⟨hs, e⟩ | ⟨hs, e⟩ <;>
      simp only [rayPoint, e] at h5 h6 <;> linarith [h6.1, h6.2]
  have hc : Continuous fun m => bendRadius (rayPoint σ m) :=
    continuous_bendRadius.comp (continuous_rayPoint.comp (continuous_const.prodMk continuous_id))
  obtain ⟨m, hm, hmr⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show r ∈ Icc (bendRadius (rayPoint σ 0)) (bendRadius (rayPoint σ 1)) from
      ⟨by linarith, by linarith⟩)
  refine ⟨m, ⟨hm.1.lt_of_ne ?_, hm.2.lt_of_ne ?_⟩, rayPoint_mem hσ hm, hmr⟩
  · rintro rfl
    simp only [h0] at hmr
    linarith
  · rintro rfl
    linarith

/-- A U-turn run through from height `1` to height `0`, and the fraction along each ray at which
it is met. -/
private theorem exists_turn_param {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) :
    ∃ (c : ℝ → ℝ × ℝ) (ρ : ℝ → ℝ), Continuous c ∧ Continuous ρ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, c s ∈ turn r ∧ bendHeight (c s) = 1 - s) ∧
      c 0 = (1, 1 / 2 - r) ∧ c 1 = (1, 1 / 2 + r) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, ρ σ ∈ Ioo (0 : ℝ) 1 ∧ rayPoint σ (ρ σ) ∈ turn r := by
  have hK : IsCompact (turn r) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq continuous_bendRadius continuous_const)
  have : CompactSpace (turn r) := isCompact_iff_compactSpace.1 hK
  have hpos : ∀ z : turn r, 0 < bendRadius z ∧ bendRadius z < 1 / 4 := fun z => by
    rw [z.2.2]
    exact ⟨hr, hr'⟩
  -- the height
  let h : turn r → Icc (0 : ℝ) 1 := fun z => ⟨bendHeight z, bendHeight_mem z.2.1.1.1 z.2.1.1.2⟩
  have hhc : Continuous h := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun z => ?_) _
    exact ((continuous_fst.continuousAt.comp (contDiffAt_bendMap (hpos z).1).continuousAt).comp
      continuous_subtype_val.continuousAt :)
  have hhb : Bijective h := by
    refine ⟨fun z z' e => Subtype.ext (bendMap_injective (hpos z).1 (hpos z).2 ?_), fun t => ?_⟩
    · exact Prod.ext (congrArg Subtype.val e)
        (show 1 / 2 - _ = 1 / 2 - _ by rw [z.2.2, z'.2.2])
    · obtain ⟨z, hz, hzr, hzh⟩ := exists_bendMap_eq t.2 hr hr'
      have hw := quarter_lt_of_bendRadius_lt (z := z) (by linarith)
      exact ⟨⟨z, ⟨hz, by linarith [hw.1], by linarith [hw.2]⟩, hzr⟩, Subtype.ext hzh⟩
  let H := hhc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hhb)
  have hH : ∀ z, H z = h z := fun _ => rfl
  -- the rays
  let A : turn r → Icc (0 : ℝ) 1 := fun z =>
    ⟨rayAngle z, (rayPoint_rayAngle z.2.1 (ne_middle_of_mem_turn hr z.2)).2.1⟩
  have hAc : Continuous A := (continuousOn_rayAngle.comp_continuous continuous_subtype_val
    fun z => (rayPoint_rayAngle z.2.1 (ne_middle_of_mem_turn hr z.2)).2.2.1.ne').subtype_mk _
  have hAb : Bijective A := by
    refine ⟨fun z z' e => ?_, fun σ => ?_⟩
    · have hz := rayPoint_rayAngle z.2.1 (ne_middle_of_mem_turn hr z.2)
      have hz' := rayPoint_rayAngle z'.2.1 (ne_middle_of_mem_turn hr z'.2)
      have ea : rayAngle (z : ℝ × ℝ) = rayAngle (z' : ℝ × ℝ) := congrArg Subtype.val e
      rw [← ea] at hz'
      refine Subtype.ext (hz.1.symm.trans (Eq.trans ?_ hz'.1))
      rcases le_total (rayFraction (z : ℝ × ℝ)) (rayFraction (z' : ℝ × ℝ)) with hle | hle
      · rw [(bendRadius_rayPoint_mono hz.2.1 hz.2.2.1.le hle).2
          (by rw [hz.1, hz'.1, z.2.2, z'.2.2]) (by rw [hz'.1]; exact (hpos z').1)]
      · rw [(bendRadius_rayPoint_mono hz.2.1 hz'.2.2.1.le hle).2
          (by rw [hz.1, hz'.1, z.2.2, z'.2.2]) (by rw [hz.1]; exact (hpos z).1)]
    · obtain ⟨m, hm, hmem⟩ := exists_rayPoint_mem_turn hr hr' σ.2
      exact ⟨⟨_, hmem⟩, Subtype.ext (rayAngle_rayPoint σ.2 hm.1)⟩
  let A' := hAc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective A hAb)
  refine ⟨fun s => H.symm (projIcc 0 1 zero_le_one (1 - s)),
    fun σ => rayFraction (A'.symm (projIcc 0 1 zero_le_one σ) : ℝ × ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp (H.symm.continuous.comp
      (continuous_projIcc.comp (continuous_const.sub continuous_id)))
  · exact continuous_rayFraction.comp (continuous_subtype_val.comp
      (A'.symm.continuous.comp continuous_projIcc))
  · intro s hs
    have e : projIcc (0 : ℝ) 1 zero_le_one (1 - s) =
        ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩ := projIcc_of_mem _ _
    refine ⟨(H.symm _).2, ?_⟩
    show ((h (H.symm _) : Icc (0 : ℝ) 1) : ℝ) = _
    rw [← hH, H.apply_symm_apply, e]
  · have hm : ((1 : ℝ), 1 / 2 - r) ∈ turn r :=
      ⟨⟨⟨zero_le_one, le_rfl⟩, by linarith, by linarith⟩, by
      rw [bendRadius_of_le (by norm_num), abs_of_nonpos (by simp; linarith)]
      simp⟩
    show (H.symm (projIcc 0 1 zero_le_one (1 - 0)) : ℝ × ℝ) = _
    rw [show projIcc (0 : ℝ) 1 zero_le_one (1 - 0) = H ⟨_, hm⟩ from Subtype.ext (by
      rw [hH, sub_zero, projIcc_right]
      exact (bendHeight_of_le_of_lt (z := (1, 1 / 2 - r)) (by norm_num) (by simp [hr])).symm),
      H.symm_apply_apply]
  · have hm : ((1 : ℝ), 1 / 2 + r) ∈ turn r :=
      ⟨⟨⟨zero_le_one, le_rfl⟩, by linarith, by linarith⟩, by
      rw [bendRadius_of_le (by norm_num), abs_of_nonneg (by simp; linarith)]
      simp⟩
    show (H.symm (projIcc 0 1 zero_le_one (1 - 1)) : ℝ × ℝ) = _
    rw [show projIcc (0 : ℝ) 1 zero_le_one (1 - 1) = H ⟨_, hm⟩ from Subtype.ext (by
      rw [hH, sub_self, projIcc_left]
      show (0 : ℝ) = _
      rw [show (h ⟨_, hm⟩ : ℝ) = bendHeight (1, 1 / 2 + r) from rfl,
        bendHeight_of_le_of_gt (z := (1, 1 / 2 + r)) (by norm_num) (by simp [hr])]
      ring), H.symm_apply_apply]
  · intro σ hσ
    set z : turn r := A'.symm (projIcc 0 1 zero_le_one σ) with hzdef
    have hz := rayPoint_rayAngle z.2.1 (ne_middle_of_mem_turn hr z.2)
    have ha : rayAngle (z : ℝ × ℝ) = σ := by
      have : A z = projIcc 0 1 zero_le_one σ := A'.apply_symm_apply _
      rw [projIcc_of_mem _ hσ] at this
      exact congrArg Subtype.val this
    show rayFraction (z : ℝ × ℝ) ∈ _ ∧ rayPoint σ (rayFraction (z : ℝ × ℝ)) ∈ _
    rw [← ha, hz.1]
    refine ⟨⟨hz.2.2.1, hz.2.2.2.lt_of_ne fun e1 => ?_⟩, z.2⟩
    obtain ⟨m, hm, hmem⟩ := exists_rayPoint_mem_turn hr hr' hσ
    have e : A ⟨_, hmem⟩ = A z := Subtype.ext ((rayAngle_rayPoint hσ hm.1).trans ha.symm)
    have := congrArg (fun p : turn r => rayFraction (p : ℝ × ℝ)) (hAb.1 e)
    rw [rayFraction_rayPoint hσ hm.1.le] at this
    linarith [hm.2]

/-- The fraction along a ray compared with the U-turn tells the radius. -/
private theorem bendRadius_rayPoint_le_iff {σ r ρ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hr : 0 < r)
    (hρ : 0 ≤ ρ) (hρr : bendRadius (rayPoint σ ρ) = r) {m : ℝ} (hm : 0 ≤ m) :
    (bendRadius (rayPoint σ m) ≤ r ↔ m ≤ ρ) ∧ (r ≤ bendRadius (rayPoint σ m) ↔ ρ ≤ m) := by
  rcases lt_trichotomy m ρ with h | rfl | h
  · obtain ⟨h1, h2⟩ := bendRadius_rayPoint_mono hσ hm h.le
    have hlt : bendRadius (rayPoint σ m) < r :=
      hρr ▸ h1.lt_of_ne fun e => h.ne (h2 e (hρr ▸ hr))
    exact ⟨iff_of_true hlt.le h.le, iff_of_false hlt.not_ge h.not_ge⟩
  · exact ⟨iff_of_true hρr.le le_rfl, iff_of_true hρr.ge le_rfl⟩
  · obtain ⟨h1, h2⟩ := bendRadius_rayPoint_mono hσ hρ h.le
    have hlt : r < bendRadius (rayPoint σ m) :=
      hρr ▸ h1.lt_of_ne fun e => h.ne (h2 e (by rw [← e, hρr]; exact hr))
    exact ⟨iff_of_false hlt.not_ge h.not_ge, iff_of_true hlt.le h.le⟩

/-- The data of a U-turn in the coordinates of the rays. -/
private theorem exists_turn_data {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) :
    ∃ β ρ : ℝ → ℝ, ContinuousOn β (Icc 0 1) ∧ Continuous ρ ∧ StrictMonoOn β (Icc 0 1) ∧
      β 0 = 0 ∧ β 1 = 1 ∧ ρ 0 = 2 * r ∧ ρ 1 = 2 * r ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, ρ σ ∈ Ioo (0 : ℝ) 1 ∧ bendRadius (rayPoint σ (ρ σ)) = r) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ Icc (0 : ℝ) 1 ∧
        bendHeight (rayPoint (β s) (ρ (β s))) = 1 - s := by
  obtain ⟨c, ρ, hc, hρc, hcm, hc0, hc1, hρ⟩ := exists_turn_param hr hr'
  have hray : ∀ s ∈ Icc (0 : ℝ) 1, rayPoint (rayAngle (c s)) (rayFraction (c s)) = c s ∧
      rayAngle (c s) ∈ Icc (0 : ℝ) 1 ∧ rayFraction (c s) ∈ Ioc (0 : ℝ) 1 := fun s hs =>
    rayPoint_rayAngle (hcm s hs).1.1 (ne_middle_of_mem_turn hr (hcm s hs).1)
  have hfrac : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ m, 0 ≤ m → bendRadius (rayPoint σ m) = r → m = ρ σ := by
    intro σ hσ m hm hmr
    have h := bendRadius_rayPoint_le_iff hσ hr (hρ σ hσ).1.1.le (hρ σ hσ).2.2 hm
    exact le_antisymm (h.1.1 hmr.le) (h.2.1 hmr.ge)
  have hcρ : ∀ s ∈ Icc (0 : ℝ) 1, rayPoint (rayAngle (c s)) (ρ (rayAngle (c s))) = c s := by
    intro s hs
    have hr0 : bendRadius (rayPoint (rayAngle (c s)) (rayFraction (c s))) = r := by
      rw [(hray s hs).1]
      exact (hcm s hs).1.2
    rw [← hfrac _ (hray s hs).2.1 _ (hray s hs).2.2.1.le hr0]
    exact (hray s hs).1
  have hb0 : rayAngle (c 0) = 0 := by
    rw [hc0, show ((1 : ℝ), 1 / 2 - r) = rayPoint 0 (2 * r) by
      norm_num [rayPoint, outerEdge]; ring, rayAngle_rayPoint (left_mem_Icc.2 zero_le_one)
        (by linarith)]
  have hb1 : rayAngle (c 1) = 1 := by
    rw [hc1, show ((1 : ℝ), 1 / 2 + r) = rayPoint 1 (2 * r) by
      norm_num [rayPoint, outerEdge]; ring, rayAngle_rayPoint (right_mem_Icc.2 zero_le_one)
        (by linarith)]
  have hbc : ContinuousOn (fun s => rayAngle (c s)) (Icc 0 1) :=
    continuousOn_rayAngle.comp hc.continuousOn fun s hs => (hray s hs).2.2.1.ne'
  refine ⟨fun s => rayAngle (c s), ρ, hbc, hρc, ?_, hb0, hb1, ?_, ?_,
    fun σ hσ => ⟨(hρ σ hσ).1, (hρ σ hσ).2.2⟩, fun s hs => ⟨(hray s hs).2.1, ?_⟩⟩
  · refine hbc.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hb0, hb1]; exact zero_le_one) ?_
    intro s hs s' hs' e
    have e' : c s = c s' := by
      have h2 := hcρ s' hs'
      rw [← show rayAngle (c s) = rayAngle (c s') from e, hcρ s hs] at h2
      exact h2
    have := congrArg bendHeight e'
    rw [(hcm s hs).2, (hcm s' hs').2] at this
    linarith
  · refine (hfrac 0 (left_mem_Icc.2 zero_le_one) _ (by linarith) ?_).symm
    rw [bendRadius_of_le (by simp [rayPoint, outerEdge]; norm_num),
      show (rayPoint 0 (2 * r)).2 - 1 / 2 = -r by simp [rayPoint, outerEdge]; ring, abs_neg,
      abs_of_pos hr]
  · refine (hfrac 1 (right_mem_Icc.2 zero_le_one) _ (by linarith) ?_).symm
    rw [bendRadius_of_le (by norm_num [rayPoint, outerEdge]),
      show (rayPoint 1 (2 * r)).2 - 1 / 2 = r by norm_num [rayPoint, outerEdge]; ring,
      abs_of_pos hr]
  · rw [hcρ s hs, (hcm s hs).2]

/-- A filling inside the U-turn of radius `1/8` exists: the cone over it. -/
theorem exists_isMidFill : ∃ g, IsMidFill g := by
  obtain ⟨β, ρ, hβc, hρc, hβm, hβ0, hβ1, hρ0, hρ1, hρ, hβ⟩ :=
    exists_turn_data (r := 1 / 8) (by norm_num) (by norm_num)
  have hsurj : SurjOn β (Icc 0 1) (Icc 0 1) := by
    intro σ hσ
    have := intermediate_value_Icc zero_le_one hβc
    rw [hβ0, hβ1] at this
    exact this hσ
  refine ⟨fun p => rayPoint (β p.1) (p.2 * ρ (β p.1)), ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · have h1 : ContinuousOn (fun p : ℝ × ℝ => β p.1) unitSquare :=
      hβc.comp continuousOn_fst fun p hp => hp.1
    exact continuous_rayPoint.comp_continuousOn
      (h1.prodMk (continuousOn_snd.mul (hρc.comp_continuousOn h1)))
  · rintro p ⟨hp, hp0⟩
    obtain ⟨hσ, -⟩ := hβ _ hp.1
    obtain ⟨⟨hρ1, hρ2⟩, hρr⟩ := hρ _ hσ
    have hm0 : 0 < p.2 * ρ (β p.1) := mul_pos hp0 hρ1
    have hm1 : p.2 * ρ (β p.1) ≤ ρ (β p.1) := mul_le_of_le_one_left hρ1.le hp.2.2
    refine ⟨⟨rayPoint_mem hσ ⟨hm0.le, by linarith⟩,
      (bendRadius_rayPoint_le_iff hσ (by norm_num) hρ1.le hρr hm0.le).1.2 hm1⟩, fun h => ?_⟩
    have := rayFraction_rayPoint hσ hm0.le
    rw [show rayPoint (β p.1) (p.2 * ρ (β p.1)) = ((1 : ℝ), (1 : ℝ) / 2) from h] at this
    simp only [rayFraction, sub_self, abs_zero, mul_zero, max_self] at this
    linarith
  · rintro p ⟨hp, hp0⟩ q ⟨hq, hq0⟩ e
    obtain ⟨hσ, -⟩ := hβ _ hp.1
    obtain ⟨hσ', -⟩ := hβ _ hq.1
    have hm := mul_pos hp0 (hρ _ hσ).1.1
    have hm' := mul_pos hq0 (hρ _ hσ').1.1
    have e1 : β p.1 = β q.1 := by
      have := congrArg rayAngle e
      rwa [rayAngle_rayPoint hσ hm, rayAngle_rayPoint hσ' hm'] at this
    have e2 := congrArg rayFraction e
    rw [rayFraction_rayPoint hσ hm.le, rayFraction_rayPoint hσ' hm'.le, e1] at e2
    exact Prod.ext (hβm.injOn hp.1 hq.1 e1) (mul_right_cancel₀ (hρ _ hσ').1.1.ne' e2)
  · rintro z ⟨⟨hz, hzr⟩, hz0⟩
    obtain ⟨he, hσ, hm0, hm1⟩ := rayPoint_rayAngle hz hz0
    obtain ⟨⟨hρ1, hρ2⟩, hρr⟩ := hρ _ hσ
    have hle : rayFraction z ≤ ρ (rayAngle z) :=
      (bendRadius_rayPoint_le_iff hσ (by norm_num) hρ1.le hρr hm0.le).1.1 (by rw [he]; exact hzr)
    obtain ⟨s, hs, hsσ⟩ := hsurj hσ
    refine ⟨(s, rayFraction z / ρ (rayAngle z)), ⟨⟨hs, div_nonneg hm0.le hρ1.le,
      (div_le_one hρ1).2 hle⟩, div_pos hm0 hρ1⟩, ?_⟩
    show rayPoint (β s) (rayFraction z / ρ (rayAngle z) * ρ (β s)) = z
    rw [hsσ, div_mul_cancel₀ _ hρ1.ne', he]
  · intro s hs
    simp [rayPoint]
  · intro s hs
    obtain ⟨hσ, hh⟩ := hβ s hs
    simp only [one_mul]
    exact ⟨(hρ _ hσ).2, hh⟩
  · intro τ hτ
    simp only [hβ0, hρ0]
    norm_num [rayPoint, outerEdge]
    ring
  · intro τ hτ
    simp only [hβ1, hρ1]
    norm_num [rayPoint, outerEdge]
    ring

/-- A filling outside the U-turn of radius `3/16` exists: along the rays, from the three edges to
the U-turn. -/
theorem exists_isEdgeFill : ∃ f, IsEdgeFill f := by
  obtain ⟨β, ρ, hβc, hρc, hβm, hβ0, hβ1, hρ0, hρ1, hρ, hβ⟩ :=
    exists_turn_data (r := 3 / 16) (by norm_num) (by norm_num)
  let mix : ℝ × ℝ → ℝ := fun p => (1 - p.2) * p.1 + p.2 * β p.1
  have hmixc : ContinuousOn mix unitSquare :=
    (continuousOn_const.sub continuousOn_snd |>.mul continuousOn_fst).add
      (continuousOn_snd.mul (hβc.comp continuousOn_fst fun p hp => hp.1))
  have hmix : ∀ p ∈ unitSquare, mix p ∈ Icc (0 : ℝ) 1 := fun p hp =>
    convex_Icc (0 : ℝ) 1 hp.1 (hβ _ hp.1).1 (by linarith [hp.2.2]) hp.2.1 (by ring)
  let frac : ℝ × ℝ → ℝ := fun p => 1 - p.2 * (1 - ρ (mix p))
  have hfrac : ∀ p ∈ unitSquare, frac p ∈ Ioc (0 : ℝ) 1 ∧ ρ (mix p) ≤ frac p := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, -⟩ := hρ _ (hmix p hp)
    have h3 := hp.2.1
    have h4 := hp.2.2
    simp only [frac, mem_Ioc]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩
  refine ⟨fun p => rayPoint (mix p) (frac p), ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact continuous_rayPoint.comp_continuousOn (hmixc.prodMk (continuousOn_const.sub
      (continuousOn_snd.mul (continuousOn_const.sub (hρc.comp_continuousOn hmixc)))))
  · intro p hp
    obtain ⟨⟨h0, h1⟩, h2⟩ := hfrac p hp
    obtain ⟨⟨hρ1, -⟩, hρr⟩ := hρ _ (hmix p hp)
    exact ⟨rayPoint_mem (hmix p hp) ⟨h0.le, h1⟩,
      (bendRadius_rayPoint_le_iff (hmix p hp) (by norm_num) hρ1.le hρr h0.le).2.2 h2⟩
  · intro p hp q hq e
    have e1 : mix p = mix q := by
      have := congrArg rayAngle e
      rwa [rayAngle_rayPoint (hmix p hp) (hfrac p hp).1.1,
        rayAngle_rayPoint (hmix q hq) (hfrac q hq).1.1] at this
    have e2 := congrArg rayFraction e
    rw [rayFraction_rayPoint (hmix p hp) (hfrac p hp).1.1.le,
      rayFraction_rayPoint (hmix q hq) (hfrac q hq).1.1.le] at e2
    have hlt : ρ (mix q) < 1 := (hρ _ (hmix q hq)).1.2
    have e3 : p.2 = q.2 := by
      simp only [frac, e1, sub_right_inj] at e2
      exact mul_right_cancel₀ (by linarith) e2
    refine Prod.ext ?_ e3
    simp only [mix, e3] at e1
    have hstrict : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x < y →
        (1 - q.2) * x + q.2 * β x < (1 - q.2) * y + q.2 * β y := fun x hx y hy hxy => by
      rcases hq.2.1.eq_or_lt with h | h
      · rw [← h]
        linarith
      · nlinarith [mul_pos h (sub_pos.2 (hβm hx hy hxy)),
          mul_nonneg (sub_nonneg.2 hq.2.2) (sub_nonneg.2 hxy.le)]
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact absurd e1 (hstrict _ hp.1 _ hq.1 h).ne
    · exact h
    · exact absurd e1.symm (hstrict _ hq.1 _ hp.1 h).ne
  · rintro z ⟨hz, hzr⟩
    have hz0 : z ≠ (1, 1 / 2) := by
      rintro rfl
      rw [mem_ofPred_eq, bendRadius_of_le (by norm_num)] at hzr
      norm_num at hzr
    obtain ⟨he, hσ, hm0, hm1⟩ := rayPoint_rayAngle hz hz0
    obtain ⟨⟨hρ1, hρ2⟩, hρr⟩ := hρ _ hσ
    have hle : ρ (rayAngle z) ≤ rayFraction z :=
      (bendRadius_rayPoint_le_iff hσ (by norm_num) hρ1.le hρr hm0.le).2.1 (by rw [he]; exact hzr)
    set τ := (1 - rayFraction z) / (1 - ρ (rayAngle z)) with hτ
    have hτ0 : 0 ≤ τ := div_nonneg (by linarith) (by linarith)
    have hτ1 : τ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    obtain ⟨s, hs, hsσ⟩ : rayAngle z ∈ (fun s => mix (s, τ)) '' Icc 0 1 := by
      refine intermediate_value_Icc zero_le_one (hmixc.comp
        (Continuous.prodMk_left τ).continuousOn fun s hs => ⟨hs, hτ0, hτ1⟩) ?_
      simpa [mix, hβ0, hβ1] using hσ
    refine ⟨(s, τ), ⟨hs, hτ0, hτ1⟩, ?_⟩
    change mix (s, τ) = rayAngle z at hsσ
    show rayPoint (mix (s, τ)) (1 - τ * (1 - ρ (mix (s, τ)))) = z
    rw [hsσ, hτ, div_mul_cancel₀ _ (by linarith), sub_sub_cancel, he]
  · intro s hs
    obtain ⟨hσ, hh⟩ := hβ s hs
    simp only [mix, frac, sub_self, zero_mul, one_mul, zero_add, sub_sub_cancel]
    exact ⟨(hρ _ hσ).2, hh⟩
  · intro τ hτ
    simp only [mix, frac, hβ0, mul_zero, add_zero, hρ0]
    norm_num [rayPoint, outerEdge]
    ring
  · intro τ hτ
    simp only [mix, frac, hβ1, mul_one, sub_add_cancel, hρ1]
    norm_num [rayPoint, outerEdge]
    ring
  all_goals
    intro u
    obtain ⟨hu0, hu1⟩ := u.2
    simp only [mix, frac, sub_zero, zero_mul, one_mul, add_zero, rayPoint, outerEdge, downArm,
      bottomArm, upArm]
    refine Prod.ext ?_ ?_ <;> grind

end BordismPresentation.Fold
