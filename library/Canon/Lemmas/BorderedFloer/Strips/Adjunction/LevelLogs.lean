/-
Logarithms of the sheets at a height and their differences.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.ChordSigns
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EdgeAngle
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LevelSheets
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.PairLoops
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Spin

/-!
# Differences of sheets at a height

In the chart at the puncture a sheet at a height runs along the arc of the circle into the origin
in the direction of one end of its chord and out along the other.  Close to the height, of two
sheets the one with the narrower chord is larger, and with chords equally wide neither difference
is a negative multiple of the first.  A sheet differs from its own turn by a multiple of itself
whose argument follows that of the turning vector.  So for a small turn of the second sheet the
difference has a logarithm near the height inside the disc, whose change between two ends on the
circle exceeds that along two sides of a square by the defect of the two chords.

## Main results

* `BorderedFloer.Strips.Adjunction.IsLevel.isRayPath`: a sheet along the circle.
* `BorderedFloer.Strips.Adjunction.IsLevel.exists_dominance`: which sheet is larger.
* `BorderedFloer.Strips.Adjunction.IsLevel.diagonal`: the defect of two sheets.
-/

open scoped Manifold Topology Real
open Set Filter Metric Complex HeegaardFloer FloerAnalysis SectorPuncture ContinuousLog

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {φ : ℂ → ℝ}

/-- Turning a ray path between ends turns each direction to the side of its end. -/
theorem IsRayPath.spun (hφ : IsEndProfile H φ) {P : ℝ → ℂ} {a c b : ℝ} {q q' : Fin (4 * k)}
    (h : IsRayPath P a c b (H.angle q) (H.angle q')) (s : ℝ) :
    IsRayPath (fun t => Adjunction.spun φ s (P t)) a c b
      (H.angle q + s * endSign Z q) (H.angle q' + s * endSign Z q') := by
  refine ⟨h.inside, (continuous_spun hφ).comp_continuousOn
      (continuousOn_const.prodMk h.continuous),
    fun t ht => by rw [spun_eq_zero_iff]; exact h.eq_zero_iff t ht,
    fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := spun_ray hφ q (h.before t ht) s
    rw [h2]
    exact h1
  · obtain ⟨h1, h2⟩ := spun_ray hφ q' (h.after t ht) s
    rw [h2]
    exact h1

/-- The angle from one direction to a nearby one seen from the difference of two equal vectors. -/
theorem cone_self {A x r : ℝ} (hr : 0 < r) (hx : x ≠ 0)
    (hre : 0 < (dslope exp 0 ((x : ℂ) * I)).re) :
    cone A (A + x) r r = A + ((dslope exp 0 ((x : ℂ) * I)).arg - π / 2 * side x) := by
  have h1 : 1 - exp ((x : ℂ) * I) = (((-x : ℝ) : ℂ) * I) * dslope exp 0 ((x : ℂ) * I) := by
    have h := sub_smul_dslope exp 0 ((x : ℂ) * I)
    simp only [sub_zero, smul_eq_mul, exp_zero] at h
    push_cast
    linear_combination h
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have hI : (((-x : ℝ) : ℂ) * I).arg = -(π / 2 * side x) := by
    rcases lt_or_gt_of_ne hx with hn | hp
    · rw [side_of_neg hn, arg_eq_pi_div_two_iff.2 ⟨by simp, by simpa using hn⟩]
      push_cast
      ring
    · rw [side_of_pos hp, arg_eq_neg_pi_div_two_iff.2 ⟨by simp, by simpa using hp⟩]
      push_cast
      ring
  have hside : side x = 1 ∨ side x = -1 :=
    (lt_or_gt_of_ne hx).symm.imp side_of_pos side_of_neg
  rw [cone, add_sub_cancel_left, show (r : ℂ) - r * exp ((x : ℂ) * I) =
    (r : ℂ) * (1 - exp ((x : ℂ) * I)) by ring, arg_real_mul _ hr, h1,
    (arg_mul_eq_add_arg_iff (mul_ne_zero (ofReal_ne_zero.2 (neg_ne_zero.2 hx)) I_ne_zero)
      fun e => by simp [e] at hre).2, hI]
  · ring
  · rw [hI]
    rcases hside with e | e <;> rw [e] <;> push_cast <;> exact ⟨by linarith, by linarith⟩

/-- **The diagonal of a ray path with its own small turn.**  A logarithm of the difference changes
by the sides below the diagonal, a count of signs and the change of the side along the path. -/
theorem IsRayPath.diagonal_self (hφ : IsEndProfile H φ) {P : ℝ → ℂ} {a c b : ℝ}
    {q q' : Fin (4 * k)} (hP : IsRayPath P a c b (H.angle q) (H.angle q')) {s : ℝ} (hs : s ≠ 0)
    (hre : ∀ w : ℂ, ‖w‖ ≤ |s| → 0 < (dslope exp 0 w).re)
    (hA : ∀ i j, Apart (H.angle i) (H.angle j + s * endSign Z j)) {Y : Type*} [TopologicalSpace Y]
    {K : Set Y} {p : Y → ℂ} {y₀ y₁ : Y} (hp : ContinuousOn p K)
    (hPa : exp (p y₀) = P a ∧ (p y₀).im = H.angle q)
    (hPb : exp (p y₁) = P b ∧ (p y₁).im = H.angle q') :
    ∃ (L : Y → ℂ) (h₀ v₁ : ℝ), ContinuousOn L K ∧
      (∀ y ∈ K, exp (p y) - Adjunction.spun φ s (exp (p y)) = exp (L y)) ∧
      HasArgChange (fun t => P t - Adjunction.spun φ s (P a)) a b h₀ ∧
      HasArgChange (fun t => P b - Adjunction.spun φ s (P t)) a b v₁ ∧
      (L y₁).im - (L y₀).im = h₀ + v₁ + π * (side (H.angle q + s * endSign Z q - H.angle q) -
        side (H.angle q + s * endSign Z q - H.angle q') +
          if 0 < s then endSign Z q' - endSign Z q else 0 : ℤ) := by
  have hQ := hP.spun hφ s
  have e1 := hP.edge_fst hQ.norm_left (hA q q) (hA q' q)
  have e4 := hQ.edge_snd hP.norm_right (hA q' q) (hA q' q')
  rw [← hQ.apply_left] at e1
  rw [← hP.apply_right] at e4
  have hds : Continuous (dslope exp (0 : ℂ)) := continuous_iff_continuousAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · exact continuousAt_dslope_same.2 differentiableAt_exp
    · exact (continuousAt_dslope_of_ne hz).2 continuous_exp.continuousAt
  have hn : ∀ w : ℂ, ‖(s : ℂ) * spin φ w‖ ≤ |s| := fun w => by
    rw [norm_mul, norm_spin, mul_one, norm_real, Real.norm_eq_abs]
  have hc : ContinuousOn (fun y => exp (p y)) K := continuous_exp.comp_continuousOn hp
  have hsp : ContinuousOn (fun y => spin φ (exp (p y))) K :=
    hφ.continuousOn_spin.comp hc fun y _ => exp_ne_zero _
  refine ⟨fun y => p y + log ((-s : ℝ) : ℂ) + ((π / 2 * φ (exp (p y)) : ℝ) : ℂ) * I +
      log (dslope exp 0 ((s : ℂ) * spin φ (exp (p y)))), _, _, ?_, fun y _ => ?_, e1, e4, ?_⟩
  · exact ((hp.add continuousOn_const).add (((continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul (hφ.continuousOn.comp hc fun y _ => exp_ne_zero _))).mul
        continuousOn_const))).add ((hds.comp_continuousOn (continuousOn_const.mul hsp)).clog
          fun y _ => mem_slitPlane_iff.2 (Or.inl (hre _ (hn _))))
  · have hd := sub_smul_dslope exp 0 ((s : ℂ) * spin φ (exp (p y)))
    simp only [sub_zero, smul_eq_mul, exp_zero] at hd
    rw [exp_add, exp_add, exp_add, exp_log (ofReal_ne_zero.2 (neg_ne_zero.2 hs)),
      exp_log fun e => by simpa [e] using hre _ (hn (exp (p y))), Adjunction.spun]
    show _ = _ * spin φ (exp (p y)) * _
    push_cast
    linear_combination exp (p y) * hd
  · have hend : ∀ {y : Y} {t : ℝ} {j : Fin (4 * k)}, exp (p y) = P t →
        P t = ‖P t‖ * exp ((H.angle j : ℂ) * I) → (p y).im = H.angle j →
        (p y + log ((-s : ℝ) : ℂ) + ((π / 2 * φ (exp (p y)) : ℝ) : ℂ) * I +
            log (dslope exp 0 ((s : ℂ) * spin φ (exp (p y))))).im =
          cone (H.angle j) (H.angle j + s * endSign Z j) ‖P t‖ ‖Adjunction.spun φ s (P t)‖ +
            π * (if 0 < s then 1 + endSign Z j else 0 : ℤ) := by
      intro y t j he hray him
      have hpos : 0 < ‖P t‖ := by rw [← he, norm_exp]; exact Real.exp_pos _
      have hsj : s * endSign Z j ≠ 0 := by
        rcases endSign_eq (Z := Z) j with e | e <;> simp [e, hs]
      have hv : φ (exp (p y)) = endSign Z j := by
        rw [he, hray]
        exact hφ.ray j _ hpos
      have harg : (s : ℂ) * spin φ (exp (p y)) = ((s * endSign Z j : ℝ) : ℂ) * I := by
        rw [he, hray, hφ.spin_ray j hpos]
        push_cast
        ring
      rw [(spun_ray hφ j hray s).2,
        cone_self hpos hsj (hre _ (harg ▸ hn (exp (p y))))]
      simp only [add_im, log_im, mul_I_im, ofReal_re, harg, hv, him]
      rcases lt_or_gt_of_ne hs with hn' | hp'
      · rw [arg_ofReal_of_nonneg (by linarith), if_neg hn'.not_gt]
        rcases endSign_eq (Z := Z) j with e | e <;> rw [e] <;> push_cast
        · rw [side_of_neg (show s * 1 < 0 by linarith)]; push_cast; ring
        · rw [side_of_pos (show 0 < s * -1 by linarith)]; push_cast; ring
      · rw [arg_ofReal_of_neg (by linarith), if_pos hp']
        rcases endSign_eq (Z := Z) j with e | e <;> rw [e] <;> push_cast
        · rw [side_of_pos (show 0 < s * 1 by linarith)]; push_cast; ring
        · rw [side_of_neg (show s * -1 < 0 by linarith)]; push_cast; ring
    rw [hend hPb.1 hP.apply_right hPb.2, hend hPa.1 hP.apply_left hPa.2]
    split_ifs <;> push_cast <;> ring

/-- For small nonzero turns, shifted directions keep their order and differ. -/
theorem eventually_isSmallShift {n : ℕ} {θ : Fin n → ℝ} {σ : Fin n → ℤ} (hθ : StrictAnti θ)
    (hσ : ∀ q, σ q = 1 ∨ σ q = -1) (hI : ∀ q, θ q ∈ Ioo (-(2 * π)) 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, IsSmallShift θ s ∧ ∀ i j, Apart (θ i) (θ j + s * σ j) := by
  have hc : ∀ c : ℝ, 0 < c → ∀ᶠ s : ℝ in 𝓝 0, |s| < c := fun c hc => by
    have h : Tendsto (fun s : ℝ => |s|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ))
    exact h.eventually (eventually_lt_nhds hc)
  have h1 : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ i j, i ≠ j → |s| < |θ i - θ j| :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij =>
      (hc _ (abs_pos.2 (sub_ne_zero.2 (hθ.injective.ne hij)))).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ i j, |s| < 2 * π - |θ j - θ i| :=
    eventually_all.2 fun i => eventually_all.2 fun j => (hc _ (sub_pos.2 (abs_sub_lt_iff.2
      ⟨by linarith [(hI i).1, (hI j).2], by linarith [(hI i).2, (hI j).1]⟩))).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [h1, h2, self_mem_nhdsWithin] with s h1 h2 (hs : s ≠ 0)
  refine ⟨⟨hs, h1⟩, fun i j => ⟨fun e => ?_, ?_⟩⟩
  · have hij' : |θ i - θ j| = |s| := by
      rw [← abs_mul_sign hσ s j, show θ i - θ j = s * σ j by linarith]
    rcases eq_or_ne i j with rfl | hij
    · exact hs (abs_eq_zero.1 (by rw [← hij', sub_self, abs_zero]))
    · exact (h1 i j hij).ne hij'.symm
  · rw [show θ j + s * σ j - θ i = θ j - θ i + s * σ j by ring]
    linarith [abs_add_le (θ j - θ i) (s * σ j), h2 i j, abs_mul_sign hσ s j]

variable {f : ℂ → SymmetricProductSpace H.Surface H.genus} {T R : ℝ}
  {P : Fin H.genus → ℂ → H.Surface} {C : Finset (Fin H.genus)}
  {ch : Fin H.genus → Fin (4 * k) × Fin (4 * k)} {g : Fin H.genus → ℂ → ℂ}

variable (H) in
/-- The logarithm in the chart at the puncture of a sheet through it with the chord `c`. -/
def sheetLog (c : Fin (4 * k) × Fin (4 * k)) (g : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  (H.angle c.2 : ℂ) * I + (East.exponent H c : ℂ) * upperLog ζ + g ζ

variable (H) in
/-- A sheet at the height `T` in the chart at the puncture, on the disc. -/
def sheetValue (T : ℝ) (P : Fin H.genus → ℂ → H.Surface) (i : Fin H.genus) (z : ℂ) : ℂ :=
  H.endChart (P i (levelCoord T z))

/-- The logarithm of a sheet is continuous off the point of the height. -/
theorem IsLevel.continuousOn_sheetLog (h : IsLevel H f T R P C ch g) {i : Fin H.genus}
    (hi : i ∈ C) : ContinuousOn (sheetLog H (ch i) (g i)) (halfDisc R \ {0}) := by
  refine (continuousOn_const.add (continuousOn_const.mul fun ζ hζ => ?_)).add
    ((h.log i hi).2.1.mono sdiff_subset)
  exact (differentiableAt_upperLog hζ.1.2 hζ.2).continuousAt.continuousWithinAt

/-- It is a logarithm of the sheet. -/
theorem IsLevel.exp_sheetLog (h : IsLevel H f T R P C ch g) {i : Fin H.genus} (hi : i ∈ C) {z : ℂ}
    (hz : levelCoord T z ∈ halfDisc R) (hz0 : levelCoord T z ≠ 0) :
    exp (sheetLog H (ch i) (g i) (levelCoord T z)) = sheetValue H T P i z :=
  (((h.log i hi).2.2.2 _ hz).2 hz0).symm

/-- On the circle, after the height the argument is the angle of the final point of the chord and
before it that of the initial one. -/
theorem IsLevel.im_sheetLog (h : IsLevel H f T R P C ch g) {i : Fin H.genus} (hi : i ∈ C) {t : ℝ}
    (ht : (t : ℂ) ∈ halfDisc R) :
    (0 < t → (sheetLog H (ch i) (g i) (t : ℂ)).im = H.angle (ch i).2) ∧
      (t < 0 → (sheetLog H (ch i) (g i) (t : ℂ)).im = H.angle (ch i).1) := by
  have hg := (h.log i hi).2.2.1 _ ht (ofReal_im t)
  refine ⟨fun ht0 => ?_, fun ht0 => ?_⟩
  · simp [sheetLog, hg, upperLog_im_of_pos (z := (t : ℂ)) (by simp) (by simpa using ht0)]
  · simp only [sheetLog, add_im, mul_im, ofReal_re, ofReal_im, I_im, I_re, zero_mul, mul_one,
      add_zero, hg, upperLog_im_of_neg (z := (t : ℂ)) (by simp) (by simpa using ht0), East.exponent,
      div_mul_cancel₀ _ Real.pi_pos.ne', mul_zero]
    ring

/-- The sheet is continuous where the coordinate is in the half disc. -/
theorem IsLevel.continuousOn_sheetValue (h : IsLevel H f T R P C ch g) {i : Fin H.genus}
    (hi : i ∈ C) {K : Set ℂ}
    (hK : ∀ z ∈ K, z ∈ closedBall (0 : ℂ) 1 \ {-I, I} ∧ levelCoord T z ∈ halfDisc R) :
    ContinuousOn (sheetValue H T P i) K :=
  H.endChart.continuousOn.comp ((h.continuous i).comp
    ((continuousOn_levelCoord T).mono fun z hz => (hK z hz).1) fun z hz => (hK z hz).2)
    fun z hz => ((h.log i hi).2.2.2 _ (hK z hz).2).1

/-- The points of the open right half circle are not `±i`. -/
theorem circlePoint_mem_disc {θ : ℝ} (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    circlePoint θ ∈ closedBall (0 : ℂ) 1 \ {-I, I} := by
  refine ⟨by simp [norm_circlePoint], fun e => ?_⟩
  have := re_circlePoint θ ▸ Real.cos_pos_of_mem_Ioo hθ
  rcases e with e | e <;> rw [e] at this <;> simp at this

/-- **A sheet along the circle.** -/
theorem IsLevel.isRayPath (h : IsLevel H f T R P C ch g) {i : Fin H.genus} (hi : i ∈ C) {a b : ℝ}
    (ha : a ∈ Ioo (-(π / 2)) (edgeAngle T)) (hb : b ∈ Ioo (edgeAngle T) (π / 2))
    (hab : ∀ θ ∈ Icc a b, levelCoord T (circlePoint θ) ∈ halfDisc R) :
    IsRayPath (fun θ => sheetValue H T P i (circlePoint θ)) a (edgeAngle T) b
      (H.angle (ch i).1) (H.angle (ch i).2) := by
  have hI : ∀ θ ∈ Icc a b, θ ∈ Ioo (-(π / 2)) (π / 2) := fun θ hθ =>
    ⟨ha.1.trans_le hθ.1, hθ.2.trans_lt hb.2⟩
  have h0 : sheetValue H T P i (circlePoint (edgeAngle T)) = 0 := by
    rw [sheetValue, levelCoord_circlePoint, sub_self, ofReal_zero, h.puncture i hi,
      H.endChart_spec.2.1]
  have key : ∀ θ ∈ Icc a b, θ ≠ edgeAngle T → ∀ X : ℝ,
      (θ < edgeAngle T → X = H.angle (ch i).1) → (edgeAngle T < θ → X = H.angle (ch i).2) →
      sheetValue H T P i (circlePoint θ) ≠ 0 ∧ sheetValue H T P i (circlePoint θ) =
        ‖sheetValue H T P i (circlePoint θ)‖ * exp ((X : ℂ) * I) := by
    intro θ hθ hne X hX1 hX2
    obtain ⟨t, ht, hneg, hpos, -⟩ := exists_levelCoord_eq T (hI θ hθ)
    have hmem : (t : ℂ) ∈ halfDisc R := ht ▸ hab θ hθ
    have ht0 : levelCoord T (circlePoint θ) ≠ 0 := by
      rw [ht, Ne, ofReal_eq_zero]
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact (hneg h').ne
      · exact (hpos h').ne'
    have him : (sheetLog H (ch i) (g i) (t : ℂ)).im = X := by
      rcases lt_or_gt_of_ne hne with h' | h'
      · rw [hX1 h', (h.im_sheetLog hi hmem).2 (hneg h')]
      · rw [hX2 h', (h.im_sheetLog hi hmem).1 (hpos h')]
    rw [← h.exp_sheetLog hi (hab θ hθ) ht0, ht]
    refine ⟨exp_ne_zero _, ?_⟩
    rw [norm_exp, ofReal_exp, ← Complex.exp_add, ← him, re_add_im]
  refine ⟨⟨ha.2, hb.1⟩, (h.continuousOn_sheetValue hi (K := circlePoint '' Icc a b) ?_).comp
    continuous_circlePoint.continuousOn fun θ hθ => mem_image_of_mem _ hθ, fun θ hθ => ⟨?_, ?_⟩,
    fun θ hθ => ?_, fun θ hθ => ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨circlePoint_mem_disc (hI θ hθ), hab θ hθ⟩
  · intro e
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (key θ hθ hne _ (fun _ => rfl) fun h'' => absurd h'' h'.not_gt).1 e
    · exact (key θ hθ hne _ (fun h'' => absurd h'' h'.not_gt) fun _ => rfl).1 e
  · rintro rfl
    exact h0
  · rcases hθ.2.eq_or_lt with rfl | h'
    · simp [h0]
    · exact (key θ ⟨hθ.1, hθ.2.trans hb.1.le⟩ h'.ne _ (fun _ => rfl)
        fun h'' => absurd h'' h'.not_gt).2
  · rcases hθ.1.eq_or_lt with rfl | h'
    · simp [h0]
    · exact (key θ ⟨ha.2.le.trans hθ.1, hθ.2⟩ h'.ne' _ (fun h'' => absurd h'' h'.not_gt)
        fun _ => rfl).2

variable (H) in
/-- The logarithm of a sheet through the puncture turned by the time `s`. -/
def turnedLog (φ : ℂ → ℝ) (c : Fin (4 * k) × Fin (4 * k)) (g : ℂ → ℂ) (s : ℝ) (ζ : ℂ) : ℂ :=
  sheetLog H c g ζ + (s : ℂ) * spin φ (exp (sheetLog H c g ζ))

variable (H) in
/-- The time `s` is so small that the quotient of the exponential has positive real part, and near
the height, of two different sheets, the one with the narrower chord is larger and leaves the
difference with the other, turned by `s`, in the slit plane. -/
def IsDominated (φ : ℂ → ℝ) (C : Finset (Fin H.genus))
    (ch : Fin H.genus → Fin (4 * k) × Fin (4 * k)) (g : Fin H.genus → ℂ → ℂ) (r s : ℝ) : Prop :=
  (∀ w : ℂ, ‖w‖ ≤ |s| → 0 < (dslope exp 0 w).re) ∧
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ ζ ∈ halfDisc r \ {0},
    (East.exponent H (ch i) ≤ East.exponent H (ch j) →
      1 - exp (turnedLog H φ (ch j) (g j) s ζ - sheetLog H (ch i) (g i) ζ) ∈ slitPlane) ∧
    (East.exponent H (ch j) < East.exponent H (ch i) →
      (sheetLog H (ch i) (g i) ζ).re < (turnedLog H φ (ch j) (g j) s ζ).re)

/-- **Which sheet is larger.** -/
theorem IsLevel.exists_dominance (h : IsLevel H f T R P C ch g) (φ : ℂ → ℝ) :
    ∃ r, 0 < r ∧ r ≤ R ∧ ∀ᶠ s : ℝ in 𝓝[≠] 0, IsDominated H φ C ch g r s := by
  set F := 𝓝[halfDisc R \ {0}] (0 : ℂ)
  have h0 : (0 : ℂ) ∈ halfDisc R := ⟨mem_ball_self h.radius.1, le_refl (0 : ℝ)⟩
  have hlim : ∀ i ∈ C, Tendsto (g i) F (𝓝 (g i 0)) := fun i hi =>
    ((h.log i hi).2.1 0 h0).tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)
  have hturn : ∀ (s : ℝ) (w : ℂ), |((s : ℂ) * spin φ w).re| ≤ |s| := fun s w =>
    (abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_spin, mul_one, norm_real, Real.norm_eq_abs])
  have hre : ∀ i ∈ C, ∀ j ∈ C, East.exponent H (ch i) < East.exponent H (ch j) →
      ∀ᶠ ζ in F, (sheetLog H (ch j) (g j) ζ).re + 1 < (sheetLog H (ch i) (g i) ζ).re := by
    intro i hi j hj hlt
    have hlog : Tendsto (fun ζ : ℂ => Real.log ‖ζ‖) F atBot :=
      (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).mono_left
        (nhdsWithin_mono _ fun ζ hζ => hζ.2)
    have hsum := (hlog.const_mul_atBot (sub_pos.2 hlt)).atBot_add
      ((continuous_re.tendsto _).comp ((hlim j hj).sub (hlim i hi)))
    filter_upwards [hsum.eventually (eventually_lt_atBot (-1))] with ζ hζ
    simp only [Function.comp_apply, sub_re] at hζ
    simp only [sheetLog, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
      zero_mul, upperLog_re, zero_add]
    linarith
  -- equal widths
  have heq : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → East.exponent H (ch i) = East.exponent H (ch j) →
      ∀ᶠ p : ℂ × ℝ in F ×ˢ 𝓝 0,
        1 - exp (turnedLog H φ (ch j) (g j) p.2 p.1 - sheetLog H (ch i) (g i) p.1) ∈
          slitPlane := by
    intro i hi j hj hne he
    have hval : ∀ p : ℂ × ℝ, turnedLog H φ (ch j) (g j) p.2 p.1 -
        sheetLog H (ch i) (g i) p.1 = ((H.angle (ch j).2 - H.angle (ch i).2 : ℝ) : ℂ) * I +
          (p.2 : ℂ) * spin φ (exp (sheetLog H (ch j) (g j) p.1)) + (g j p.1 - g i p.1) :=
        fun p => by
      simp only [turnedLog, sheetLog, he]
      push_cast
      ring
    have hz : Tendsto (fun p : ℂ × ℝ =>
        (p.2 : ℂ) * spin φ (exp (sheetLog H (ch j) (g j) p.1))) (F ×ˢ 𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun p : ℂ × ℝ => |p.2|) (fun p => ?_) ?_
      · rw [norm_mul, norm_spin, mul_one, norm_real, Real.norm_eq_abs]
      · have := (continuous_abs.tendsto (0 : ℝ)).comp (tendsto_snd (f := F) (g := 𝓝 (0 : ℝ)))
        simpa [Function.comp_def] using this
    have ht : Tendsto (fun p : ℂ × ℝ => 1 - exp (((H.angle (ch j).2 - H.angle (ch i).2 : ℝ) :
        ℂ) * I + (p.2 : ℂ) * spin φ (exp (sheetLog H (ch j) (g j) p.1)) + (g j p.1 - g i p.1)))
        (F ×ˢ 𝓝 0)
        (𝓝 (1 - exp (((H.angle (ch j).2 - H.angle (ch i).2 : ℝ) : ℂ) * I + 0 +
          (g j 0 - g i 0)))) :=
      tendsto_const_nhds.sub ((continuous_exp.tendsto _).comp ((tendsto_const_nhds.add hz).add
        (((hlim j hj).comp tendsto_fst).sub ((hlim i hi).comp tendsto_fst))))
    have hgim : ∀ l ∈ C, (g l 0).im = 0 := fun l hl => (h.log l hl).2.2.1 0 h0 rfl
    have hr : g j 0 - g i 0 = (((g j 0).re - (g i 0).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hgim i hi, hgim j hj])
    have hap : Apart (H.angle (ch i).2) (H.angle (ch j).2) :=
      ⟨H.angle_spec.1.injective.ne (h.ends i hi j hj hne).2.symm, abs_sub_lt_iff.2
        ⟨by linarith [(H.angle_spec.2 (ch i).2).1, (H.angle_spec.2 (ch j).2).2],
          by linarith [(H.angle_spec.2 (ch i).2).2, (H.angle_spec.2 (ch j).2).1]⟩⟩
    have hmem : 1 - exp (((H.angle (ch j).2 - H.angle (ch i).2 : ℝ) : ℂ) * I + 0 +
        (g j 0 - g i 0)) ∈ slitPlane := by
      rw [add_zero, Complex.exp_add, hr, mul_comm, ← ofReal_exp]
      simpa using sub_mem_slitPlane hap.exp_ne_one zero_le_one
        (Real.exp_pos ((g j 0).re - (g i 0).re)).le (Or.inl one_ne_zero)
    filter_upwards [ht.eventually (isOpen_slitPlane.mem_nhds hmem)] with p hp
    rwa [hval]
  have hsmall : ∀ᶠ s : ℝ in 𝓝[≠] 0, |s| ≤ 1 ∧ ∀ w : ℂ, ‖w‖ ≤ |s| → 0 < (dslope exp 0 w).re := by
    have hev : ∀ᶠ w : ℂ in 𝓝 0, 0 < (dslope exp 0 w).re :=
      (continuous_re.continuousAt.comp (continuousAt_dslope_same.2 differentiableAt_exp)
        ).eventually_mem (isOpen_lt continuous_const continuous_id |>.mem_nhds
          (show (0 : ℝ) < (dslope exp (0 : ℂ) 0).re by simp [dslope_same, Complex.deriv_exp]))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (0 : ℝ) (lt_min hε one_pos))] with s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_min_iff] at hs
    exact ⟨hs.2.le, fun w hw => hball (by rw [dist_zero_right]; linarith [hs.1])⟩
  have hall : ∀ᶠ p : ℂ × ℝ in F ×ˢ 𝓝[≠] 0, ∀ i ∈ C, ∀ j ∈ C, i ≠ j →
      (East.exponent H (ch i) ≤ East.exponent H (ch j) →
        1 - exp (turnedLog H φ (ch j) (g j) p.2 p.1 - sheetLog H (ch i) (g i) p.1) ∈
          slitPlane) ∧
      (East.exponent H (ch j) < East.exponent H (ch i) →
        (sheetLog H (ch i) (g i) p.1).re < (turnedLog H φ (ch j) (g j) p.2 p.1).re) := by
    refine C.eventually_all.2 fun i hi => C.eventually_all.2 fun j hj =>
      eventually_imp_distrib_left.2 fun hne => ?_
    rcases lt_trichotomy (East.exponent H (ch i)) (East.exponent H (ch j)) with hlt | he | hgt
    · filter_upwards [tendsto_fst.eventually (hre i hi j hj hlt),
        tendsto_snd.eventually hsmall] with p hp hp2
      refine ⟨fun _ => one_sub_mem_slitPlane ?_, fun hh => absurd hh hlt.not_gt⟩
      rw [norm_exp, Real.exp_lt_one_iff, turnedLog, sub_re, add_re]
      linarith [le_abs_self ((p.2 : ℂ) * spin φ (exp (sheetLog H (ch j) (g j) p.1))).re,
        hturn p.2 (exp (sheetLog H (ch j) (g j) p.1)), hp2.1]
    · filter_upwards [(heq i hi j hj hne he).filter_mono
        (prod_mono_right _ nhdsWithin_le_nhds)] with p hp
      exact ⟨fun _ => hp, fun hh => absurd hh he.not_gt⟩
    · filter_upwards [tendsto_fst.eventually (hre j hj i hi hgt),
        tendsto_snd.eventually hsmall] with p hp hp2
      refine ⟨fun hh => absurd hh hgt.not_ge, fun _ => ?_⟩
      rw [turnedLog, add_re]
      linarith [neg_abs_le ((p.2 : ℂ) * spin φ (exp (sheetLog H (ch j) (g j) p.1))).re,
        hturn p.2 (exp (sheetLog H (ch j) (g j) p.1)), hp2.1]
  obtain ⟨Pζ, hPζ, Ps, hPs, hP⟩ := Filter.eventually_prod_iff.1 hall
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hPζ
  refine ⟨min r R, lt_min hr h.radius.1, min_le_right _ _, ?_⟩
  filter_upwards [hPs, hsmall] with s hs hs1
  refine ⟨hs1.2, fun i hi j hj hne ζ hζ => ?_⟩
  refine hP (hball ⟨ball_subset_ball (min_le_left _ _) hζ.1.1, ?_⟩) hs i hi j hj hne
  exact ⟨⟨ball_subset_ball (min_le_right _ _) hζ.1.1, hζ.1.2⟩, hζ.2⟩

open Classical in
/-- **The defect of two sheets.** -/
theorem IsLevel.diagonal (h : IsLevel H f T R P C ch g) (hφ : IsEndProfile H φ) {i j : Fin H.genus}
    (hi : i ∈ C) (hj : j ∈ C) {r s : ℝ} (hr : r ≤ R) (hs : IsDominated H φ C ch g r s)
    (hsm : IsSmallShift H.angle s)
    (hA : ∀ p q, Apart (H.angle p) (H.angle q + s * endSign Z q)) {a b : ℝ}
    (ha : a ∈ Ioo (-(π / 2)) (edgeAngle T)) (hb : b ∈ Ioo (edgeAngle T) (π / 2))
    (hab : ∀ θ ∈ Icc a b, levelCoord T (circlePoint θ) ∈ halfDisc R) {K : Set ℂ}
    (hK : ∀ z ∈ K, z ∈ closedBall (0 : ℂ) 1 \ {-I, I} ∧ levelCoord T z ∈ halfDisc r \ {0})
    (haK : circlePoint a ∈ K) (hbK : circlePoint b ∈ K) :
    ∃ (L : ℂ → ℂ) (h₀ v₁ : ℝ), ContinuousOn L K ∧
      (∀ z ∈ K, sheetValue H T P i z - Adjunction.spun φ s (sheetValue H T P j z) = exp (L z)) ∧
      HasArgChange (fun t => sheetValue H T P i (circlePoint t) -
        Adjunction.spun φ s (sheetValue H T P j (circlePoint a))) a b h₀ ∧
      HasArgChange (fun t => sheetValue H T P i (circlePoint b) -
        Adjunction.spun φ s (sheetValue H T P j (circlePoint t))) a b v₁ ∧
      (L (circlePoint b)).im - (L (circlePoint a)).im = h₀ + v₁ + π * levelDefect H.angle
        (endSign Z) (Narrower H.angle (ch i) (ch j)) (ch i) (ch j) s := by
  have hKR : ∀ z ∈ K, levelCoord T z ∈ halfDisc R := fun z hz =>
    ⟨ball_subset_ball hr (hK z hz).2.1.1, (hK z hz).2.1.2⟩
  set p : ℂ → ℂ := fun z => sheetLog H (ch i) (g i) (levelCoord T z)
  set q : ℂ → ℂ := fun z => turnedLog H φ (ch j) (g j) s (levelCoord T z)
  have hcont : ∀ {l}, l ∈ C → ContinuousOn (fun z => sheetLog H (ch l) (g l) (levelCoord T z)) K :=
    fun {l} hl => (h.continuousOn_sheetLog hl).comp ((continuousOn_levelCoord T).mono fun z hz =>
      (hK z hz).1) fun z hz => ⟨hKR z hz, (hK z hz).2.2⟩
  have hpq : ∀ z ∈ K, exp (p z) = sheetValue H T P i z ∧
      exp (q z) = Adjunction.spun φ s (sheetValue H T P j z) := fun z hz =>
    ⟨h.exp_sheetLog hi (hKR z hz) (hK z hz).2.2, by
      simp only [q, turnedLog]
      rw [Complex.exp_add, h.exp_sheetLog hj (hKR z hz) (hK z hz).2.2, mul_comm, Adjunction.spun]⟩
  have hend : ∀ {l}, l ∈ C →
      (sheetLog H (ch l) (g l) (levelCoord T (circlePoint a))).im = H.angle (ch l).1 ∧
      (sheetLog H (ch l) (g l) (levelCoord T (circlePoint b))).im = H.angle (ch l).2 := by
    intro l hl
    obtain ⟨ta, hta, hna, -, -⟩ := exists_levelCoord_eq T (θ := a)
      ⟨ha.1, ha.2.trans (hb.1.trans hb.2)⟩
    obtain ⟨tb, htb, -, hpb, -⟩ := exists_levelCoord_eq T (θ := b)
      ⟨ha.1.trans (ha.2.trans hb.1), hb.2⟩
    have hma : (ta : ℂ) ∈ halfDisc R := hta ▸ hKR _ haK
    have hmb : (tb : ℂ) ∈ halfDisc R := htb ▸ hKR _ hbK
    exact ⟨hta ▸ (h.im_sheetLog hl hma).2 (hna ha.2), htb ▸ (h.im_sheetLog hl hmb).1 (hpb hb.1)⟩
  have hP := h.isRayPath hi ha hb hab
  have hPj := h.isRayPath hj ha hb hab
  have hPa := And.intro (hpq _ haK).1 (hend hi).1
  have hPb := And.intro (hpq _ hbK).1 (hend hi).2
  rcases eq_or_ne i j with rfl | hne
  · obtain ⟨L, h₀, v₁, hL, he, hh, hv, hd⟩ :=
      hP.diagonal_self hφ hsm.1 hs.1 hA (hcont hi) hPa hPb
    refine ⟨L, h₀, v₁, hL, fun z hz => by rw [← he z hz, (hpq z hz).1], hh, hv, ?_⟩
    rw [hd, levelDefect, if_pos (show Narrower H.angle (ch i) (ch i) from Or.inr ⟨rfl, le_rfl⟩)]
    simp only [true_and]
  have hQ := hPj.spun hφ s
  have hq : ContinuousOn q K := (hcont hj).add (continuousOn_const.mul
    (hφ.continuousOn_spin.comp (continuous_exp.comp_continuousOn (hcont hj))
      fun z _ => exp_ne_zero _))
  have hqe : ∀ {θ : ℝ} {c : Fin (4 * k)}, circlePoint θ ∈ K →
      (sheetLog H (ch j) (g j) (levelCoord T (circlePoint θ))).im = H.angle c →
      sheetValue H T P j (circlePoint θ) =
        ‖sheetValue H T P j (circlePoint θ)‖ * exp ((H.angle c : ℂ) * I) →
      exp (q (circlePoint θ)) = Adjunction.spun φ s (sheetValue H T P j (circlePoint θ)) ∧
        (q (circlePoint θ)).im = H.angle c + s * endSign Z c := fun {θ c} hθ him hray =>
    ⟨(hpq _ hθ).2, by
      have hv := h.exp_sheetLog hj (hKR _ hθ) (hK _ hθ).2.2
      have hpos : 0 < ‖sheetValue H T P j (circlePoint θ)‖ := by
        rw [← hv, norm_exp]; exact Real.exp_pos _
      simp only [q, turnedLog, hv, add_im, him]
      rw [hray, hφ.spin_ray c hpos]
      simp⟩
  have hQa := hqe haK (hend hj).1 hPj.apply_left
  have hQb := hqe hbK (hend hj).2 hPj.apply_right
  obtain ⟨hn1, hn2⟩ := h.ends i hi j hj hne
  have hzero : ¬(ch i = ch j ∧ 0 < s) := fun e => hn1 (congrArg Prod.fst e.1)
  rcases le_or_gt (East.exponent H (ch i)) (East.exponent H (ch j)) with hle | hgt
  · obtain ⟨L, h₀, v₁, hL, he, hh, hv, hd⟩ := hP.diagonal hQ (hA _ _) (hA _ _) (hA _ _)
      (hcont hi) hq (fun z hz => (hs.2 i hi j hj hne _ (hK z hz).2).1 hle) hPa hPb hQa hQb
    refine ⟨L, h₀, v₁, hL, fun z hz => by rw [← he z hz, (hpq z hz).1, (hpq z hz).2], hh, hv, ?_⟩
    rw [hd, levelDefect, if_neg hzero, add_zero]
    split_ifs with hN
    · push_cast
      ring_nf
    · have hw : H.angle (ch i).1 - H.angle (ch i).2 = H.angle (ch j).1 - H.angle (ch j).2 := by
        refine le_antisymm ?_ (not_lt.1 fun hlt => hN (Or.inl hlt))
        have := mul_le_mul_of_nonneg_right hle Real.pi_pos.le
        simpa [East.exponent, div_mul_cancel₀ _ Real.pi_pos.ne'] using this
      rw [hsm.side_eq (endSign_eq (Z := Z)) hn1.symm, hsm.side_eq (endSign_eq (Z := Z)) hn2.symm,
        show H.angle (ch j).2 - H.angle (ch i).2 = H.angle (ch j).1 - H.angle (ch i).1 by linarith]
      push_cast
      ring_nf
  · obtain ⟨L, h₀, v₁, hL, he, hh, hv, hd⟩ := hP.diagonal_of_lt hQ (hA _ _) (hA _ _) (hA _ _)
      (hcont hi) hq (fun z hz => (hs.2 i hi j hj hne _ (hK z hz).2).2 hgt) haK hbK hPa hPb hQa hQb
    refine ⟨L, h₀, v₁, hL, fun z hz => by rw [← he z hz, (hpq z hz).1, (hpq z hz).2], hh, hv, ?_⟩
    rw [hd, levelDefect, if_neg fun hN => ?_, if_neg hzero, add_zero]
    · push_cast
      ring_nf
    · have hw := mul_lt_mul_of_pos_right hgt Real.pi_pos
      simp only [East.exponent, div_mul_cancel₀ _ Real.pi_pos.ne'] at hw
      rcases hN with hN | ⟨hN, -⟩ <;> linarith

end BorderedFloer.Strips.Adjunction
