/-
A half of a ball squashed onto its equatorial disc along vertical lines.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Squashing half balls

The lines of the unit ball parallel to the axis of the third coordinate are squashed: each is
parametrised by its length, and on the upper side `[-1, 1]` goes increasingly onto `[-1, 0]` by one
profile which is the identity up to `-c` and affine near `1`.  So the part at height at most `-c`
stays, the top goes to the equatorial disc, and near the top the depth below it is scaled by one
factor.

## Main definitions

* `DefectTQFT.FRS.IsSquashProfile c S`: the profiles.
* `DefectTQFT.FRS.squashHeight S b x y z`: the new height of a point.
* `DefectTQFT.FRS.ballSquash S b`: the squashing of the ball.

## Main results

* `DefectTQFT.FRS.exists_squashProfile_linear`: profiles exist, affine on `[0, 1]`.
* `DefectTQFT.FRS.IsSquashProfile.continuousOn_squashHeight`: continuity up to the equator.
* `DefectTQFT.FRS.IsSquashProfile.isLocalDiffeomorphAt_ballSquash`: smoothness off the equator.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The function `S` is smooth and increasing, the identity from `-1` to `-c`, affine near `1` and
`0` there. -/
structure IsSquashProfile (c : ℝ) (S : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ S
  deriv_pos : ∀ s, 0 < deriv S s
  width : c ∈ Ioo (0 : ℝ) 1
  eq_self : ∀ s ∈ Icc (-1) (-c), S s = s
  affine : ∃ lam > (0 : ℝ), ∀ᶠ s in 𝓝 1, S s = lam * (s - 1)

/-- Profiles exist that are affine on `[0, 1]`, of slope `3 c / 4`. -/
theorem exists_squashProfile_linear {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ S, IsSquashProfile c S ∧ ∀ s ∈ Icc (0 : ℝ) 1, S s = 3 * c / 4 * (s - 1) := by
  set lam : ℝ := 3 * c / 4 with hlam
  have hpos : 0 < lam := by linarith [hc.1]
  obtain ⟨S, hS, hS', hl, hr⟩ := Real.exists_increasing_join (f := id)
    (g := fun s => lam * (s - 1)) (p := -3) (q := 0) (p' := -1) (q' := 4) (a₀ := -1) (a := -c)
    (b := 0) (b₀ := 2) contDiff_id.contDiffOn (fun t _ => by rw [deriv_id]; exact one_pos)
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn
    (fun t _ => by
      rw [(show HasDerivAt (fun s => lam * (s - 1)) (lam * 1) t from
        ((hasDerivAt_id t).sub_const 1).const_mul lam).deriv, mul_one]
      exact hpos)
    (by norm_num) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1]) (by norm_num)
    (by norm_num) (by norm_num)
    (by show -c < lam * (0 - 1); linarith [hc.1])
  refine ⟨S, ⟨hS, hS', hc, hl, lam, hpos, ?_⟩, fun s hs => hr s ⟨hs.1, by linarith [hs.2]⟩⟩
  filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)]
    with s hs using hr s hs

namespace IsSquashProfile

variable {c : ℝ} {S : ℝ → ℝ} (hS : IsSquashProfile c S)

include hS

/-- Profiles increase. -/
theorem strictMono : StrictMono S :=
  strictMono_of_deriv_pos hS.deriv_pos

/-- They fix the bottom. -/
theorem apply_neg_one : S (-1) = -1 :=
  hS.eq_self _ ⟨le_rfl, by linarith [hS.width.2]⟩

/-- They send the top to the middle. -/
theorem apply_one : S 1 = 0 := by
  obtain ⟨lam, -, h⟩ := hS.affine
  rw [h.self_of_nhds, sub_self, mul_zero]

/-- They carry the line onto its lower half. -/
theorem image_Icc : S '' Icc (-1) 1 = Icc (-1) 0 := by
  have h := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    hS.contDiff.continuous.continuousOn
  rw [hS.apply_neg_one, hS.apply_one] at h
  refine Subset.antisymm ?_ h
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨hS.apply_neg_one.ge.trans (hS.strictMono.monotone hs.1),
    (hS.strictMono.monotone hs.2).trans hS.apply_one.le⟩

/-- They are bounded by `1` on the line. -/
theorem abs_le_one {s : ℝ} (hs : |s| ≤ 1) : |S s| ≤ 1 := by
  have h : S s ∈ Icc (-1 : ℝ) 0 := hS.image_Icc ▸ mem_image_of_mem S (abs_le.1 hs)
  exact abs_le.2 ⟨h.1, h.2.trans zero_le_one⟩

end IsSquashProfile

/-- Half the length of the vertical line over `(x, y)`. -/
def chordRadius (x y : ℝ) : ℝ :=
  Real.sqrt (1 - x ^ 2 - y ^ 2)

/-- The new height of the point `(x, y, z)` squashed from the side `b`. -/
def squashHeight (S : ℝ → ℝ) (b : Bool) (x y z : ℝ) : ℝ :=
  side b * (chordRadius x y * S (side b * z / chordRadius x y))

/-- The new height under a profile that is affine on `[0, 1]`: above the chord the distance to
the end of the line is scaled. -/
theorem squashHeight_of_linear {S : ℝ → ℝ} {lam : ℝ}
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, S s = lam * (s - 1)) (b : Bool) {x y ζ : ℝ}
    (hζ : ζ ∈ Icc 0 (chordRadius x y)) :
    squashHeight S b x y (side b * ζ) = side b * (lam * (ζ - chordRadius x y)) := by
  have hs : side b * side b = 1 := by cases b <;> simp [side]
  rw [squashHeight, ← mul_assoc (side b) (side b) ζ, hs, one_mul]
  rcases eq_or_lt_of_le (hζ.1.trans hζ.2) with h0 | h0
  · rw [← h0] at hζ ⊢
    rw [le_antisymm hζ.2 hζ.1]
    simp
  · rw [hS _ ⟨div_nonneg hζ.1 h0.le, (div_le_one h0).2 hζ.2⟩]
    field_simp

/-- The squashing of the ball from the side `b`. -/
def ballSquash (S : ℝ → ℝ) (b : Bool) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1, q.2.1, squashHeight S b q.1 q.2.1 q.2.2)

/-- A side is `±1`. -/
theorem side_eq (b : Bool) : side b = 1 ∨ side b = -1 := by
  cases b <;> simp [side]

/-- Points of the ball lie on their lines. -/
theorem abs_le_chordRadius {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    |z| ≤ chordRadius x y := by
  rw [chordRadius, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The parameter of a point on its line. -/
theorem abs_div_chordRadius_le {b : Bool} {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    |side b * z / chordRadius x y| ≤ 1 := by
  have hs : |side b| = 1 := by rcases side_eq b with e | e <;> simp [e]
  rw [abs_div, abs_mul, hs, one_mul,
    abs_of_nonneg (show 0 ≤ chordRadius x y from Real.sqrt_nonneg _)]
  exact div_le_one_of_le₀ (abs_le_chordRadius h) (Real.sqrt_nonneg _)

namespace IsSquashProfile

variable {c : ℝ} {S : ℝ → ℝ} (hS : IsSquashProfile c S)

include hS

/-- Squashed points are in the ball. -/
theorem sq_squashHeight_le (b : Bool) {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    x ^ 2 + y ^ 2 + squashHeight S b x y z ^ 2 ≤ 1 := by
  have h1 : |squashHeight S b x y z| ≤ chordRadius x y := by
    have hs : |side b| = 1 := by rcases side_eq b with e | e <;> simp [e]
    rw [squashHeight, abs_mul, abs_mul, hs, one_mul,
      abs_of_nonneg (show 0 ≤ chordRadius x y from Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hS.abs_le_one (abs_div_chordRadius_le h))
  have h2 : squashHeight S b x y z ^ 2 ≤ chordRadius x y ^ 2 :=
    sq_le_sq.2 (h1.trans (le_abs_self _))
  rw [chordRadius, Real.sq_sqrt (by nlinarith [sq_nonneg z])] at h2
  linarith

/-- Squashed points are on the other side of the equator. -/
theorem side_mul_squashHeight_le (b : Bool) {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    side b * squashHeight S b x y z ≤ 0 := by
  have hs : side b * side b = 1 := by rcases side_eq b with e | e <;> simp [e]
  rw [squashHeight, ← mul_assoc, hs, one_mul]
  have h1 : S (side b * z / chordRadius x y) ∈ Icc (-1 : ℝ) 0 :=
    hS.image_Icc ▸ mem_image_of_mem S (abs_le.1 (abs_div_chordRadius_le h))
  exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h1.2

/-- Points below the width stay. -/
theorem squashHeight_eq_self (b : Bool) {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1)
    (hz : side b * z ≤ -c) : squashHeight S b x y z = z := by
  have hs : side b * side b = 1 := by rcases side_eq b with e | e <;> simp [e]
  have hr : chordRadius x y ≤ 1 := by
    rw [chordRadius, Real.sqrt_le_one]
    nlinarith [sq_nonneg x, sq_nonneg y]
  have hz' : c ≤ |z| := by
    rcases side_eq b with e | e <;> rw [e] at hz <;>
      linarith [neg_abs_le z, le_abs_self z]
  have hpos : 0 < chordRadius x y := hS.width.1.trans_le (hz'.trans (abs_le_chordRadius h))
  have hlow : side b * z / chordRadius x y ≤ -c := by
    rw [div_le_iff₀ hpos]
    nlinarith [hS.width.1]
  rw [squashHeight, hS.eq_self _ ⟨(abs_le.1 (abs_div_chordRadius_le h)).1, hlow⟩,
    mul_div_cancel₀ _ hpos.ne', ← mul_assoc, hs, one_mul]

/-- The top goes to the equatorial disc. -/
theorem squashHeight_top (b : Bool) {x y z : ℝ} (hz : side b * z = chordRadius x y) :
    squashHeight S b x y z = 0 := by
  rcases eq_or_ne (chordRadius x y) 0 with h | h
  · rw [squashHeight, h, zero_mul, mul_zero]
  · rw [squashHeight, hz, div_self h, hS.apply_one, mul_zero, mul_zero]

/-- Only the top goes to the equatorial disc. -/
theorem side_mul_eq_chordRadius (b : Bool) {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1)
    (hz : squashHeight S b x y z = 0) : side b * z = chordRadius x y := by
  rcases eq_or_ne (chordRadius x y) 0 with h0 | h0
  · have := abs_le_chordRadius h
    rw [h0] at this ⊢
    rw [abs_nonpos_iff.1 this, mul_zero]
  · have hs : side b ≠ 0 := by rcases side_eq b with e | e <;> simp [e]
    have h1 := (mul_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left hs)).resolve_left h0
    have h2 := hS.strictMono.injective (h1.trans hS.apply_one.symm)
    rwa [div_eq_one_iff_eq h0] at h2

/-- Squashing is injective on each line. -/
theorem squashHeight_injOn (b : Bool) {x y z z' : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1)
    (h' : x ^ 2 + y ^ 2 + z' ^ 2 ≤ 1) (e : squashHeight S b x y z = squashHeight S b x y z') :
    z = z' := by
  have hs : side b ≠ 0 := by rcases side_eq b with e | e <;> simp [e]
  rcases eq_or_ne (chordRadius x y) 0 with h0 | h0
  · have h1 := abs_le_chordRadius h
    have h2 := abs_le_chordRadius h'
    rw [h0] at h1 h2
    rw [abs_nonpos_iff.1 h1, abs_nonpos_iff.1 h2]
  · have h1 := hS.strictMono.injective (mul_left_cancel₀ h0 (mul_left_cancel₀ hs e))
    exact mul_left_cancel₀ hs ((div_left_inj' h0).1 h1)

/-- Each point of the other side is squashed from the line through it. -/
theorem exists_squashHeight_eq (b : Bool) {x y w : ℝ} (h : x ^ 2 + y ^ 2 + w ^ 2 ≤ 1)
    (hw : side b * w ≤ 0) :
    ∃ z, x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 ∧ squashHeight S b x y z = w := by
  have hs : side b * side b = 1 := by rcases side_eq b with e | e <;> simp [e]
  rcases eq_or_ne (chordRadius x y) 0 with h0 | h0
  · refine ⟨w, h, ?_⟩
    have h1 := abs_le_chordRadius h
    rw [h0] at h1
    rw [squashHeight, h0, zero_mul, mul_zero, abs_nonpos_iff.1 h1]
  · have hpos : 0 < chordRadius x y :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    obtain ⟨s, hs1, hs2⟩ : side b * w / chordRadius x y ∈ S '' Icc (-1) 1 :=
      hS.image_Icc.symm ▸ ⟨(abs_le.1 (abs_div_chordRadius_le h)).1,
        div_nonpos_of_nonpos_of_nonneg hw hpos.le⟩
    refine ⟨side b * (chordRadius x y * s), ?_, ?_⟩
    · have h1 : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 hs1)
      have h2 : chordRadius x y ^ 2 = 1 - x ^ 2 - y ^ 2 :=
        Real.sq_sqrt (by nlinarith [sq_nonneg w])
      rw [mul_pow, pow_two (side b), hs, one_mul, mul_pow, h2]
      nlinarith [sq_nonneg (chordRadius x y)]
    · rw [squashHeight, ← mul_assoc (side b) (side b), hs, one_mul,
        mul_div_cancel_left₀ _ h0, hs2, mul_div_cancel₀ _ h0, ← mul_assoc, hs, one_mul]

/-- Squashing is continuous on the ball. -/
theorem continuousOn_squashHeight (b : Bool) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => squashHeight S b p.1 p.2.1 p.2.2)
      {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} := by
  have hr : Continuous fun p : ℝ × ℝ × ℝ => chordRadius p.1 p.2.1 := by
    unfold chordRadius; fun_prop
  intro p hp
  rcases eq_or_ne (chordRadius p.1 p.2.1) 0 with h0 | h0
  · have hval : squashHeight S b p.1 p.2.1 p.2.2 = 0 := by
      rw [squashHeight, h0, zero_mul, mul_zero]
    rw [ContinuousWithinAt, hval]
    refine squeeze_zero_norm' ?_ ((hr.tendsto' p 0 h0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hs : |side b| = 1 := by rcases side_eq b with e | e <;> simp [e]
    rw [Real.norm_eq_abs, squashHeight, abs_mul, abs_mul, hs, one_mul,
      abs_of_nonneg (show 0 ≤ chordRadius q.1 q.2.1 from Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (hS.abs_le_one (abs_div_chordRadius_le hq))
  · exact (continuousAt_const.mul (hr.continuousAt.mul (hS.contDiff.continuous.continuousAt.comp
      ((continuous_const.mul continuous_snd.snd).continuousAt.div hr.continuousAt h0)
      ))).continuousWithinAt

omit hS in
/-- The radius is smooth off the equator. -/
theorem contDiffAt_chordRadius {p : ℝ × ℝ × ℝ} (h : p.1 ^ 2 + p.2.1 ^ 2 < 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => chordRadius q.1 q.2.1) p :=
  (show ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => 1 - q.1 ^ 2 - q.2.1 ^ 2) p by fun_prop).sqrt
    (by linarith)

/-- Squashing is smooth off the equator. -/
theorem contDiffAt_squashHeight (b : Bool) {p : ℝ × ℝ × ℝ} (h : p.1 ^ 2 + p.2.1 ^ 2 < 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => squashHeight S b q.1 q.2.1 q.2.2) p := by
  have hr := contDiffAt_chordRadius h
  exact contDiffAt_const.mul (hr.mul (hS.contDiff.contDiffAt.comp p
    ((contDiffAt_const.mul contDiffAt_snd.snd).div hr
      (Real.sqrt_pos.2 (show 0 < 1 - p.1 ^ 2 - p.2.1 ^ 2 by linarith)).ne')))

/-- Off the equator squashing increases along the lines. -/
theorem hasDerivAt_squashHeight (b : Bool) {x y : ℝ} (h : x ^ 2 + y ^ 2 < 1) (z : ℝ) :
    ∃ d > (0 : ℝ), HasDerivAt (squashHeight S b x y) d z := by
  have hr : 0 < chordRadius x y := Real.sqrt_pos.2 (by linarith)
  have hs : side b * side b = 1 := by rcases side_eq b with e | e <;> simp [e]
  refine ⟨_, hS.deriv_pos (side b * z / chordRadius x y), ?_⟩
  have h1 := ((((hS.contDiff.differentiable (by simp)) _).hasDerivAt.comp z
    (((hasDerivAt_id z).const_mul (side b)).div_const (chordRadius x y))).const_mul
      (chordRadius x y)).const_mul (side b)
  refine h1.congr_deriv ?_
  simp only [id_eq]
  field_simp
  linear_combination (deriv S (side b * z / chordRadius x y)) * hs

/-- Squashed points of the open ball are in it. -/
theorem sq_squashHeight_lt (b : Bool) {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 < 1) :
    x ^ 2 + y ^ 2 + squashHeight S b x y z ^ 2 < 1 ∧ side b * squashHeight S b x y z < 0 := by
  have hpos : 0 < chordRadius x y := Real.sqrt_pos.2 (by linarith [sq_nonneg z])
  have hs : side b * side b = 1 := by rcases side_eq b with e | e <;> simp [e]
  have hab : |side b| = 1 := by rcases side_eq b with e | e <;> simp [e]
  have hzlt : |z| < chordRadius x y := by
    rw [chordRadius, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith)
  have hlt : |side b * z / chordRadius x y| < 1 := by
    rw [abs_div, abs_mul, hab, one_mul, abs_of_pos hpos]
    exact (div_lt_one hpos).2 hzlt
  have h1 := hS.strictMono (abs_lt.1 hlt).1
  have h2 := hS.strictMono (abs_lt.1 hlt).2
  rw [hS.apply_neg_one] at h1
  rw [hS.apply_one] at h2
  refine ⟨?_, ?_⟩
  · have h3 : |squashHeight S b x y z| < chordRadius x y := by
      rw [squashHeight, abs_mul, abs_mul, hab, one_mul, abs_of_pos hpos]
      exact mul_lt_of_lt_one_right hpos (abs_lt.2 ⟨h1, by linarith⟩)
    have h4 : squashHeight S b x y z ^ 2 < chordRadius x y ^ 2 :=
      sq_lt_sq.2 (h3.trans_le (le_abs_self _))
    rw [chordRadius, Real.sq_sqrt (by nlinarith [sq_nonneg z])] at h4
    linarith
  · rw [squashHeight, ← mul_assoc, hs, one_mul]
    exact mul_neg_of_pos_of_neg hpos h2

/-- **Off the equator squashing is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_ballSquash (b : Bool) {q : ℝ × ℝ × ℝ}
    (hq : q.1 ^ 2 + q.2.1 ^ 2 < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ballSquash S b) q := by
  set F : ℝ × ℝ × ℝ → ℝ := fun p => squashHeight S b p.1 p.2.1 p.2.2
  have ho : IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ((ho.eventually_mem hq).mono fun p hp =>
      (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
        (hS.contDiffAt_squashHeight b hp))).contMDiffAt) ?_
  have hF : HasFDerivAt F (fderiv ℝ F q) q :=
    ((hS.contDiffAt_squashHeight b hq).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨d, hd, hline⟩ := hS.hasDerivAt_squashHeight b hq q.2.2
  have hl : HasDerivAt (fun z : ℝ => (q.1, q.2.1, z)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) q.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hdz : fderiv ℝ F q (0, 0, 1) = d :=
    (show HasDerivAt (F ∘ fun z : ℝ => (q.1, q.2.1, z)) (fderiv ℝ F q (0, 0, 1)) q.2.2 from
      hF.comp_hasDerivAt_of_eq q.2.2 hl rfl).unique hline
  have hD : HasFDerivAt (ballSquash S b) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (fderiv ℝ F q))) q :=
    hasFDerivAt_fst.prodMk
      ((hasFDerivAt_fst.comp (f := Prod.snd) q hasFDerivAt_snd).prodMk hF)
  rw [mfderiv_eq_fderiv, hD.fderiv]
  suffices h : Function.Injective _ from
    ⟨h, LinearMap.surjective_of_injective
      (f := (_ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).toLinearMap) h⟩
  refine (injective_iff_map_eq_zero _).2 fun ⟨u, v, w⟩ he => ?_
  obtain ⟨rfl, he⟩ := Prod.mk.inj he
  obtain ⟨rfl, he⟩ := Prod.mk.inj he
  have e : ((0 : ℝ), (0 : ℝ), w) = w • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
  have he' : w * d = 0 := by
    rw [← hdz, ← smul_eq_mul]
    exact ((congrArg (fderiv ℝ F q) e).trans (map_smul _ _ _)).symm.trans he
  rw [(mul_eq_zero.1 he').resolve_right hd.ne']
  rfl

end IsSquashProfile

end DefectTQFT.FRS

end
