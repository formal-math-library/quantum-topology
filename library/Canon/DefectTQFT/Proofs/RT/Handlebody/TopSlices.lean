/-
The slices of the handlebody across the upper side of a hole.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapSlices

/-!
# The slices across the upper side of a hole

The region over the middle of a hole, between the hole and the rim, is read as slices of constant
abscissa about the curve on which the loop over the hole runs near its top.

## Main definitions

* `DefectTQFT.HandlebodyModel.topSlices`: the slices.
* `DefectTQFT.HandlebodyModel.topAngle`: the angle of the turn in them.
-/

open scoped ContDiff Topology
open Set Filter
open Canon.HandlebodyProfile (factor profile edge rounded)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ}

/-- The ordinate of the loop near its top is near the top. -/
theorem topOrdinate_mem {j : ℕ} {x : ℝ} (h : |x - holeMiddle j| < 2 / 5) :
    topOrdinate j x ∈ Icc (197 / 100 : ℝ) (214 / 100) := by
  have hs : (x - holeMiddle j) ^ 2 < (2 / 5) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
  set r := 1 - ((x - holeMiddle j) / (29 / 20)) ^ 2 with hr
  have h1 : r ≤ 1 := sub_le_self _ (sq_nonneg _)
  have h2 : (96 / 100 : ℝ) ^ 2 ≤ r := by
    have e : ((x - holeMiddle j) / (29 / 20)) ^ 2 = (x - holeMiddle j) ^ 2 * (400 / 841) := by
      ring
    rw [hr, e]
    linarith
  have h3 : 96 / 100 ≤ √r := Real.le_sqrt_of_sq_le h2
  have h4 : √r ≤ 1 := Real.sqrt_le_one.2 h1
  rw [topOrdinate, ← hr]
  constructor <;> linarith

theorem continuous_topOrdinate (j : ℕ) : Continuous (topOrdinate j) := by
  unfold topOrdinate
  fun_prop

theorem contDiffAt_topOrdinate {j : ℕ} {x : ℝ} (h : |x - holeMiddle j| < 1 / 2) :
    ContDiffAt ℝ ∞ (topOrdinate j) x := by
  have hpos : 0 < 1 - ((x - holeMiddle j) / (29 / 20)) ^ 2 := by
    rw [div_pow, sub_pos, div_lt_one (by norm_num), ← sq_abs]
    nlinarith [abs_nonneg (x - holeMiddle j)]
  have hi : ContDiff ℝ ∞ fun x : ℝ => 1 - ((x - holeMiddle j) / (29 / 20)) ^ 2 :=
    contDiff_const.sub (((contDiff_id.sub contDiff_const).div_const _).pow 2)
  exact contDiffAt_const.add (contDiffAt_const.mul (hi.contDiffAt.sqrt hpos.ne'))

/-- A point of space over a slice point above the hole `j`. -/
def topPlace (j : ℕ) (p : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  (p.1, topOrdinate j p.1 + p.2.re, p.2.im / turnRatio)

/-- The slice coordinates above the hole `j`. -/
def topCoord (j : ℕ) (q : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  (q.1, ⟨q.2.1 - topOrdinate j q.1, turnRatio * q.2.2⟩)

/-- The part of space between the axis and beyond the rim, over the middle of the hole `j`. -/
def topDomain (g j : ℕ) : Set (ℝ × ℂ) :=
  {p | |p.1 - holeMiddle j| < 2 / 5 ∧
    topOrdinate j p.1 + p.2.re ∈ Ioo (0 : ℝ) (3 * ((g : ℝ) + 1) + 3) ∧ |p.2.im| < 1}

theorem topPlace_topCoord (j : ℕ) (q : ℝ × ℝ × ℝ) : topPlace j (topCoord j q) = q := by
  simp [topPlace, topCoord, turnRatio_pos.ne']

theorem topCoord_topPlace (j : ℕ) (p : ℝ × ℂ) : topCoord j (topPlace j p) = p := by
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;>
    simp [topPlace, topCoord, mul_div_cancel₀ _ turnRatio_pos.ne']

theorem contDiffAt_topPlace {j : ℕ} {p : ℝ × ℂ} (h : |p.1 - holeMiddle j| < 1 / 2) :
    ContDiffAt ℝ ∞ (topPlace j) p :=
  contDiffAt_fst.prodMk
    ((((contDiffAt_topOrdinate h).comp p contDiffAt_fst).add
      (Complex.reCLM.contDiff.contDiffAt.comp p contDiffAt_snd)).prodMk
      ((Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_snd).div_const _))

theorem contDiffAt_topCoord {j : ℕ} {q : ℝ × ℝ × ℝ} (h : |q.1 - holeMiddle j| < 1 / 2) :
    ContDiffAt ℝ ∞ (topCoord j) q := by
  have e : topCoord j = fun q => (q.1,
      ((q.2.1 - topOrdinate j q.1 : ℝ) : ℂ) + ((turnRatio * q.2.2 : ℝ) : ℂ) * Complex.I) :=
    funext fun q => Prod.ext rfl (by simp [topCoord, Complex.ext_iff])
  rw [e]
  exact contDiffAt_fst.prodMk
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp q
      ((contDiff_fst.comp contDiff_snd).contDiffAt.sub
        ((contDiffAt_topOrdinate h).comp q contDiffAt_fst))).add
      ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).mul contDiff_const).contDiffAt)

/-- The rates of the factors along a ray of a slice. -/
def topRate (g j : ℕ) (p : ℝ × ℂ) : Option (Fin (g + 1)) → ℝ
  | none => -(2 * (topOrdinate j p.1 + p.2.re) * p.2.re)
  | some _ => 2 * (topOrdinate j p.1 + p.2.re) * p.2.re

theorem hasDerivAt_factor_topPlace (g j : ℕ) (p : ℝ × ℂ) (k : Option (Fin (g + 1))) :
    HasDerivAt (fun s : ℝ => factor (g + 1) k (Skein.ofCoords3 (topPlace j (p.1, s • p.2))))
      (topRate g j p k) 1 := by
  have hy : HasDerivAt (fun s : ℝ => topOrdinate j p.1 + s * p.2.re) p.2.re 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).mul_const p.2.re).const_add (topOrdinate j p.1)
  cases k with
  | none =>
    have h := ((hy.pow 2).const_add (p.1 ^ 2)).const_sub ((3 * ((g : ℝ) + 1) + 2) ^ 2)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [topRate]
    · simp [factor, topPlace, Skein.ofCoords3_apply, Complex.real_smul]
  | some i =>
    have h := ((hy.pow 2).const_add ((p.1 - 3 * (((i : ℕ) : ℝ) + 1)) ^ 2)).sub_const 1
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [topRate]
    · simp [factor, topPlace, Skein.ofCoords3_apply, Complex.real_smul]

/-- Only the hole below and the rim are near, and their factors fall along the rays. -/
theorem topRate_neg (j : Fin (g + 1)) {p : ℝ × ℂ} (hp : p ∈ topDomain g j)
    (k : Option (Fin (g + 1)))
    (hk : factor (g + 1) k (Skein.ofCoords3 (topPlace j p)) < 1 / 2) : topRate g j p k < 0 := by
  obtain ⟨ht, ⟨hy, -⟩, -⟩ := hp
  obtain ⟨hκ, hκ'⟩ := topOrdinate_mem ht
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  simp only [holeMiddle] at ht1 ht2
  have hj : ((j : ℕ) : ℝ) + 1 ≤ g + 1 := by exact_mod_cast j.2
  cases k with
  | none =>
    simp [factor, topPlace, Skein.ofCoords3_apply] at hk
    have : 0 < p.2.re := by
      by_contra hn
      nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    simp [topRate]
    positivity
  | some i =>
    simp [factor, topPlace, Skein.ofCoords3_apply] at hk
    have : p.2.re < 0 := by
      by_contra hn
      nlinarith [sq_nonneg (p.1 - 3 * (((i : ℕ) : ℝ) + 1))]
    simp [topRate]
    nlinarith

/-- Near the curve the profile is flat. -/
theorem half_lt_factor_topPlace (j : Fin (g + 1)) {p : ℝ × ℂ}
    (ht : |p.1 - holeMiddle j| < 2 / 5) (hr : |p.2.re| < 1 / 4) (k : Option (Fin (g + 1))) :
    1 / 2 < factor (g + 1) k (Skein.ofCoords3 (topPlace j p)) := by
  obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
  obtain ⟨hκ, hκ'⟩ := topOrdinate_mem ht
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  simp only [holeMiddle] at ht1 ht2
  have hj : ((j : ℕ) : ℝ) + 1 ≤ g + 1 := by exact_mod_cast j.2
  cases k with
  | none =>
    simp [factor, topPlace, Skein.ofCoords3_apply]
    nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  | some i =>
    simp [factor, topPlace, Skein.ofCoords3_apply]
    nlinarith [sq_nonneg (p.1 - 3 * (((i : ℕ) : ℝ) + 1))]

/-- The rate of the rounded profile along a ray of a slice. -/
theorem fderiv_rounded_topPlace (g j : ℕ) {p : ℝ × ℂ} (hp : |p.1 - holeMiddle j| < 1 / 2) :
    fderiv ℝ (fun p => rounded (g + 1) (Skein.ofCoords3 (topPlace j p))) p (0, p.2) =
      (∑ k, deriv Canon.HandlebodyProfile.bump
        (1 - 2 * factor (g + 1) k (Skein.ofCoords3 (topPlace j p))) * (2 * topRate g j p k)) -
        2 * (p.2.im / turnRatio) ^ 2 := by
  have hγ : HasDerivAt (fun s : ℝ => ((p.1, s • p.2) : ℝ × ℂ)) ((0 : ℝ), p.2) 1 := by
    have h := (hasDerivAt_const (1 : ℝ) p.1).prodMk ((hasDerivAt_id (1 : ℝ)).smul_const p.2)
    simp only [one_smul, id] at h
    exact h
  have h2 : HasDerivAt (fun s : ℝ => (s * (p.2.im / turnRatio)) ^ 2)
      (2 * (p.2.im / turnRatio) ^ 2) 1 := by
    refine (((hasDerivAt_id (1 : ℝ)).mul_const (p.2.im / turnRatio)).pow 2).congr_deriv ?_
    simp; ring
  have h1 := (hasDerivAt_profile_comp
    (γ := fun s : ℝ => Skein.ofCoords3 (topPlace j (p.1, s • p.2)))
    (hasDerivAt_factor_topPlace g j p)).sub h2
  simp only [one_smul] at h1
  have hd : DifferentiableAt ℝ (fun p => rounded (g + 1) (Skein.ofCoords3 (topPlace j p)))
      (p.1, (1 : ℝ) • p.2) := by
    rw [one_smul]
    exact (((Canon.HandlebodyProfile.contDiff_rounded (g + 1)).comp
      Skein.ofCoords3.contDiff).contDiffAt.comp p (contDiffAt_topPlace hp)).differentiableAt
        (by simp)
  have h3 := hd.hasFDerivAt.comp_hasDerivAt 1 hγ
  simp only [one_smul, Prod.mk.eta] at h3
  refine h3.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  simp [rounded, topPlace, Skein.ofCoords3_apply, Complex.real_smul, mul_div_assoc]

/-- The coefficient of the squared radius near the curve. -/
def topCoeff (g : ℕ) : ℝ :=
  edge / (4 * ((3 * ((g : ℝ) + 1) + 3) ^ 2 + 1))

/-- The slices above the hole `j`, with the rounded profile. -/
def topField (g : ℕ) (j : Fin (g + 1)) : SliceField where
  domain := topDomain g j
  field p := rounded (g + 1) (Skein.ofCoords3 (topPlace j p))
  edge := edge
  top := 3 / 4 * edge
  low := (Canon.StandardCollar.level (g + 1) / 2 + 3 / 4 * edge) / 2
  coeff := topCoeff g
  isOpen_domain := by
    have hy : Continuous fun p : ℝ × ℂ => topOrdinate j p.1 + p.2.re :=
      ((continuous_topOrdinate j).comp continuous_fst).add
        (Complex.continuous_re.comp continuous_snd)
    exact (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℂ => |p.1 - holeMiddle j|)
      continuous_const).inter ((isOpen_Ioo.preimage hy).inter
        (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℂ => |p.2.im|) continuous_const))
  contDiffOn_field p hp :=
    (((Canon.HandlebodyProfile.contDiff_rounded (g + 1)).comp
      Skein.ofCoords3.contDiff).contDiffAt.comp p
        (contDiffAt_topPlace (hp.1.trans (by norm_num)))).contDiffWithinAt
  star t z hp s hs := by
    obtain ⟨ht, ⟨hy1, hy2⟩, hi⟩ := hp
    obtain ⟨hκ, hκ'⟩ := topOrdinate_mem ht
    dsimp only at hκ hκ' hy1 hy2 hi ⊢
    refine ⟨ht, ⟨?_, ?_⟩, lt_of_le_of_lt ?_ hi⟩ <;> simp [Complex.real_smul, abs_mul]
    · rcases eq_or_lt_of_le hs.1 with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h hy1,
          mul_nonneg (sub_nonneg.2 hs.2) (show (0 : ℝ) ≤ 197 / 100 by norm_num)]
    · nlinarith [hs.1, hs.2, Nat.cast_nonneg (α := ℝ) g]
    · exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg hs.1]; exact hs.2)
  radial_nonpos p hp := by
    rw [fderiv_rounded_topPlace g j (hp.1.trans (by norm_num))]
    have := profile_rate_nonpos (n := g + 1) (q := Skein.ofCoords3 (topPlace j p))
      (d := topRate g j p) fun k hk => (topRate_neg j hp k hk).le
    nlinarith [sq_nonneg (p.2.im / turnRatio)]
  radial_neg p hp hlt := by
    rw [fderiv_rounded_topPlace g j (hp.1.trans (by norm_num))]
    have h0 := profile_rate_nonpos (n := g + 1) (q := Skein.ofCoords3 (topPlace j p))
      (d := topRate g j p) fun k hk => (topRate_neg j hp k hk).le
    rcases eq_or_ne (p.2.im / turnRatio) 0 with h | h
    · have h1 := profile_rate_neg (n := g + 1) (q := Skein.ofCoords3 (topPlace j p))
        (d := topRate g j p) (topRate_neg j hp) (by
          have e : Skein.ofCoords3 (topPlace j p) 2 = 0 := by
            simp [topPlace, Skein.ofCoords3_apply, h]
          rw [rounded, e] at hlt
          linarith [Canon.HandlebodyProfile.edge_pos])
      rw [h]
      linarith
    · have : 0 < (p.2.im / turnRatio) ^ 2 := by positivity
      linarith
  low_lt_top := by
    linarith [middle_le_half_edge g, Canon.HandlebodyProfile.edge_pos]
  top_lt_edge := by linarith [Canon.HandlebodyProfile.edge_pos]
  top_lt_axis t ht := by
    have h := Canon.HandlebodyProfile.profile_eq_edge fun k =>
      (half_lt_factor_topPlace j (p := (t, 0)) ht.1 (by simp) k).le
    simp [rounded, topPlace, Skein.ofCoords3_apply] at h ⊢
    linarith [Canon.HandlebodyProfile.edge_pos]
  coeff_pos := div_pos Canon.HandlebodyProfile.edge_pos (by positivity)
  coeff_le p hp := by
    obtain ⟨ht, ⟨hy1, hy2⟩, hi⟩ := hp
    obtain ⟨hκ, hκ'⟩ := topOrdinate_mem ht
    have hn : Complex.normSq p.2 ≤ (3 * ((g : ℝ) + 1) + 3) ^ 2 + 1 := by
      rw [Complex.normSq_apply]
      nlinarith [abs_lt.1 hi, Nat.cast_nonneg (α := ℝ) g]
    have hE := Canon.HandlebodyProfile.edge_pos
    rw [topCoeff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn hE.le]

/-- The squared radius of the boundary circles above a hole. -/
def topRimSq (g : ℕ) : ℝ :=
  (edge - Canon.StandardCollar.level (g + 1) / 2) / topCoeff g

/-- The round coordinates turned. -/
def topDiscs (g j : ℕ) : Set (ℝ × ℂ) :=
  Icc (holeMiddle j - 3 / 10) (holeMiddle j + 3 / 10) ×ˢ {w : ℂ | Complex.normSq w ≤ topRimSq g}

/-- Near the curve the round coordinates are the slice coordinates. -/
theorem top_le_topField (j : Fin (g + 1)) {p : ℝ × ℂ} (ht : |p.1 - holeMiddle j| < 2 / 5)
    (hn : Complex.normSq p.2 < (1 / 5) ^ 2) :
    p ∈ (topField g j).domain ∧ (topField g j).top ≤ (topField g j).field p := by
  rw [Complex.normSq_apply] at hn
  have hr : |p.2.re| < 1 / 4 := abs_lt.2 (by constructor <;> nlinarith [mul_self_nonneg p.2.im])
  have hi : |p.2.im| < 1 := abs_lt.2 (by constructor <;> nlinarith [mul_self_nonneg p.2.re])
  obtain ⟨hκ, hκ'⟩ := topOrdinate_mem ht
  refine ⟨⟨ht, ⟨by linarith [(abs_lt.1 hr).1],
    by linarith [(abs_lt.1 hr).2, Nat.cast_nonneg (α := ℝ) g]⟩, hi⟩, ?_⟩
  have hp : profile (g + 1) (Skein.ofCoords3 (topPlace j p)) = edge :=
    Canon.HandlebodyProfile.profile_eq_edge fun k => (half_lt_factor_topPlace j ht hr k).le
  show 3 / 4 * edge ≤ rounded (g + 1) (Skein.ofCoords3 (topPlace j p))
  rw [rounded, hp]
  have e : Skein.ofCoords3 (topPlace j p) 2 = p.2.im / turnRatio := by
    simp [topPlace, Skein.ofCoords3_apply]
  rw [e, sq_div_turnRatio]
  have h4 : 4 * p.2.im ^ 2 ≤ 1 / 4 := by nlinarith [mul_self_nonneg p.2.re]
  nlinarith [mul_le_mul_of_nonneg_left h4 Canon.HandlebodyProfile.edge_pos.le]

/-- Every ray gets out of the rounded handlebody. -/
theorem topField_ray (j : Fin (g + 1)) {t : ℝ} (ht : |t - holeMiddle j| < 2 / 5) {u : ℂ}
    (hu : u ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ (t, s • u) ∈ (topField g j).domain ∧
      (topField g j).field (t, s • u) ≤ 0 := by
  obtain ⟨hκ, hκ'⟩ := topOrdinate_mem ht
  set κ := topOrdinate j t with hκdef
  set R := 3 * ((g : ℝ) + 1) + 2 with hR
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hA : 0 < R - κ := by linarith
  have hB : 0 < κ - 1 / 2 := by linarith
  set M := max (|u.im| / (9 / 10)) (max (u.re / (R - κ)) (-u.re / (κ - 1 / 2))) with hMdef
  have hM : 0 < M := by
    rcases lt_trichotomy u.re 0 with h | h | h
    · exact lt_max_of_lt_right (lt_max_of_lt_right (div_pos (by linarith) hB))
    · have : u.im ≠ 0 := fun h' => hu (Complex.ext h h')
      exact lt_max_of_lt_left (by positivity)
    · exact lt_max_of_lt_right (lt_max_of_lt_left (div_pos h hA))
  have hM1 : |u.im| ≤ 9 / 10 * M := by
    rw [← div_le_iff₀' (by norm_num)]; exact le_max_left _ _
  have hM2 : u.re ≤ (R - κ) * M := by
    rw [← div_le_iff₀' hA]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hM3 : -u.re ≤ (κ - 1 / 2) * M := by
    rw [← div_le_iff₀' hB]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have ere : (M⁻¹ • u).re = u.re / M := by
    rw [Complex.smul_re, smul_eq_mul, div_eq_inv_mul]
  have eim : (M⁻¹ • u).im = u.im / M := by
    rw [Complex.smul_im, smul_eq_mul, div_eq_inv_mul]
  refine ⟨M⁻¹, inv_pos.2 hM, ⟨ht, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · dsimp only
    have : -(κ - 1 / 2) ≤ u.re / M := by rw [le_div_iff₀ hM]; linarith
    rw [ere, ← hκdef]
    linarith
  · dsimp only
    have : u.re / M ≤ R - κ := by rw [div_le_iff₀ hM]; linarith
    rw [ere, ← hκdef]
    linarith
  · dsimp only
    rw [eim, abs_div, abs_of_pos hM, div_lt_one hM]
    linarith
  show rounded (g + 1) (Skein.ofCoords3 (topPlace j (t, M⁻¹ • u))) ≤ _
  have ez : Skein.ofCoords3 (topPlace j (t, M⁻¹ • u)) 2 = (M⁻¹ • u).im / turnRatio := by
    simp [topPlace, Skein.ofCoords3_apply]
  rw [rounded, ez, sq_div_turnRatio]
  have hE := Canon.HandlebodyProfile.edge_pos
  have hout : ∀ k, factor (g + 1) k (Skein.ofCoords3 (topPlace j (t, M⁻¹ • u))) ≤ 0 →
      profile (g + 1) (Skein.ofCoords3 (topPlace j (t, M⁻¹ • u))) -
        4 * edge * (M⁻¹ • u).im ^ 2 ≤ 0 := by
    intro k hk
    have : ¬ 0 < profile (g + 1) (Skein.ofCoords3 (topPlace j (t, M⁻¹ • u))) := fun hpos =>
      (Canon.HandlebodyProfile.profile_pos_iff.1 hpos k).not_ge hk
    nlinarith [sq_nonneg (M⁻¹ • u).im]
  rcases max_choice (|u.im| / (9 / 10)) (max (u.re / (R - κ)) (-u.re / (κ - 1 / 2))) with h | h
  · have h2 : (M⁻¹ • u).im ^ 2 = (9 / 10) ^ 2 := by
      rw [← sq_abs, eim, abs_div, abs_of_pos hM]
      congr 1
      rw [← hMdef] at h
      rw [div_eq_iff hM.ne', h]
      ring
    rw [h2]
    linarith [Canon.HandlebodyProfile.profile_le_edge (g + 1)
      (Skein.ofCoords3 (topPlace j (t, M⁻¹ • u)))]
  · rw [← hMdef] at h
    rcases max_choice (u.re / (R - κ)) (-u.re / (κ - 1 / 2)) with h' | h' <;> rw [h'] at h
    · -- the ray runs into the rim
      refine hout none ?_
      have e : u.re / M = R - κ := by
        rw [div_eq_iff hM.ne', h, mul_div_cancel₀ _ hA.ne']
      simp [factor, topPlace, Skein.ofCoords3_apply, ← hκdef, ← div_eq_inv_mul, e]
      rw [← hR]
      nlinarith [sq_nonneg t]
    · -- the ray runs into the hole
      refine hout (some j) ?_
      have e : u.re / M = -(κ - 1 / 2) := by
        rw [div_eq_iff hM.ne', h, neg_mul, mul_div_cancel₀ _ hB.ne', neg_neg]
      simp only [holeMiddle] at ht
      simp [factor, topPlace, Skein.ofCoords3_apply, ← hκdef, ← div_eq_inv_mul, e]
      nlinarith [abs_lt.1 ht]

/-- **The slices above the hole `j`.** -/
def topSlices (g : ℕ) (j : Fin (g + 1)) : SliceTurn g where
  toSliceField := topField g j
  place := topPlace j
  coord := topCoord j
  region := {q | |q.1 - holeMiddle j| < 1 / 2}
  discs := topDiscs g j
  isOpen_region :=
    isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => |q.1 - holeMiddle j|) continuous_const
  contDiffOn_place _ hp :=
    (contDiffAt_topPlace (lt_trans hp.1 (by norm_num))).contDiffWithinAt
  contDiffOn_coord _ hq := (contDiffAt_topCoord hq).contDiffWithinAt
  place_mem _ hp := lt_trans hp.1 (by norm_num)
  coord_place p _ := topCoord_topPlace j p
  place_coord q _ _ := topPlace_topCoord j q
  field_eq _ _ := rfl
  middle_lt_low := by
    show _ < (Canon.StandardCollar.level (g + 1) / 2 + 3 / 4 * edge) / 2
    linarith [middle_le_half_edge g, Canon.HandlebodyProfile.edge_pos]
  isCompact_discs := by
    refine isCompact_Icc.prod (Metric.isCompact_of_isClosed_isBounded
      (isClosed_le Complex.continuous_normSq continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := √(topRimSq g))).subset fun w hw => ?_))
    rw [mem_closedBall_zero_iff, Complex.norm_def]
    exact Real.sqrt_le_sqrt hw
  discs_subset := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    have ht' : |t - holeMiddle j| < 2 / 5 :=
      abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine (topField g j).mem_image_roundCoord
      (show Canon.StandardCollar.level (g + 1) / 2 <
        (Canon.StandardCollar.level (g + 1) / 2 + 3 / 4 * edge) / 2 by
          linarith [middle_le_half_edge g, Canon.HandlebodyProfile.edge_pos])
      (top_le_topField j (p := (t, 0)) ht' (by simp)).1 hw fun u hu => ?_
    obtain ⟨s, hs, hd, hf⟩ := topField_ray j ht' hu
    exact ⟨s, hs, hd, hf.trans (by linarith [(Canon.StandardCollar.level_spec (g + 1)).1])⟩
  discs_le _ hp := hp.2
  discs_round t w w' hp e := ⟨hp.1, show _ ≤ _ from e.le.trans hp.2⟩

theorem topDiscs_rim (g j : ℕ) :
    ∀ t ∈ Icc (holeMiddle j - 3 / 10) (holeMiddle j + 3 / 10), ∀ w,
      Complex.normSq w = topRimSq g → (t, w) ∈ topDiscs g j :=
  fun _ ht _ hw => ⟨ht, hw.le⟩

/-- The angle of the turn above a hole: the profile of the twist of an annulus. -/
def topAngle (j : ℕ) (q : ℝ × ℝ) : ℝ :=
  2 * Real.pi * Surface.AnnulusTwist.profile
    ((q.1 - (holeMiddle j - 3 / 10)) / (holeMiddle j + 3 / 10 - (holeMiddle j - 3 / 10)))

theorem contDiff_topAngle (j : ℕ) : ContDiff ℝ ∞ (topAngle j) := by
  have h3 := Surface.AnnulusTwist.contDiff_profile
  unfold topAngle
  fun_prop

/-- It turns once between the abscissae `1/10` to the left and right of the centre. -/
theorem topAngle_eq (j : ℕ) (q : ℝ × ℝ) :
    topAngle j q = turnAngle (holeMiddle j - 1 / 10) (holeMiddle j + 1 / 10) q.1 := by
  rw [topAngle, turnAngle, RibbonGraphB.smoothStep, Surface.AnnulusTwist.profile]
  ring_nf

/-- Off the middle the angle is a whole number of turns. -/
theorem topAngle_int_of_far {j : ℕ} {q : ℝ × ℝ} (h : 1 / 10 ≤ |q.1 - holeMiddle j|) :
    ∃ n : ℤ, topAngle j q = n * (2 * Real.pi) := by
  rw [topAngle_eq, turnAngle]
  rcases le_abs.1 h with h' | h'
  · exact ⟨1, by rw [RibbonGraphB.smoothStep_of_ge (by linarith) (by linarith)]; simp⟩
  · exact ⟨0, by rw [RibbonGraphB.smoothStep_of_le (by linarith) (by linarith)]; simp⟩

/-- Off the turned round coordinates the angle is a whole number of turns. -/
theorem topAngle_int {j : ℕ} {p : ℝ × ℂ} (hp : p ∉ topDiscs g j)
    (hl : Complex.normSq p.2 ≤ topRimSq g) :
    ∃ n : ℤ, topAngle j (p.1, Complex.normSq p.2) = n * (2 * Real.pi) := by
  refine topAngle_int_of_far ?_
  by_contra h
  exact hp ⟨⟨by linarith [(abs_lt.1 (not_le.1 h)).1], by linarith [(abs_lt.1 (not_le.1 h)).2]⟩, hl⟩

end DefectTQFT.HandlebodyModel

end
