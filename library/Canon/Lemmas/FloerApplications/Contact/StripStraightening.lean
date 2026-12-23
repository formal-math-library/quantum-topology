/-
Straightening a strip near its two ends.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightened strips

Near each of the two ends of the unit strip let a change of coordinates be given that is, after a
shear, the identity to first order.  Cutting the two remainders off near the ends gives one
embedding of a thin strip that is that change of coordinates near each end.

## Main definitions

* `FarFloer.Contact.endBox`: the box at an end.
* `FarFloer.Contact.endShear`: the shear that fixes an end.

## Main results

* `FarFloer.Contact.exists_straightenedStrip`: the embedding.
-/

open Set Function Filter Topology
open scoped ContDiff NNReal

noncomputable section

namespace FarFloer.Contact

/-- The half square of size `r` at the end `s₀`, lying on the side `σ` of it. -/
def endBox (s₀ σ r : ℝ) : Set (ℝ × ℝ) :=
  {p | σ * (s₀ - p.1) ∈ Icc 0 r ∧ p.2 ∈ Icc (-r) r}

/-- The shear of slope `β` that fixes the end `s₀`. -/
def endShear (s₀ β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 + β * (p.1 - s₀))

/-- A smooth plateau that is `0` up to `0` and `1` from `1` to `2`. -/
def plateau (x : ℝ) : ℝ :=
  Real.smoothTransition x * Real.smoothTransition (3 - x)

/-- The plateau is smooth. -/
theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The plateau is Lipschitz. -/
theorem exists_lipschitz_plateau : ∃ K : ℝ≥0, LipschitzWith K plateau := by
  refine ⟨_, (contDiff_plateau.lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 3)) fun x hx => ?_)
      (by simp)).choose_spec⟩
  rcases not_and_or.1 hx with h | h
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (not_le.1 h).le, zero_mul]
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (x := 3 - x) ((sub_neg.2 (not_le.1 h)).le),
      mul_zero]

/-- A function that is `0` up to `0` and takes values in `[0, 1]`. -/
theorem plateau_mem (x : ℝ) : plateau x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- Up to `0` the plateau vanishes. -/
theorem plateau_of_nonpos {x : ℝ} (h : x ≤ 0) : plateau x = 0 := by
  rw [plateau, Real.smoothTransition.zero_of_nonpos h, zero_mul]

/-- From `1` to `2` the plateau is `1`. -/
theorem plateau_of_mem {x : ℝ} (h : x ∈ Icc (1 : ℝ) 2) : plateau x = 1 := by
  rw [plateau, Real.smoothTransition.one_of_one_le h.1,
    Real.smoothTransition.one_of_one_le (le_sub_comm.1 (h.2.trans (by norm_num))), one_mul]

/-- The remainder at an end, cut off at distance `w`. -/
def endTerm (s₀ σ w : ℝ) (R : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  plateau (2 - 2 * (σ * (s₀ - p.1)) / w) • R p

/-- Beyond the distance `w` the cut off remainder vanishes. -/
theorem endTerm_of_le {s₀ σ w : ℝ} (hw : 0 < w) (R : ℝ × ℝ → ℝ × ℝ) {p : ℝ × ℝ}
    (h : w ≤ σ * (s₀ - p.1)) : endTerm s₀ σ w R p = 0 := by
  rw [endTerm, plateau_of_nonpos ?_, zero_smul]
  rw [sub_nonpos, le_div_iff₀ hw]
  exact mul_le_mul_of_nonneg_left h zero_le_two

/-- Up to the distance `w / 2` the cut off remainder is the remainder. -/
theorem endTerm_of_mem {s₀ σ w : ℝ} (hw : 0 < w) (R : ℝ × ℝ → ℝ × ℝ) {p : ℝ × ℝ}
    (h : σ * (s₀ - p.1) ∈ Icc 0 (w / 2)) : endTerm s₀ σ w R p = R p := by
  rw [endTerm, plateau_of_mem ⟨?_, ?_⟩, one_smul]
  · have : 2 * (σ * (s₀ - p.1)) / w ≤ 1 := by rw [div_le_one hw]; linarith [h.2]
    exact le_sub_comm.1 (this.trans (by norm_num))
  · have : 0 ≤ 2 * (σ * (s₀ - p.1)) / w := div_nonneg (mul_nonneg zero_le_two h.1) hw.le
    exact sub_le_self _ this

/-- **A cut off remainder is small in the Lipschitz sense.** -/
theorem endTerm_small {s₀ σ w η : ℝ} {K : ℝ≥0} (hσ : |σ| = 1) (hw : 0 < w) (hη : 0 ≤ η)
    (hK : LipschitzWith K plateau) {R : ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ p ∈ endBox s₀ σ w, ∀ q ∈ endBox s₀ σ w, ‖R p - R q‖ ≤ η * ‖p - q‖)
    (h0 : R (s₀, 0) = 0) {p q : ℝ × ℝ} (hp : 0 ≤ σ * (s₀ - p.1) ∧ |p.2| ≤ w)
    (hq : 0 ≤ σ * (s₀ - q.1) ∧ |q.2| ≤ w) :
    ‖endTerm s₀ σ w R p - endTerm s₀ σ w R q‖ ≤ η * (1 + 2 * K) * ‖p - q‖ := by
  let χ : ℝ × ℝ → ℝ := fun z => plateau (2 - 2 * (σ * (s₀ - z.1)) / w)
  have hχ : ∀ a b : ℝ × ℝ, |χ a - χ b| ≤ K * (2 / w) * ‖a - b‖ := fun a b => by
    refine (hK.norm_sub_le _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
    rw [Real.norm_eq_abs, show 2 - 2 * (σ * (s₀ - a.1)) / w - (2 - 2 * (σ * (s₀ - b.1)) / w) =
      2 / w * (σ * (a.1 - b.1)) by ring, abs_mul, abs_mul, hσ, one_mul,
      abs_of_pos (show (0 : ℝ) < 2 / w by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_fst_le (a - b)) (by positivity)
  have hmem : ∀ {z : ℝ × ℝ}, 0 ≤ σ * (s₀ - z.1) ∧ |z.2| ≤ w → σ * (s₀ - z.1) ≤ w →
      z ∈ endBox s₀ σ w := fun hz h => ⟨⟨hz.1, h⟩, abs_le.1 hz.2⟩
  have hcorner : ((s₀, 0) : ℝ × ℝ) ∈ endBox s₀ σ w := ⟨by simp [hw.le], by simp [hw.le]⟩
  have hsize : ∀ z ∈ endBox s₀ σ w, ‖R z‖ ≤ η * w := fun z hz => by
    have := hR z hz _ hcorner
    rw [h0, sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hη)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · have h1 : |σ * (s₀ - z.1)| ≤ w := by rw [abs_of_nonneg hz.1.1]; exact hz.1.2
      rw [abs_mul, hσ, one_mul, abs_sub_comm] at h1
      simpa using h1
    · simpa using abs_le.2 hz.2
  have hone : ∀ a b, (0 ≤ σ * (s₀ - a.1) ∧ |a.2| ≤ w) → σ * (s₀ - a.1) ≤ w →
      w ≤ σ * (s₀ - b.1) → ‖endTerm s₀ σ w R a - endTerm s₀ σ w R b‖ ≤
        η * (1 + 2 * K) * ‖a - b‖ := by
    intro a b ha haw hbw
    rw [endTerm_of_le hw R hbw, sub_zero]
    have hb0 : χ b = 0 := plateau_of_nonpos (by rw [sub_nonpos, le_div_iff₀ hw]; linarith)
    calc ‖χ a • R a‖ = |χ a - χ b| * ‖R a‖ := by rw [norm_smul, hb0, sub_zero, Real.norm_eq_abs]
      _ ≤ K * (2 / w) * ‖a - b‖ * (η * w) := mul_le_mul (hχ a b) (hsize a (hmem ha haw))
          (norm_nonneg _) (by positivity)
      _ = η * (2 * K) * ‖a - b‖ := by field_simp
      _ ≤ η * (1 + 2 * K) * ‖a - b‖ := by
          gcongr
          linarith
  rcases le_total (σ * (s₀ - p.1)) w with hpw | hpw
  · rcases le_total (σ * (s₀ - q.1)) w with hqw | hqw
    · have hp' := hmem hp hpw
      have hq' := hmem hq hqw
      calc ‖χ p • R p - χ q • R q‖ = ‖χ p • (R p - R q) + (χ p - χ q) • R q‖ := by
            rw [smul_sub, sub_smul]; abel_nf
        _ ≤ |χ p| * ‖R p - R q‖ + |χ p - χ q| * ‖R q‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * (η * ‖p - q‖) + K * (2 / w) * ‖p - q‖ * (η * w) := by
            refine add_le_add (mul_le_mul ?_ (hR p hp' q hq') (norm_nonneg _) zero_le_one)
              (mul_le_mul (hχ p q) (hsize q hq') (norm_nonneg _) (by positivity))
            rw [abs_of_nonneg (plateau_mem _).1]
            exact (plateau_mem _).2
        _ = η * (1 + 2 * K) * ‖p - q‖ := by field_simp
    · exact hone p q hp hpw hqw
  · rcases le_total (σ * (s₀ - q.1)) w with hqw | hqw
    · rw [norm_sub_rev, norm_sub_rev p q]
      exact hone q p hq hqw hpw
    · rw [endTerm_of_le hw R hpw, endTerm_of_le hw R hqw, sub_self, norm_zero]
      positivity

/-- The cut off remainder is smooth where the remainder is smooth up to beyond the cut. -/
theorem contDiffAt_endTerm {s₀ σ w r : ℝ} (hw : 0 < w) (hwr : w < r) {R : ℝ × ℝ → ℝ × ℝ}
    (hR : ContDiffOn ℝ ∞ R (endBox s₀ σ r)) {p : ℝ × ℝ} (hp : 0 < σ * (s₀ - p.1) ∧ |p.2| < r) :
    ContDiffAt ℝ ∞ (endTerm s₀ σ w R) p := by
  have hc : Continuous fun z : ℝ × ℝ => σ * (s₀ - z.1) := by fun_prop
  rcases lt_or_ge (σ * (s₀ - p.1)) r with hlt | hge
  · refine ((contDiff_plateau.comp (by fun_prop)).contDiffAt).smul (hR.contDiffAt ?_)
    refine mem_of_superset ((((isOpen_lt continuous_const hc).inter
      (isOpen_lt hc continuous_const)).inter (isOpen_lt continuous_snd.abs continuous_const)
      ).mem_nhds ⟨⟨hp.1, hlt⟩, hp.2⟩) fun z hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, abs_le.1 hz.2.le⟩
  · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (hwr.trans_le hge)] with z hz
      using endTerm_of_le hw R hz.le

/-- **The straightened strip.**  Given remainders at the two ends that are small to first order
and keep the ends, there is an embedding of a thin strip into the strip that keeps the two ends,
increases along the middle, and near each end is the remainder added to the identity and then
sheared. -/
theorem exists_straightenedStrip {R₁ R₀ : ℝ × ℝ → ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (h₁ : ContDiffOn ℝ ∞ R₁ (endBox 1 1 r)) (h₀ : ContDiffOn ℝ ∞ R₀ (endBox 0 (-1) r))
    (e₁ : R₁ (1, 0) = 0) (e₀ : R₀ (0, 0) = 0)
    (f₁ : ∀ u ∈ Icc (-r) r, (R₁ (1, u)).1 = 0) (f₀ : ∀ u ∈ Icc (-r) r, (R₀ (0, u)).1 = 0)
    (s₁ : ∀ η > 0, ∃ r' > 0, ∀ p ∈ endBox 1 1 r', ∀ q ∈ endBox 1 1 r',
      ‖R₁ p - R₁ q‖ ≤ η * ‖p - q‖)
    (s₀ : ∀ η > 0, ∃ r' > 0, ∀ p ∈ endBox 0 (-1) r', ∀ q ∈ endBox 0 (-1) r',
      ‖R₀ p - R₀ q‖ ≤ η * ‖p - q‖)
    (β₁ β₀ : ℝ) :
    ∃ (E : ℝ × ℝ → ℝ × ℝ) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
      ContinuousOn E (Icc 0 1 ×ˢ Icc (-ε) ε) ∧ InjOn E (Icc 0 1 ×ˢ Icc (-ε) ε) ∧
      MapsTo E (Icc 0 1 ×ˢ Icc (-ε) ε) (Icc 0 1 ×ˢ Ioo (-1) 1) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-ε) ε, ((E p).1 = 0 ↔ p.1 = 0) ∧ ((E p).1 = 1 ↔ p.1 = 1)) ∧
      ContDiffOn ℝ ∞ E (Ioo 0 1 ×ˢ Ioo (-ε) ε) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-ε) ε, Injective (fderiv ℝ E p)) ∧
      StrictMonoOn (fun s => (E (s, 0)).1) (Icc 0 1) ∧
      E (0, 0) = (0, 0) ∧ E (1, 0) = (1, 0) ∧
      (∀ p : ℝ × ℝ, p.1 ∈ Icc (1 - δ) 1 → |p.2| ≤ ε →
        p ∈ endBox 1 1 r ∧ E p = endShear 1 β₁ (p + R₁ p)) ∧
      (∀ p : ℝ × ℝ, p.1 ∈ Icc 0 δ → |p.2| ≤ ε →
        p ∈ endBox 0 (-1) r ∧ E p = endShear 0 β₀ (p + R₀ p)) := by
  obtain ⟨K, hK⟩ := exists_lipschitz_plateau
  set η : ℝ := 1 / (16 * (1 + 2 * K)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨r₁, hr₁, L₁⟩ := s₁ η hη
  obtain ⟨r₀, hr₀, L₀⟩ := s₀ η hη
  set a : ℝ := 1 / (8 * (1 + |β₁| + |β₀|)) with hadef
  have ha : 0 < a := by positivity
  have ha' : a ≤ 1 / 8 := by
    rw [hadef]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by linarith [abs_nonneg β₁, abs_nonneg β₀])
  set w : ℝ := min (min r₁ r₀) (min (r / 2) (a / 4)) with hwdef
  have hw : 0 < w := by positivity
  have hwr : w < r := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hwa : w ≤ a / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have mono : ∀ {x σ t t' : ℝ} {p : ℝ × ℝ}, t ≤ t' → p ∈ endBox x σ t → p ∈ endBox x σ t' :=
    fun h hp => ⟨⟨hp.1.1, hp.1.2.trans h⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  -- the two terms
  let A : ℝ × ℝ → ℝ × ℝ := endTerm 1 1 w R₁
  let C : ℝ × ℝ → ℝ × ℝ := endTerm 0 (-1) w R₀
  let D : ℝ × ℝ → ℝ × ℝ := fun p => p + (A p + C p)
  let band : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-w) w
  have hband : ∀ p ∈ band, (0 ≤ 1 * (1 - p.1) ∧ |p.2| ≤ w) ∧ (0 ≤ -1 * (0 - p.1) ∧ |p.2| ≤ w) :=
    fun p hp => ⟨⟨by linarith [hp.1.2], abs_le.2 hp.2⟩, by linarith [hp.1.1], abs_le.2 hp.2⟩
  have hLA : ∀ p ∈ band, ∀ q ∈ band, ‖A p - A q‖ ≤ 1 / 16 * ‖p - q‖ := fun p hp q hq => by
    refine (endTerm_small (by simp) hw hη.le hK (fun x hx y hy =>
      L₁ x (mono ((min_le_left _ _).trans (min_le_left _ _)) hx) y
        (mono ((min_le_left _ _).trans (min_le_left _ _)) hy)) e₁ (hband p hp).1
      (hband q hq).1).trans (le_of_eq ?_)
    rw [hηdef]; field_simp
  have hLC : ∀ p ∈ band, ∀ q ∈ band, ‖C p - C q‖ ≤ 1 / 16 * ‖p - q‖ := fun p hp q hq => by
    refine (endTerm_small (by simp) hw hη.le hK (fun x hx y hy =>
      L₀ x (mono ((min_le_left _ _).trans (min_le_right _ _)) hx) y
        (mono ((min_le_left _ _).trans (min_le_right _ _)) hy)) e₀ (hband p hp).2
      (hband q hq).2).trans (le_of_eq ?_)
    rw [hηdef]; field_simp
  have hLD : ∀ p ∈ band, ∀ q ∈ band, ‖(D p - D q) - (p - q)‖ ≤ 1 / 8 * ‖p - q‖ :=
    fun p hp q hq => by
      rw [show D p - D q - (p - q) = (A p - A q) + (C p - C q) by simp only [D]; abel]
      linarith [norm_add_le (A p - A q) (C p - C q), hLA p hp q hq, hLC p hp q hq]
  -- the two edges
  have hedge1 : ∀ u ∈ Icc (-w) w, (D (1, u)).1 = 1 ∧ D (1, u) = (1, u) + R₁ (1, u) := by
    intro u hu
    have hC : C (1, u) = 0 := endTerm_of_le hw R₀ (by norm_num; linarith)
    have hA : A (1, u) = R₁ (1, u) := endTerm_of_mem hw R₁ ⟨by norm_num, by norm_num; linarith⟩
    have : D (1, u) = (1, u) + R₁ (1, u) := by simp only [D, hA, hC, add_zero]
    exact ⟨by rw [this]; simp [f₁ u ⟨by linarith [hu.1], by linarith [hu.2]⟩], this⟩
  have hedge0 : ∀ u ∈ Icc (-w) w, (D (0, u)).1 = 0 ∧ D (0, u) = (0, u) + R₀ (0, u) := by
    intro u hu
    have hA : A (0, u) = 0 := endTerm_of_le hw R₁ (by norm_num; linarith)
    have hC : C (0, u) = R₀ (0, u) := endTerm_of_mem hw R₀ ⟨by norm_num, by norm_num; linarith⟩
    have : D (0, u) = (0, u) + R₀ (0, u) := by simp only [D, hA, hC, zero_add]
    exact ⟨by rw [this]; simp [f₀ u ⟨by linarith [hu.1], by linarith [hu.2]⟩], this⟩
  have hfirst : ∀ p ∈ band, (p.1 = 0 → (D p).1 = 0) ∧ (p.1 = 1 → (D p).1 = 1) ∧
      (0 < p.1 → 0 < (D p).1) ∧ (p.1 < 1 → (D p).1 < 1) ∧ |(D p).2| ≤ 2 * w := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    have b1 : ((1, u) : ℝ × ℝ) ∈ band := ⟨⟨by norm_num, by norm_num⟩, hu⟩
    have b0 : ((0, u) : ℝ × ℝ) ∈ band := ⟨⟨by norm_num, by norm_num⟩, hu⟩
    have q1 := (norm_fst_le _).trans (hLD (s, u) ⟨hs, hu⟩ _ b1)
    have q0 := (norm_fst_le _).trans (hLD (s, u) ⟨hs, hu⟩ _ b0)
    simp [Prod.norm_def, (hedge1 u hu).1, (hedge0 u hu).1, abs_le] at q1 q0
    rw [abs_of_nonpos (by linarith [hs.2] : s - 1 ≤ 0)] at q1
    rw [abs_of_nonneg hs.1] at q0
    refine ⟨?_, ?_, fun h => ?_, fun h => ?_, ?_⟩
    · rintro rfl; exact (hedge0 u hu).1
    · rintro rfl; exact (hedge1 u hu).1
    · show 0 < (D (s, u)).1
      linarith [q0.1]
    · show (D (s, u)).1 < 1
      linarith [q1.2]
    · have hA := hLA (s, u) ⟨hs, hu⟩ (1, 0) ⟨⟨by norm_num, by norm_num⟩, by simp [hw.le]⟩
      have hC := hLC (s, u) ⟨hs, hu⟩ (0, 0) ⟨⟨by norm_num, by norm_num⟩, by simp [hw.le]⟩
      rw [show A (1, 0) = R₁ (1, 0) from endTerm_of_mem hw R₁ ⟨by norm_num, by norm_num; linarith⟩,
        e₁, sub_zero] at hA
      rw [show C (0, 0) = R₀ (0, 0) from endTerm_of_mem hw R₀ ⟨by norm_num, by norm_num; linarith⟩,
        e₀, sub_zero] at hC
      have hA' : ‖A (s, u)‖ ≤ w / 2 := by
        rcases le_or_gt w (1 * (1 - s)) with h | h
        · rw [show A (s, u) = 0 from endTerm_of_le hw R₁ h, norm_zero]; linarith
        · refine hA.trans ?_
          have : ‖((s, u) : ℝ × ℝ) - (1, 0)‖ ≤ 2 * w := by
            simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs]
            exact max_le (abs_le.2 ⟨by linarith, by linarith [hs.2]⟩)
              (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          linarith
      have hC' : ‖C (s, u)‖ ≤ w / 2 := by
        rcases le_or_gt w (-1 * (0 - s)) with h | h
        · rw [show C (s, u) = 0 from endTerm_of_le hw R₀ h, norm_zero]; linarith
        · refine hC.trans ?_
          have : ‖((s, u) : ℝ × ℝ) - (0, 0)‖ ≤ 2 * w := by
            simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs]
            exact max_le (abs_le.2 ⟨by linarith [hs.1], by linarith⟩)
              (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          linarith
      show |u + ((A (s, u)).2 + (C (s, u)).2)| ≤ 2 * w
      have h2 := abs_le.1 ((norm_snd_le _).trans hA')
      have h3 := abs_le.1 ((norm_snd_le _).trans hC')
      exact abs_le.2 ⟨by linarith [hu.1, h2.1, h3.1], by linarith [hu.2, h2.2, h3.2]⟩
  -- the shear
  let ψ : ℝ → ℝ := fun x => β₁ * ((x - 1) * plateau (2 - 2 * (1 - x) / a)) +
    β₀ * (x * plateau (2 - 2 * x / a))
  let Sh : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + ψ p.1)
  have hψc : ContDiff ℝ ∞ ψ := by
    have := contDiff_plateau
    fun_prop
  have hShc : ContDiff ℝ ∞ Sh := contDiff_fst.prodMk (contDiff_snd.add (hψc.comp contDiff_fst))
  have hψb : ∀ x ∈ Icc (0 : ℝ) 1, |ψ x| ≤ 1 / 4 := fun x hx => by
    have key : ∀ y, 0 ≤ y → |y * plateau (2 - 2 * y / a)| ≤ a := fun y hy => by
      rcases le_or_gt a y with h | h
      · rw [plateau_of_nonpos (by rw [sub_nonpos, le_div_iff₀ ha]; linarith), mul_zero, abs_zero]
        exact ha.le
      · rw [abs_mul, abs_of_nonneg hy, abs_of_nonneg (plateau_mem _).1]
        exact (mul_le_of_le_one_right hy (plateau_mem _).2).trans h.le
    have k1 := key (1 - x) (by linarith [hx.2])
    have k0 := key x hx.1
    calc |ψ x| ≤ |β₁| * a + |β₀| * a := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          · rw [show x - 1 = -(1 - x) by ring, neg_mul, abs_neg]; exact k1
          · exact k0
      _ ≤ 1 / 4 := by
          rw [← add_mul, hadef, mul_one_div, div_le_iff₀ (by positivity)]
          linarith [abs_nonneg β₁, abs_nonneg β₀]
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (-w) w = band := rfl
  refine ⟨Sh ∘ D, w, w / 2, hw, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hShc.continuous.comp_continuousOn (LipschitzOnWith.continuousOn (K := 9 / 8) ?_)
    refine lipschitzOnWith_iff_norm_sub_le.2 fun p hp q hq => ?_
    have := norm_le_norm_add_norm_sub (p - q) (D p - D q)
    push_cast
    linarith [hLD p hp q hq, norm_sub_rev (D p - D q) (p - q)]
  · intro p hp q hq h
    have hD : D p = D q := by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only [comp_apply, Sh] at h1 h2
      rw [h1] at h2
      exact Prod.ext h1 (add_right_cancel h2)
    have := hLD p hp q hq
    rw [hD, sub_self, zero_sub, norm_neg] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  · intro p hp
    obtain ⟨a0, a1, b0, b1, hD2⟩ := hfirst p hp
    have h01 : (D p).1 ∈ Icc (0 : ℝ) 1 := by
      constructor
      · rcases hp.1.1.lt_or_eq with h | h
        exacts [(b0 h).le, (a0 h.symm).ge]
      · rcases hp.1.2.lt_or_eq with h | h
        exacts [(b1 h).le, (a1 h).le]
    refine ⟨h01, abs_lt.1 ?_⟩
    refine (abs_add_le _ _).trans_lt ?_
    linarith [hψb _ h01]
  · intro p hp
    obtain ⟨a0, a1, b0, b1, -⟩ := hfirst p hp
    refine ⟨⟨fun h => ?_, a0⟩, ⟨fun h => ?_, a1⟩⟩
    · by_contra hne
      exact (b0 (lt_of_le_of_ne hp.1.1 (Ne.symm hne))).ne' h
    · by_contra hne
      exact (b1 (lt_of_le_of_ne hp.1.2 hne)).ne h
  · rintro ⟨s, u⟩ ⟨hs, hu⟩
    have hu' : |u| < r := lt_of_lt_of_le (abs_lt.2 hu) hwr.le
    exact (hShc.contDiffAt.comp (s, u) (contDiffAt_id.add ((contDiffAt_endTerm hw hwr h₁
      ⟨by linarith [hs.2], hu'⟩).add (contDiffAt_endTerm hw hwr h₀ ⟨by linarith [hs.1],
        hu'⟩)))).contDiffWithinAt
  · rintro ⟨s, u⟩ hp
    have hu' : |u| < r := lt_of_lt_of_le (abs_lt.2 hp.2) hwr.le
    have hDd : HasFDerivAt D (fderiv ℝ D (s, u)) (s, u) :=
      ((contDiffAt_id.add ((contDiffAt_endTerm hw hwr h₁ ⟨by linarith [hp.1.2], hu'⟩).add
        (contDiffAt_endTerm hw hwr h₀ ⟨by linarith [hp.1.1], hu'⟩))).differentiableAt
          (by simp)).hasFDerivAt
    have hopen : Ioo (0 : ℝ) 1 ×ˢ Ioo (-w) w ∈ 𝓝 (s, u) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp
    have hnorm : ‖fderiv ℝ D (s, u) - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 8 := by
      refine (hDd.sub (hasFDerivAt_id _)).le_of_lip' (by norm_num) ?_
      filter_upwards [hopen] with q hq
      have hb : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-w) w, z ∈ band := fun z hz =>
        ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
      refine le_trans (le_of_eq ?_) (hLD q (hb q hq) _ (hb _ hp))
      congr 1
      simp only [Pi.sub_apply, id_eq]
      abel
    have hShd : ∀ z, HasFDerivAt Sh ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ + (fderiv ℝ ψ z.1).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ))) z := fun z =>
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add
        (((hψc.differentiable (by simp)) z.1).hasFDerivAt.comp z hasFDerivAt_fst))
    rw [((hShd _).comp _ hDd).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : fderiv ℝ D (s, u) v = 0 := by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', Prod.fst_zero] at h1
      simp [h1] at h2
      exact Prod.ext h1 h2
    have := (fderiv ℝ D (s, u) - ContinuousLinearMap.id ℝ (ℝ × ℝ)).le_of_opNorm_le hnorm v
    simp [hv'] at this
    exact norm_le_zero_iff.1 (by linarith)
  · intro s hs t ht hst
    have := (norm_fst_le _).trans (hLD (s, 0) ⟨hs, by simp [hw.le]⟩ (t, 0) ⟨ht, by simp [hw.le]⟩)
    simp [Prod.norm_def, abs_le] at this
    rw [abs_of_neg (sub_neg.2 hst)] at this
    show (D (s, 0)).1 < (D (t, 0)).1
    linarith [this.1, this.2]
  · have := (hedge0 0 (by simp [hw.le])).2
    simp [e₀] at this
    simp [Sh, ψ, this, plateau_of_nonpos (show 2 - 2 / a ≤ 0 by
      rw [sub_nonpos, le_div_iff₀ ha]; linarith)]
  · have := (hedge1 0 (by simp [hw.le])).2
    simp [e₁] at this
    simp [Sh, ψ, this, plateau_of_nonpos (show 2 - 2 / a ≤ 0 by
      rw [sub_nonpos, le_div_iff₀ ha]; linarith)]
  · intro p hp hu
    have g1 : 0 ≤ 1 * (1 - p.1) := by linarith [hp.2]
    have g2 : 1 * (1 - p.1) ≤ w / 2 := by linarith [hp.1]
    have h01 : p.1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hp : p ∈ band := ⟨h01, abs_le.1 hu⟩
    have hC : C p = 0 := endTerm_of_le hw R₀ (by linarith)
    have hA : A p = R₁ p := endTerm_of_mem hw R₁ ⟨g1, g2⟩
    refine ⟨⟨⟨g1, by linarith⟩, abs_le.1 (hu.trans hwr.le)⟩, ?_⟩
    obtain ⟨-, hm, -, hm', -⟩ := hfirst p hp
    have hle : (D p).1 ≤ 1 := by
      rcases h01.2.lt_or_eq with h | h
      exacts [(hm' h).le, (hm h).le]
    have hq := (norm_fst_le _).trans (hLD p hp (1, p.2) ⟨⟨by norm_num, le_rfl⟩, hp.2⟩)
    simp [Prod.norm_def, (hedge1 p.2 hp.2).1, abs_le] at hq
    rw [abs_of_nonpos (by linarith [h01.2] : p.1 - 1 ≤ 0)] at hq
    have hD : D p = p + R₁ p := by simp only [D, hA, hC, add_zero]
    have h1 : plateau (2 - 2 * (1 - (D p).1) / a) = 1 := by
      refine plateau_of_mem ⟨?_, ?_⟩
      · have : 2 * (1 - (D p).1) / a ≤ 1 := by rw [div_le_one ha]; linarith [hq.1, hq.2]
        linarith
      · have : 0 ≤ 2 * (1 - (D p).1) / a := div_nonneg (by linarith) ha.le
        linarith
    have h0 : plateau (2 - 2 * (D p).1 / a) = 0 :=
      plateau_of_nonpos (by rw [sub_nonpos, le_div_iff₀ ha]; linarith [hq.1, hq.2])
    show ((D p).1, (D p).2 + ψ (D p).1) = _
    simp only [ψ, endShear, h1, h0, ← hD]
    ring_nf
  · intro p hp hu
    have g1 : 0 ≤ -1 * (0 - p.1) := by linarith [hp.1]
    have g2 : -1 * (0 - p.1) ≤ w / 2 := by linarith [hp.2]
    have h01 : p.1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hp : p ∈ band := ⟨h01, abs_le.1 hu⟩
    have hA : A p = 0 := endTerm_of_le hw R₁ (by linarith)
    have hC : C p = R₀ p := endTerm_of_mem hw R₀ ⟨g1, g2⟩
    refine ⟨⟨⟨g1, by linarith⟩, abs_le.1 (hu.trans hwr.le)⟩, ?_⟩
    obtain ⟨hm, -, hm', -, -⟩ := hfirst p hp
    have hle : 0 ≤ (D p).1 := by
      rcases h01.1.lt_or_eq with h | h
      exacts [(hm' h).le, (hm h.symm).ge]
    have hq := (norm_fst_le _).trans (hLD p hp (0, p.2) ⟨⟨le_rfl, by norm_num⟩, hp.2⟩)
    simp [Prod.norm_def, (hedge0 p.2 hp.2).1, abs_le] at hq
    rw [abs_of_nonneg h01.1] at hq
    have hD : D p = p + R₀ p := by simp only [D, hA, hC, zero_add]
    have h1 : plateau (2 - 2 * (D p).1 / a) = 1 := by
      refine plateau_of_mem ⟨?_, ?_⟩
      · have : 2 * (D p).1 / a ≤ 1 := by rw [div_le_one ha]; linarith [hq.1, hq.2]
        linarith
      · have : 0 ≤ 2 * (D p).1 / a := div_nonneg (by linarith) ha.le
        linarith
    have h0 : plateau (2 - 2 * (1 - (D p).1) / a) = 0 :=
      plateau_of_nonpos (by rw [sub_nonpos, le_div_iff₀ ha]; linarith [hq.1, hq.2])
    show ((D p).1, (D p).2 + ψ (D p).1) = _
    simp only [ψ, endShear, h1, h0, ← hD]
    ring_nf

end FarFloer.Contact
