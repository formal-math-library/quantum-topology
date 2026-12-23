/-
The two layers at a node of a tree clasper.
-/
import Canon.Lemmas.Clasper.RootedSlab.Regions
import Canon.Lemmas.Clasper.RootedSlab.FamilyIsotopy
import Canon.Lemmas.Clasper.TreeSurgery.NodeShear
import Canon.Lemmas.Clasper.TreeSurgery.PlaceSystem

/-!
# The layers at a node

At a node the core at each slot runs over that of the next slot.  A motion along the vertical
lines lifts the tube and the band of slot `1` rigidly by `2` and lowers those of slot `2` by `2`.
The tube at slot `0` follows above the first and below the second.

## Main definitions and results

* `Clasper.RootedSlab.slotCoord`, `ringAt`, `bandAt`: the cut-offs at the slots.
* `Clasper.RootedSlab.slotLayer`: the model moved to a slot and a layer.
* `Clasper.RootedSlab.exists_layerIsotopy`: the motion.
-/

open Set Function
open scoped Manifold ContDiff ComplexConjugate
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one monotone_step
  hasDerivAt_step deriv_step_nonneg)

noncomputable section

namespace Clasper.RootedSlab

open TreeSurgery

/-- The coordinate of the plane in which slot `k` points along the real axis. -/
def slotCoord (k : Fin 3) (ζ : ℂ) : ℂ := conj (slotDir k) * ζ

/-- The coordinate of a point turned to a slot is the point. -/
theorem slotCoord_slotRot (k : Fin 3) (p : ℝ × ℂ) : slotCoord k (slotRot k p).2 = p.2 := by
  show conj (slotDir k) * (slotDir k * p.2) = p.2
  rw [← mul_assoc, mul_comm (conj (slotDir k)), slotDir_mul_conj, one_mul]

/-- Turning the coordinate of a slot back gives the point. -/
theorem slotDir_mul_slotCoord (k : Fin 3) (ζ : ℂ) : slotDir k * slotCoord k ζ = ζ := by
  rw [slotCoord, ← mul_assoc, slotDir_mul_conj, one_mul]

/-- The model turned to the slot `k` of a node and lifted by `c`. -/
def slotLayer (k : Fin 3) (c : ℝ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1 + c, slotDir k * p.2)

/-- Moving to a slot and a layer is injective. -/
theorem slotLayer_injective (k : Fin 3) (c : ℝ) : Injective (slotLayer k c) := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext (add_right_cancel h1)
    (mul_left_cancel₀ (show slotDir k ≠ 0 from Complex.exp_ne_zero _) h2)

/-- The slot coordinate of a point moved to the slot is the point. -/
theorem slotCoord_slotLayer (k : Fin 3) (c : ℝ) (p : ℝ × ℂ) :
    slotCoord k (slotLayer k c p).2 = p.2 := slotCoord_slotRot k p

/-- The coordinates at two slots differ by the turn between them. -/
theorem slotCoord_eq (j k : Fin 3) (ζ : ℂ) :
    slotCoord k ζ = slotDir (j - k) * slotCoord j ζ := by
  have h : slotDir j = slotDir k * slotDir (j - k) := by rw [← slotDir_add, add_sub_cancel]
  calc slotCoord k ζ = conj (slotDir k) * (slotDir j * slotCoord j ζ) := by
        rw [slotDir_mul_slotCoord]
        rfl
    _ = slotDir (j - k) * slotCoord j ζ := by
        rw [h, mul_assoc, ← mul_assoc (conj (slotDir k)), mul_comm (conj (slotDir k)),
          slotDir_mul_conj, one_mul]

/-- The cut-off near the circle of slot `k`. -/
def ringAt (k : Fin 3) (ζ : ℂ) : ℝ := ringWeight (slotDir 1 * slotCoord k ζ)

/-- The height of the core at slot `k`, as a polynomial of the plane coordinate. -/
def heightAt (k : Fin 3) (ζ : ℂ) : ℝ := heightPoly (slotCoord k ζ)

/-- The cut-off of the strip of the band at slot `k`. -/
def bandAt (k : Fin 3) (ζ : ℂ) : ℝ :=
  step (162 / 100) (168 / 100) (slotCoord k ζ).re *
    (1 - step (355 / 100) (365 / 100) (slotCoord k ζ).re) *
      (1 - step ((222 / 100) ^ 2) ((230 / 100) ^ 2) ((slotCoord k ζ).im ^ 2))

/-- The values of the cut-off of a circle. -/
theorem ringAt_mem (k : Fin 3) (ζ : ℂ) : 0 ≤ ringAt k ζ ∧ ringAt k ζ ≤ 1 := ringWeight_mem _

/-- Where the cut-off of a circle is not zero. -/
theorem ringAt_support {k : Fin 3} {ζ : ℂ} (h : ringAt k ζ ≠ 0) :
    (192 / 100) ^ 2 ≤ Complex.normSq (slotCoord k ζ - 1) ∧
      Complex.normSq (slotCoord k ζ - 1) ≤ (208 / 100) ^ 2 := by
  have h' := ringWeight_support h
  rwa [conj_slotDir_mul_cancel] at h'

/-- The values of the cut-off of a band. -/
theorem bandAt_mem (k : Fin 3) (ζ : ℂ) : 0 ≤ bandAt k ζ ∧ bandAt k ζ ≤ 1 :=
  ⟨mul_nonneg (mul_nonneg (step_nonneg _ _ _) (sub_nonneg.2 (step_le_one _ _ _)))
      (sub_nonneg.2 (step_le_one _ _ _)),
    mul_le_one₀ (mul_le_one₀ (step_le_one _ _ _) (sub_nonneg.2 (step_le_one _ _ _))
      (sub_le_self _ (step_nonneg _ _ _))) (sub_nonneg.2 (step_le_one _ _ _))
      (sub_le_self _ (step_nonneg _ _ _))⟩

/-- Where the cut-off of a band is not zero. -/
theorem bandAt_support {k : Fin 3} {ζ : ℂ} (h : bandAt k ζ ≠ 0) :
    162 / 100 < (slotCoord k ζ).re ∧ (slotCoord k ζ).re < 365 / 100 ∧
      |(slotCoord k ζ).im| < 230 / 100 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    exact h (by rw [bandAt, step_of_le (by norm_num) (not_lt.1 hc)]; ring)
  · by_contra hc
    exact h (by rw [bandAt, step_of_ge (a := (355 / 100 : ℝ)) (by norm_num) (not_lt.1 hc)]; ring)
  · by_contra hc
    refine h ?_
    have h2 : (230 / 100 : ℝ) ^ 2 ≤ (slotCoord k ζ).im ^ 2 := by
      rw [← sq_abs (slotCoord k ζ).im]
      exact pow_le_pow_left₀ (by norm_num) (not_lt.1 hc) 2
    rw [bandAt, step_of_ge (a := (222 / 100 : ℝ) ^ 2) (by norm_num) h2]
    ring

/-- On the strip of a band its cut-off is one, beyond `168/100` along the slot. -/
theorem bandAt_eq_one {k : Fin 3} {ζ : ℂ} (h : slotCoord k ζ ∈ band) : bandAt k ζ = 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [bandAt, step_of_ge (by norm_num) (by linarith), step_of_le (by norm_num) (by linarith),
    step_of_le (by norm_num)
      (show (slotCoord k ζ).im ^ 2 ≤ (222 / 100 : ℝ) ^ 2 by
        rw [← sq_abs (slotCoord k ζ).im]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2)]
  norm_num

/-- The cylinder at one slot stays short of the band at another. -/
theorem re_slotCoord_le_of_norm {j k : Fin 3} (hjk : j ≠ k) {ζ : ℂ}
    (h : ‖slotCoord j ζ - 1‖ ≤ 21 / 10) : (slotCoord k ζ).re ≤ 8 / 5 := by
  have := re_of_mem_slotRot_endCylinder (sub_ne_zero.2 hjk)
    (q := ((0 : ℝ), slotCoord j ζ)) ⟨by norm_num, h⟩
  rw [slotCoord_eq j k]
  simpa [slotRot] using this

/-- Two different slots in the strip of a band and beyond it. -/
theorem re_slotCoord_le_of_bandAt {j k : Fin 3} (hjk : j ≠ k) {ζ : ℂ} (h : bandAt j ζ ≠ 0) :
    (slotCoord k ζ).re ≤ 5 / 4 := by
  obtain ⟨h1, -, h3⟩ := bandAt_support h
  rw [slotCoord_eq j k, slotDir_eq_cases]
  have hs : Real.sqrt 3 ≤ 17321 / 10000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hs0 := Real.sqrt_nonneg 3
  have hi := abs_le.1 h3.le
  have hne := sub_ne_zero.2 hjk
  generalize j - k = σ at hne ⊢
  fin_cases σ
  · exact absurd rfl hne
  · simp only [Complex.mul_re, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith [mul_le_mul_of_nonneg_left hi.1 hs0, mul_le_mul_of_nonneg_left hi.2 hs0]
  · simp only [Complex.mul_re, Fin.reduceFinMk, Matrix.cons_val]
    nlinarith [mul_le_mul_of_nonneg_left hi.1 hs0, mul_le_mul_of_nonneg_left hi.2 hs0]

/-- The cylinder of a slot, seen in its coordinate, where its circle is cut off. -/
theorem norm_le_of_ringAt {k : Fin 3} {ζ : ℂ} (h : ringAt k ζ ≠ 0) :
    ‖slotCoord k ζ - 1‖ ≤ 21 / 10 := by
  have h' := (ringAt_support h).2
  rw [← Complex.sq_norm] at h'
  exact (le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) h').trans (by norm_num)

/-- The band of one slot is off the circle of another. -/
theorem ringAt_eq_zero_of_bandAt {j k : Fin 3} (hjk : j ≠ k) {ζ : ℂ} (h : bandAt k ζ ≠ 0) :
    ringAt j ζ = 0 := by
  by_contra hr
  have := re_slotCoord_le_of_norm hjk (norm_le_of_ringAt hr)
  linarith [(bandAt_support h).1]

/-- The bands of two slots are apart. -/
theorem bandAt_eq_zero_of_bandAt {j k : Fin 3} (hjk : j ≠ k) {ζ : ℂ} (h : bandAt k ζ ≠ 0) :
    bandAt j ζ = 0 := by
  by_contra hr
  have := re_slotCoord_le_of_bandAt hjk hr
  linarith [(bandAt_support h).1]

/-- At a node the core at slot `k` is higher than the core at the next slot. -/
theorem heightAt_gap {k : Fin 3} {ζ : ℂ}
    (h : (192 / 100) ^ 2 ≤ Complex.normSq (slotCoord k ζ - 1) ∧
      Complex.normSq (slotCoord k ζ - 1) ≤ (208 / 100) ^ 2)
    (h' : (192 / 100) ^ 2 ≤ Complex.normSq (slotCoord (k + 1) ζ - 1) ∧
      Complex.normSq (slotCoord (k + 1) ζ - 1) ≤ (208 / 100) ^ 2) :
    42 / 100 ≤ heightAt k ζ - heightAt (k + 1) ζ := by
  have e : slotCoord (k + 1) ζ = conj (slotDir 1) * slotCoord k ζ := by
    simp only [slotCoord, slotDir_add, map_mul]
    ring
  rw [e] at h'
  rw [heightAt, heightAt, e]
  exact heightPoly_sub_nextHeight h.1 h.2 h'.1 h'.2

/-- A point of the tube at slot `k` in the coordinate of the slot. -/
theorem tube_slot_spec {k : Fin 3} {q : ℝ × ℂ} (hq : q ∈ tubeRegion) :
    |(slotRot k q).1 - heightAt k (slotRot k q).2| ≤ 8 / 100 ∧ |(slotRot k q).1| ≤ 31 / 100 ∧
      ringAt k (slotRot k q).2 = 1 ∧
      (192 / 100) ^ 2 ≤ Complex.normSq (slotCoord k (slotRot k q).2 - 1) ∧
      Complex.normSq (slotCoord k (slotRot k q).2 - 1) ≤ (208 / 100) ^ 2 ∧
      ‖slotCoord k (slotRot k q).2 - 1‖ ≤ 21 / 10 := by
  obtain ⟨t1, t2, t3⟩ := heightPoly_tube hq
  obtain ⟨b1, -, b3⟩ := tubeRegion_bounds hq
  rw [heightAt, slotCoord_slotRot]
  refine ⟨t1, b1, ?_, le_trans (by norm_num) t2, t3.trans (by norm_num), by linarith⟩
  rw [ringAt, slotCoord_slotRot, ringWeight, conj_slotDir_mul_cancel,
    step_of_ge (by norm_num) t2, step_of_le (by norm_num) t3]
  norm_num

/-- The rise of slot `1`, as a number between `0` and `1`. -/
def riseAt (p : ℝ × ℂ) : ℝ :=
  bandAt 1 p.2 * step (-(12 / 10)) (-1) p.1 +
    (1 - bandAt 1 p.2) * (ringAt 1 p.2 * step (-(15 / 100)) (-(8 / 100)) (p.1 - heightAt 1 p.2))

/-- The fall of slot `2`, as a number between `0` and `1`. -/
def fallAt (p : ℝ × ℂ) : ℝ :=
  bandAt 2 p.2 * (1 - step 1 (12 / 10) p.1) +
    (1 - bandAt 2 p.2) *
      (ringAt 2 p.2 * (1 - step (8 / 100) (15 / 100) (p.1 - heightAt 2 p.2)))

/-- The displacement which makes the layers, cut off at the height `C`. -/
def layerShift (C : ℝ) (p : ℝ × ℂ) : ℝ :=
  2 * (riseAt p * (1 - step 4 C p.1)) - 2 * (fallAt p * step (-C) (-4) p.1)

/-- The rise takes values in the unit interval. -/
theorem riseAt_mem (p : ℝ × ℂ) : 0 ≤ riseAt p ∧ riseAt p ≤ 1 := by
  obtain ⟨a, a'⟩ := bandAt_mem 1 p.2
  obtain ⟨b, b'⟩ := ringAt_mem 1 p.2
  have c := step_nonneg (-(12 / 10)) (-1) p.1
  have c' := step_le_one (-(12 / 10)) (-1) p.1
  have d := step_nonneg (-(15 / 100)) (-(8 / 100)) (p.1 - heightAt 1 p.2)
  have d' := step_le_one (-(15 / 100)) (-(8 / 100)) (p.1 - heightAt 1 p.2)
  have hbd : ringAt 1 p.2 * step (-(15 / 100)) (-(8 / 100)) (p.1 - heightAt 1 p.2) ≤ 1 :=
    mul_le_one₀ b' d d'
  refine ⟨add_nonneg (mul_nonneg a c) (mul_nonneg (sub_nonneg.2 a') (mul_nonneg b d)), ?_⟩
  unfold riseAt
  nlinarith [mul_le_mul_of_nonneg_left c' a, mul_le_mul_of_nonneg_left hbd (sub_nonneg.2 a')]

/-- The fall takes values in the unit interval. -/
theorem fallAt_mem (p : ℝ × ℂ) : 0 ≤ fallAt p ∧ fallAt p ≤ 1 := by
  obtain ⟨a, a'⟩ := bandAt_mem 2 p.2
  obtain ⟨b, b'⟩ := ringAt_mem 2 p.2
  have c := step_nonneg 1 (12 / 10) p.1
  have c' := step_le_one 1 (12 / 10) p.1
  have d := step_nonneg (8 / 100) (15 / 100) (p.1 - heightAt 2 p.2)
  have d' := step_le_one (8 / 100) (15 / 100) (p.1 - heightAt 2 p.2)
  have hbd : ringAt 2 p.2 * (1 - step (8 / 100) (15 / 100) (p.1 - heightAt 2 p.2)) ≤ 1 :=
    mul_le_one₀ b' (sub_nonneg.2 d') (by linarith)
  refine ⟨add_nonneg (mul_nonneg a (sub_nonneg.2 c'))
    (mul_nonneg (sub_nonneg.2 a') (mul_nonneg b (sub_nonneg.2 d'))), ?_⟩
  unfold fallAt
  nlinarith [mul_le_mul_of_nonneg_left (show 1 - step 1 (12 / 10) p.1 ≤ 1 by linarith) a,
    mul_le_mul_of_nonneg_left hbd (sub_nonneg.2 a')]

/-- The cut-offs of the slots are smooth. -/
theorem contDiff_cutoffs (k : Fin 3) :
    ContDiff ℝ ∞ (ringAt k) ∧ ContDiff ℝ ∞ (bandAt k) ∧ ContDiff ℝ ∞ (heightAt k) := by
  have hc : ContDiff ℝ ∞ (slotCoord k) := contDiff_const.mul contDiff_id
  have hz : ContDiff ℝ ∞ fun ζ => conj (slotDir 1) * (slotDir 1 * slotCoord k ζ) - 1 :=
    (contDiff_const.mul (contDiff_const.mul hc)).sub contDiff_const
  have hn : ContDiff ℝ ∞
      fun ζ => Complex.normSq (conj (slotDir 1) * (slotDir 1 * slotCoord k ζ) - 1) := by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.comp hz).mul (Complex.reCLM.contDiff.comp hz)).add
      ((Complex.imCLM.contDiff.comp hz).mul (Complex.imCLM.contDiff.comp hz))
  have hre : ContDiff ℝ ∞ fun ζ => (slotCoord k ζ).re := Complex.reCLM.contDiff.comp hc
  have him : ContDiff ℝ ∞ fun ζ => (slotCoord k ζ).im := Complex.imCLM.contDiff.comp hc
  exact ⟨((contDiff_step _ _).comp hn).mul (contDiff_const.sub ((contDiff_step _ _).comp hn)),
    (((contDiff_step _ _).comp hre).mul (contDiff_const.sub ((contDiff_step _ _).comp hre))).mul
      (contDiff_const.sub ((contDiff_step _ _).comp (him.pow 2))),
    ((Complex.imCLM.contDiff.comp ((hc.sub contDiff_const).pow 3)).neg).div_const _⟩

/-- The displacement is smooth. -/
theorem contDiff_layerShift (C : ℝ) : ContDiff ℝ ∞ (layerShift C) := by
  obtain ⟨r1, b1, h1⟩ := contDiff_cutoffs 1
  obtain ⟨r2, b2, h2⟩ := contDiff_cutoffs 2
  have A1 : ContDiff ℝ ∞ riseAt := ((b1.comp contDiff_snd).mul
      ((contDiff_step _ _).comp contDiff_fst)).add
    ((contDiff_const.sub (b1.comp contDiff_snd)).mul ((r1.comp contDiff_snd).mul
      ((contDiff_step _ _).comp (contDiff_fst.sub (h1.comp contDiff_snd)))))
  have A2 : ContDiff ℝ ∞ fallAt := ((b2.comp contDiff_snd).mul
      (contDiff_const.sub ((contDiff_step _ _).comp contDiff_fst))).add
    ((contDiff_const.sub (b2.comp contDiff_snd)).mul ((r2.comp contDiff_snd).mul
      (contDiff_const.sub ((contDiff_step _ _).comp (contDiff_fst.sub (h2.comp contDiff_snd))))))
  exact (contDiff_const.mul (A1.mul (contDiff_const.sub
    ((contDiff_step _ _).comp contDiff_fst)))).sub
      (contDiff_const.mul (A2.mul ((contDiff_step _ _).comp contDiff_fst)))

/-- For some height of the cut-off the displacement has slope more than `-1` along the vertical. -/
theorem exists_cutHeight :
    ∃ C : ℝ, 8 < C ∧ ∀ h ζ, -1 < deriv (fun r => layerShift C (r, ζ)) h := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x, deriv Real.smoothTransition x ≤ B := by
    have hc : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max B 0, fun x => ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (le_abs_self _).trans ((hB x hx).trans (le_max_left _ _))
    · refine le_max_of_le_right (le_of_eq ?_)
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
          (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy =>
            Real.smoothTransition.zero_of_nonpos (le_of_lt hy)), deriv_const]
      · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
          (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy =>
            Real.smoothTransition.one_of_one_le (le_of_lt hy)), deriv_const]
  have hB0 : 0 ≤ B := le_trans (Monotone.deriv_nonneg
    Real.smoothTransition.monotone (x := 0)) (hB 0)
  refine ⟨4 + 10 * (B + 1), by linarith, fun h ζ => ?_⟩
  set C := 4 + 10 * (B + 1) with hC
  have hstep : ∀ a b r : ℝ, a < b → deriv (step a b) r ≤ B / (b - a) := fun a b r hab => by
    have hd : HasDerivAt (step a b)
        (deriv Real.smoothTransition ((r - a) / (b - a)) * (1 / (b - a))) r :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
          _).hasDerivAt.comp r
        (((hasDerivAt_id' r).sub_const a).div_const (b - a))
    rw [hd.deriv, mul_one_div]
    exact div_le_div_of_nonneg_right (hB _) (sub_pos.2 hab).le
  -- the two products
  have key : ∀ {A : ℝ → ℝ} {A' c c' : ℝ} {cut : ℝ → ℝ}, HasDerivAt A A' h → 0 ≤ A' →
      HasDerivAt cut c' h → cut h = c → 0 ≤ c → 0 ≤ A h → A h ≤ 1 → -(1 / 10) ≤ c' →
      ∃ d, HasDerivAt (fun r => A r * cut r) d h ∧ -(1 / 10) ≤ d := by
    intro A A' c c' cut hA hA' hcut hc hc0 h0 h1 hc'
    refine ⟨_, hA.mul hcut, ?_⟩
    rw [hc]
    nlinarith [mul_nonneg hA' hc0, mul_le_mul_of_nonneg_left hc' h0]
  obtain ⟨a, a'⟩ := bandAt_mem 1 ζ
  obtain ⟨b, -⟩ := ringAt_mem 1 ζ
  obtain ⟨a2, a2'⟩ := bandAt_mem 2 ζ
  obtain ⟨b2, -⟩ := ringAt_mem 2 ζ
  have hR := ((hasDerivAt_step (-(12 / 10)) (-1) h).const_mul (bandAt 1 ζ)).add
    ((((hasDerivAt_step (-(15 / 100)) (-(8 / 100)) (h - heightAt 1 ζ)).comp h
      ((hasDerivAt_id' h).sub_const (heightAt 1 ζ))).const_mul (ringAt 1 ζ)).const_mul
        (1 - bandAt 1 ζ))
  have hF := (((hasDerivAt_step 1 (12 / 10) h).const_sub 1).const_mul (bandAt 2 ζ)).add
    (((((hasDerivAt_step (8 / 100) (15 / 100) (h - heightAt 2 ζ)).comp h
      ((hasDerivAt_id' h).sub_const (heightAt 2 ζ))).const_sub 1).const_mul (ringAt 2 ζ)).const_mul
        (1 - bandAt 2 ζ))
  obtain ⟨d1, hd1, hd1'⟩ := key (A := fun r => riseAt (r, ζ)) hR
    (add_nonneg (mul_nonneg a (deriv_step_nonneg (by norm_num) _))
      (mul_nonneg (sub_nonneg.2 a') (mul_nonneg b (mul_nonneg
        (deriv_step_nonneg (by norm_num) _) zero_le_one))))
    ((hasDerivAt_step 4 C h).const_sub 1) rfl (sub_nonneg.2 (step_le_one _ _ _))
    (riseAt_mem (h, ζ)).1 (riseAt_mem (h, ζ)).2 (by
      have := hstep 4 C h (by linarith)
      have h5 : B / (C - 4) ≤ 1 / 10 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith)
  obtain ⟨d2, hd2, hd2'⟩ := key (A := fun r => -fallAt (r, ζ) + 1) ((hF.neg).add_const 1)
    (by
      have e1 := mul_nonneg a2 (deriv_step_nonneg (show (1 : ℝ) < 12 / 10 by norm_num) h)
      have e2 := mul_nonneg (sub_nonneg.2 a2') (mul_nonneg b2
        (deriv_step_nonneg (show (8 / 100 : ℝ) < 15 / 100 by norm_num) (h - heightAt 2 ζ)))
      linarith)
    (hasDerivAt_step (-C) (-4) h) rfl (step_nonneg _ _ _)
    (by linarith [(fallAt_mem (h, ζ)).2]) (by linarith [(fallAt_mem (h, ζ)).1])
    (by linarith [deriv_step_nonneg (show -C < -4 by linarith) h])
  have hfun : (fun r => layerShift C (r, ζ)) = fun r =>
      2 * (riseAt (r, ζ) * (1 - step 4 C r)) +
        2 * ((-fallAt (r, ζ) + 1) * step (-C) (-4) r) - 2 * step (-C) (-4) r := by
    funext r
    simp only [layerShift]
    ring
  have htot := ((hd1.const_mul 2).add (hd2.const_mul 2)).sub
    ((hasDerivAt_step (-C) (-4) h).const_mul 2)
  rw [hfun, HasDerivAt.deriv (f := fun r => 2 * (riseAt (r, ζ) * (1 - step 4 C r)) +
    2 * ((-fallAt (r, ζ) + 1) * step (-C) (-4) r) - 2 * step (-C) (-4) r) htot]
  have h6 : deriv (step (-C) (-4)) h ≤ 1 / 10 := by
    refine (hstep (-C) (-4) h (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- Where no cut-off of slots `1` and `2` is felt the displacement vanishes. -/
theorem layerShift_eq_zero {C : ℝ} {p : ℝ × ℂ} (h1 : ringAt 1 p.2 = 0) (h2 : ringAt 2 p.2 = 0)
    (h3 : bandAt 1 p.2 = 0) (h4 : bandAt 2 p.2 = 0) : layerShift C p = 0 := by
  simp [layerShift, riseAt, fallAt, h1, h2, h3, h4]

/-- The tube and the band of slot `1` rise by `2`. -/
theorem layerShift_rise {C : ℝ} (hC : 8 < C) {q : ℝ × ℂ}
    (hq : q ∈ tubeRegion ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) :
    layerShift C (slotRot 1 q) = 2 := by
  set p := slotRot 1 q with hp
  have hc : slotCoord 1 p.2 = q.2 := slotCoord_slotRot 1 q
  rcases hq with hq | ⟨hh, hb⟩
  · obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tube_slot_spec (k := 1) hq
    rw [← hp] at t1 t2 t3 t4 t5 t6
    have hb2 : bandAt 2 p.2 = 0 := by
      by_contra hb
      linarith [(bandAt_support hb).1, re_slotCoord_le_of_norm (show (1 : Fin 3) ≠ 2 by decide) t6]
    have hr1 : riseAt p = 1 := by
      rw [riseAt, step_of_ge (by norm_num) (by linarith [(abs_le.1 t2).1]),
        step_of_ge (by norm_num) (by linarith [(abs_le.1 t1).1]), t3]
      ring
    have hf : fallAt p = 0 := by
      by_cases hr : ringAt 2 p.2 = 0
      · simp [fallAt, hb2, hr]
      · have hg := heightAt_gap (k := 1) ⟨t4, t5⟩ (ringAt_support (k := (1 : Fin 3) + 1) hr)
        rw [show (1 : Fin 3) + 1 = 2 by decide] at hg
        rw [fallAt, hb2, step_of_ge (a := (8 / 100 : ℝ)) (by norm_num)
          (by linarith [(abs_le.1 t1).1])]
        ring
    rw [layerShift, hr1, hf, step_of_le (a := 4) (by linarith) (by linarith [(abs_le.1 t2).2])]
    ring
  · have hb1 : bandAt 1 p.2 = 1 := bandAt_eq_one (hc ▸ hb)
    have hne : bandAt 1 p.2 ≠ 0 := hb1.symm ▸ one_ne_zero
    have hh' : |p.1| ≤ 95 / 100 := hh
    rw [layerShift, riseAt, fallAt, hb1, ringAt_eq_zero_of_bandAt (j := 2) (by decide) hne,
      bandAt_eq_zero_of_bandAt (j := 2) (by decide) hne,
      step_of_ge (b := -1) (by norm_num) (by linarith [(abs_le.1 hh').1]),
      step_of_le (a := 4) (by linarith) (by linarith [(abs_le.1 hh').2])]
    ring

/-- The tube and the band of slot `2` fall by `2`. -/
theorem layerShift_fall {C : ℝ} (hC : 8 < C) {q : ℝ × ℂ}
    (hq : q ∈ tubeRegion ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) :
    layerShift C (slotRot 2 q) = -2 := by
  set p := slotRot 2 q with hp
  have hc : slotCoord 2 p.2 = q.2 := slotCoord_slotRot 2 q
  rcases hq with hq | ⟨hh, hb⟩
  · obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tube_slot_spec (k := 2) hq
    rw [← hp] at t1 t2 t3 t4 t5 t6
    have hb1 : bandAt 1 p.2 = 0 := by
      by_contra hb
      linarith [(bandAt_support hb).1, re_slotCoord_le_of_norm (show (2 : Fin 3) ≠ 1 by decide) t6]
    have hf : fallAt p = 1 := by
      rw [fallAt, step_of_le (a := (1 : ℝ)) (by norm_num) (by linarith [(abs_le.1 t2).2]),
        step_of_le (by norm_num) (by linarith [(abs_le.1 t1).2]), t3]
      ring
    have hr1 : riseAt p = 0 := by
      by_cases hr : ringAt 1 p.2 = 0
      · simp [riseAt, hb1, hr]
      · have hg := heightAt_gap (k := 1) (ringAt_support hr)
          (show _ ∧ _ from by rw [show (1 : Fin 3) + 1 = 2 by decide]; exact ⟨t4, t5⟩)
        rw [show (1 : Fin 3) + 1 = 2 by decide] at hg
        rw [riseAt, hb1, step_of_le (a := -(15 / 100 : ℝ)) (by norm_num)
          (by linarith [(abs_le.1 t1).2])]
        ring
    rw [layerShift, hr1, hf, step_of_ge (b := -4) (by linarith) (by linarith [(abs_le.1 t2).1])]
    ring
  · have hb2 : bandAt 2 p.2 = 1 := bandAt_eq_one (hc ▸ hb)
    have hne : bandAt 2 p.2 ≠ 0 := hb2.symm ▸ one_ne_zero
    have hh' : |p.1| ≤ 95 / 100 := hh
    rw [layerShift, riseAt, fallAt, hb2, ringAt_eq_zero_of_bandAt (j := 1) (by decide) hne,
      bandAt_eq_zero_of_bandAt (j := 1) (by decide) hne,
      step_of_le (a := 1) (by norm_num) (by linarith [(abs_le.1 hh').2]),
      step_of_ge (b := -4) (by linarith) (by linarith [(abs_le.1 hh').1])]
    ring

/-- The tube of slot `0` follows the two layers. -/
theorem layerShift_root {C : ℝ} (hC : 8 < C) {q : ℝ × ℂ} (hq : q ∈ tubeRegion) :
    layerShift C q = 2 * ringAt 1 q.2 - 2 * ringAt 2 q.2 := by
  have h := tube_slot_spec (k := 0) hq
  simp only [slotRot, slotDir_zero, one_mul, Prod.mk.eta] at h
  obtain ⟨t1, t2, -, t4, t5, t6⟩ := h
  have hb : ∀ k : Fin 3, k ≠ 0 → bandAt k q.2 = 0 := fun k hk => by
    by_contra hb
    linarith [(bandAt_support hb).1, re_slotCoord_le_of_norm (Ne.symm hk) t6]
  have e1 : riseAt q = ringAt 1 q.2 := by
    by_cases hr : ringAt 1 q.2 = 0
    · simp [riseAt, hb 1 (by decide), hr]
    · have hg := heightAt_gap (k := 0) ⟨t4, t5⟩
        (ringAt_support (k := (0 : Fin 3) + 1) (by simpa using hr))
      rw [zero_add] at hg
      rw [riseAt, hb 1 (by decide), step_of_ge (b := -(8 / 100 : ℝ)) (by norm_num)
        (by linarith [(abs_le.1 t1).1])]
      ring
  have e2 : fallAt q = ringAt 2 q.2 := by
    by_cases hr : ringAt 2 q.2 = 0
    · simp [fallAt, hb 2 (by decide), hr]
    · have hg := heightAt_gap (k := 2) (ringAt_support hr)
        (show _ ∧ _ from by rw [show (2 : Fin 3) + 1 = 0 by decide]; exact ⟨t4, t5⟩)
      rw [show (2 : Fin 3) + 1 = 0 by decide] at hg
      rw [fallAt, hb 2 (by decide), step_of_le (a := (8 / 100 : ℝ)) (by norm_num)
        (by linarith [(abs_le.1 t1).2])]
      ring
  rw [layerShift, e1, e2, step_of_le (a := 4) (by linarith) (by linarith [(abs_le.1 t2).2]),
    step_of_ge (b := -4) (by linarith) (by linarith [(abs_le.1 t2).1])]
  ring

/-- The displacement is at most `4`. -/
theorem abs_layerShift_le (C : ℝ) (p : ℝ × ℂ) : |layerShift C p| ≤ 4 := by
  obtain ⟨a, a'⟩ := riseAt_mem p
  obtain ⟨b, b'⟩ := fallAt_mem p
  have c := step_nonneg 4 C p.1
  have c' := step_le_one 4 C p.1
  have d := step_nonneg (-C) (-4) p.1
  have d' := step_le_one (-C) (-4) p.1
  rw [layerShift, abs_le]
  constructor <;>
    nlinarith [mul_le_one₀ a' (sub_nonneg.2 c') (sub_le_self (1 : ℝ) c),
      mul_le_one₀ b' d d', mul_nonneg a (sub_nonneg.2 c'), mul_nonneg b d]

/-- Slot coordinates keep the distance to the centre of the node. -/
theorem norm_slotCoord (k : Fin 3) (ζ : ℂ) : ‖slotCoord k ζ‖ = ‖ζ‖ := by
  rw [slotCoord, norm_mul, Complex.norm_conj, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Points to the right of `17/10` are off every cut-off of slots `1` and `2`. -/
theorem cutoffs_eq_zero_of_re {k : Fin 3} (hk : k ≠ 0) {ζ : ℂ} (hζ : 17 / 10 ≤ ζ.re) :
    ringAt k ζ = 0 ∧ bandAt k ζ = 0 := by
  have h0 : slotCoord 0 ζ = ζ := by simp [slotCoord, slotDir_zero]
  constructor <;> by_contra h
  · have := re_slotCoord_le_of_norm hk (norm_le_of_ringAt h)
    rw [h0] at this
    linarith
  · have := re_slotCoord_le_of_bandAt hk h
    rw [h0] at this
    linarith

/-- **The layers at a node.**  A motion along the vertical lines, resting far away and to the
right of `17/10`, lifts the tube and the band of slot `1` by `2`, lowers those of slot `2` by `2`
and carries the tube of slot `0` above the first and below the second. -/
theorem exists_layerIsotopy :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      (∀ t p, (ψ.toFun t p).2 = p.2) ∧
      (∀ t p, |(ψ.toFun t p).1 - p.1| ≤ 4) ∧
      (∀ t p, 17 / 10 ≤ p.2.re → ψ.toFun t p = p) ∧
      (∀ q, (q ∈ tubeRegion ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) →
        ψ.toFun 1 (slotRot 1 q) = ((slotRot 1 q).1 + 2, (slotRot 1 q).2)) ∧
      (∀ q, (q ∈ tubeRegion ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) →
        ψ.toFun 1 (slotRot 2 q) = ((slotRot 2 q).1 - 2, (slotRot 2 q).2)) ∧
      ∀ q ∈ tubeRegion, ψ.toFun 1 q = (q.1 + 2 * ringAt 1 q.2 - 2 * ringAt 2 q.2, q.2) := by
  obtain ⟨C, hC, hslope⟩ := exists_cutHeight
  set S : Set (ℝ × ℂ) := Icc (-C) C ×ˢ Metric.closedBall (0 : ℂ) 6
  have hout : ∀ p ∉ S, layerShift C p = 0 := by
    intro p hp
    by_cases hh : p.1 ∈ Icc (-C) C
    · have hn : 6 < ‖p.2‖ := by
        by_contra hn
        exact hp ⟨hh, by simpa using not_lt.1 hn⟩
      have hr : ∀ k, ringAt k p.2 = 0 := fun k => by
        by_contra h
        have h2 := norm_le_norm_add_norm_sub' (slotCoord k p.2) 1
        rw [norm_slotCoord, norm_one] at h2
        linarith [norm_le_of_ringAt h, norm_sub_rev (slotCoord k p.2) 1]
      have hb : ∀ k, bandAt k p.2 = 0 := fun k => by
        by_contra h
        obtain ⟨h1, h2, h3⟩ := bandAt_support h
        have := Complex.norm_le_abs_re_add_abs_im (slotCoord k p.2)
        rw [norm_slotCoord, abs_of_pos (by linarith : 0 < (slotCoord k p.2).re)] at this
        linarith
      exact layerShift_eq_zero (hr 1) (hr 2) (hb 1) (hb 2)
    · rw [mem_Icc, not_and_or, not_le, not_le] at hh
      rcases hh with hh | hh
      · rw [layerShift, step_of_le (a := -C) (by linarith) hh.le,
          step_of_le (a := 4) (by linarith) (by linarith)]
        have h1 : riseAt p = 0 := by
          have habs : ∀ ζ : ℂ, ringAt 1 ζ ≠ 0 → |heightAt 1 ζ| ≤ 285 / 1000 := fun ζ h => by
            have := abs_nextHeight_le (ζ := slotDir 1 * slotCoord 1 ζ) h
            rwa [nextHeight, conj_slotDir_mul_cancel] at this
          rw [riseAt, step_of_le (by norm_num) (by linarith)]
          by_cases hr : ringAt 1 p.2 = 0
          · simp [hr]
          · rw [step_of_le (by norm_num) (by linarith [(abs_le.1 (habs _ hr)).1])]
            ring
        simp [h1]
      · rw [layerShift, step_of_ge (b := C) (by linarith) hh.le,
          step_of_ge (b := -4) (by linarith) (by linarith)]
        have h1 : fallAt p = 0 := by
          have habs : ∀ ζ : ℂ, ringAt 2 ζ ≠ 0 → |heightAt 2 ζ| ≤ 285 / 1000 := fun ζ h => by
            have := abs_nextHeight_le (ζ := slotDir 1 * slotCoord 2 ζ) h
            rwa [nextHeight, conj_slotDir_mul_cancel] at this
          rw [fallAt, step_of_ge (a := (1 : ℝ)) (by norm_num) (by linarith)]
          by_cases hr : ringAt 2 p.2 = 0
          · simp [hr]
          · rw [step_of_ge (a := (8 / 100 : ℝ)) (by norm_num)
              (by linarith [(abs_le.1 (habs _ hr)).2])]
            ring
        simp [h1]
  obtain ⟨ψ, -, hψ⟩ := SupportedIsotopy.exists_vertical (contDiff_layerShift C)
    (isCompact_Icc.prod (isCompact_closedBall 0 6)) hout hslope
  have h1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  refine ⟨ψ, fun t p => by rw [hψ], fun t p => ?_, fun t p hp => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_⟩
  · rw [hψ]
    simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one t)).trans
      (abs_layerShift_le C p)
  · rw [hψ, layerShift_eq_zero (cutoffs_eq_zero_of_re (by decide) hp).1
      (cutoffs_eq_zero_of_re (by decide) hp).1 (cutoffs_eq_zero_of_re (by decide) hp).2
      (cutoffs_eq_zero_of_re (by decide) hp).2, mul_zero, add_zero]
  · rw [hψ, h1, layerShift_rise hC hq, one_mul]
  · rw [hψ, h1, layerShift_fall hC hq]
    exact Prod.ext (by ring) rfl
  · rw [hψ, h1, layerShift_root hC hq]
    exact Prod.ext (by ring) rfl

end Clasper.RootedSlab
