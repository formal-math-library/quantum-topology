/-
Where the lines at the root of a node pass the holes and bands of the other two slots.
-/
import Canon.Lemmas.Clasper.NodeWinding
import Canon.Lemmas.Clasper.RootedSlab.NodeRegions
import Canon.Lemmas.Clasper.RootedSlab.RootLines

/-!
# The caps at a node

Seen from the slots `1` and `2` of a node, each of the straightened passes at the root goes either
through the hole or through the outside, and between two passes through a hole the line turns in
a cap below the layers at slot `1` and above them at slot `2`.  The caps lie over a compact disc
in the interior of the hole.

## Main definitions and results

* `Clasper.RootedSlab.capDisc`: the disc under the caps.
* `Clasper.RootedSlab.slotCoord_mem_capDisc_of_lt`, `slotCoord_mem_capDisc_of_gt`: the caps.
* `Clasper.RootedSlab.slotCoord_one_rootPass`, `slotCoord_two_rootPass`: the passes.
-/

open Set Function Metric
open scoped ComplexConjugate

noncomputable section

namespace Clasper.RootedSlab

open TreeSurgery

/-- The disc in the hole over which the caps lie. -/
def capDisc : Set ℂ := {z | ‖z - 1‖ ≤ 3 / 2 ∧ z.re ≤ 8 / 5}

/-- The disc under the caps is compact. -/
theorem isCompact_capDisc : IsCompact capDisc := by
  refine (isCompact_closedBall (1 : ℂ) (3 / 2)).of_isClosed_subset
    ((isClosed_le (f := fun z : ℂ => ‖z - 1‖) (by fun_prop) continuous_const).inter
      (isClosed_le Complex.continuous_re continuous_const)) fun z hz => ?_
  rw [mem_closedBall, dist_eq_norm]
  exact hz.1

/-- The open part of the hole lies in its interior. -/
theorem mem_interior_hole {z : ℂ} (h1 : ‖z - 1‖ < 19 / 10) (h2 : z.re < 17 / 10) :
    z ∈ interior hole :=
  interior_maximal (s := hole) (t := {z : ℂ | ‖z - 1‖ < 19 / 10} ∩ {z | z.re < 17 / 10})
    (fun _ hy => ⟨hy.1.le, hy.2.le⟩)
    ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt Complex.continuous_re continuous_const)) ⟨h1, h2⟩

/-- The disc under the caps lies in the interior of the hole. -/
theorem capDisc_subset_interior_hole : capDisc ⊆ interior hole := fun _ hz =>
  mem_interior_hole (by linarith [hz.1]) (by linarith [hz.2])

/-- The coordinate at slot `2` is the conjugate of that at slot `1` of the conjugate. -/
theorem slotCoord_two (ζ : ℂ) : slotCoord 2 ζ = conj (slotCoord 1 (conj ζ)) := by
  simp only [slotCoord, map_mul, Complex.conj_conj, conj_slotDir]
  rfl

/-- `circleSine` changes its sign under conjugation. -/
theorem circleSine_conj (ζ : ℂ) : circleSine (conj ζ) = -circleSine ζ := by
  rw [circleSine, circleSine, show conj ζ - 1 = conj (ζ - 1) by simp, ← map_pow,
    RCLike.norm_conj, Complex.conj_im]
  ring

/-- The coordinate at slot `1` of a point written about `1`. -/
theorem slotCoord_one_bounds (ζ : ℂ) :
    (slotCoord 1 ζ).re = -(1 + (ζ - 1).re) / 2 + Real.sqrt 3 / 2 * (ζ - 1).im ∧
      ‖slotCoord 1 ζ - 1‖ ^ 2 =
        ‖ζ - 1‖ ^ 2 + 3 + 3 * (ζ - 1).re - Real.sqrt 3 * (ζ - 1).im := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : slotDir 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
    rw [slotDir_eq_cases]
    rfl
  constructor
  · simp only [slotCoord, e, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  · rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [slotCoord, e, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linear_combination ((ζ.re ^ 2 + ζ.im ^ 2) / 4) * h3

/-- Next to the ring of slot `0`, where `circleSine` is less than `2/5`, a point over the hole of
slot `1` is over the disc under the caps. -/
theorem slotCoord_one_mem_capDisc {ζ : ℂ} (h1 : 39 / 20 ≤ ‖ζ - 1‖) (h2 : ‖ζ - 1‖ ≤ 103 / 50)
    (hs : circleSine ζ < 2 / 5) (hh : ‖slotCoord 1 ζ - 1‖ ≤ 19 / 10) :
    slotCoord 1 ζ ∈ capDisc := by
  obtain ⟨ere, eno⟩ := slotCoord_one_bounds ζ
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3a : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h3b : Real.sqrt 3 ≤ 1733 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  set a := (ζ - 1).re with ha
  set b := (ζ - 1).im with hb
  set ρ := ‖ζ - 1‖ with hρ
  have hρ2 : ρ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hρ, Complex.sq_norm, Complex.normSq_apply, ← ha, ← hb]
    ring
  have q1 := pow_le_pow_left₀ (by norm_num) h1 2
  have q2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have q3 := pow_le_pow_left₀ (norm_nonneg _) h2 3
  -- the projection on the line through the middle of the cap
  set x := -((Real.sqrt 3 * a - b) / 2) with hx
  have hL : 2 * Real.sqrt 3 * x = -(3 * a - Real.sqrt 3 * b) := by
    rw [hx]
    linear_combination -a * h3
  refine ⟨?_, ?_⟩
  · by_contra hcon
    have n1 := pow_le_pow_left₀ (norm_nonneg _) hh 2
    have n2 := pow_lt_pow_left₀ (not_le.1 hcon) (by norm_num) two_ne_zero
    have x1 : 92 / 100 ≤ x := by nlinarith
    have x2 : x ≤ 145 / 100 := by nlinarith
    have hcube : ((ζ - 1) ^ 3).im = 3 * a ^ 2 * b - b ^ 3 := by
      simp only [ha, hb, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
      ring
    have hkey : x * (3 * ρ ^ 2 - 4 * x ^ 2) = -(3 * a ^ 2 * b - b ^ 3) := by
      rw [hρ2, hx]
      linear_combination (a ^ 3 * Real.sqrt 3 / 2 - 3 * a ^ 2 * b / 2) * h3
    have hbig : (4 : ℝ) ≤ x * (3 * ρ ^ 2 - 4 * x ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 x1) (sub_nonneg.2 x2)]
    rw [circleSine, hcube, div_lt_iff₀ (pow_pos (by linarith) 3)] at hs
    linarith
  · have hab : -a + Real.sqrt 3 * b ≤ 2 * ρ := by
      nlinarith [norm_nonneg (ζ - 1), sq_nonneg (Real.sqrt 3 * a + b)]
    rw [ere]
    linarith

/-- **The caps at slot `1`.**  Below the layers the straightened lines are over the hole of
slot `1` only over the disc under the caps. -/
theorem slotCoord_mem_capDisc_of_lt {p : ℝ × ℂ} (hp : p ∈ capRegion) (hh : p.1 < -(7 / 2))
    (hw : slotCoord 1 p.2 ∈ hole) : slotCoord 1 p.2 ∈ capDisc :=
  slotCoord_one_mem_capDisc hp.1 hp.2.1 (hp.2.2.2.1 hh) hw.1

/-- **The caps at slot `2`.**  Above the layers the straightened lines are over the hole of
slot `2` only over the disc under the caps. -/
theorem slotCoord_mem_capDisc_of_gt {p : ℝ × ℂ} (hp : p ∈ capRegion) (hh : 7 / 2 < p.1)
    (hw : slotCoord 2 p.2 ∈ hole) : slotCoord 2 p.2 ∈ capDisc := by
  have hn : ∀ z : ℂ, ‖conj z - 1‖ = ‖z - 1‖ := fun z => by
    rw [show conj z - 1 = conj (z - 1) by simp, RCLike.norm_conj]
  obtain ⟨h1, h2⟩ := hw
  rw [slotCoord_two] at h1 h2 ⊢
  rw [hn] at h1
  have h := slotCoord_one_mem_capDisc (ζ := conj p.2) (by rw [hn]; exact hp.1)
    (by rw [hn]; exact hp.2.1) (by rw [circleSine_conj]; linarith [hp.2.2.2.2 hh]) h1
  exact ⟨by rw [hn]; exact h.1, by rw [Complex.conj_re]; exact h.2⟩

/-! ### The passes -/

/-- The foot of a pass as a point about `1`. -/
theorem rootPass_eq (k : Fin 3) (X : ℝ) :
    rootPass k X = 1 + ((2 + loopRadius X / 20 : ℝ) : ℂ) *
      ![⟨-1 / 2, Real.sqrt 3 / 2⟩, -1, ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩] k := by
  rw [rootPass, loopArc]
  congr 2
  refine Complex.ext ?_ ?_ <;>
    rw [show ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) = ⟨Real.cos t, Real.sin t⟩ from fun t =>
      Complex.ext (Complex.exp_ofReal_mul_I_re t) (Complex.exp_ofReal_mul_I_im t)] <;>
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  all_goals norm_num
  all_goals first
    | (rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
       norm_num [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three])
    | (rw [show (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi by ring]
       norm_num [Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
       rfl)

/-- The passes are to the left of `33/20`. -/
theorem rootPass_re_le {X : ℝ} (hX : X ∈ Icc (3 : ℝ) (7 / 2)) (k : Fin 3) :
    (rootPass k X).re ≤ 0 := by
  obtain ⟨r1, r2⟩ := loopRadius_bounds (X := X) ⟨by linarith [hX.1], by linarith [hX.2]⟩
  rw [rootPass_eq, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
  fin_cases k <;> simp <;> linarith

/-- The passes seen from slot `1`: the first two through the hole, the last outside. -/
theorem slotCoord_one_rootPass {X : ℝ} (hX : X ∈ Icc (3 : ℝ) (7 / 2)) (k : Fin 3) :
    if k = 2 then slotCoord 1 (rootPass k X) ∈ outer
    else slotCoord 1 (rootPass k X) ∈ interior hole := by
  obtain ⟨r1, r2⟩ := loopRadius_bounds (X := X) ⟨by linarith [hX.1], by linarith [hX.2]⟩
  set R := 2 + loopRadius X / 20 with hR
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨ere, eno⟩ := slotCoord_one_bounds (rootPass k X)
  rw [rootPass_eq, ← hR, add_sub_cancel_left, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    at ere eno
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at eno
  rw [hR, ← rootPass_eq, ← hR] at ere eno
  have hv : ∀ j : Fin 3, ‖![(⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ), -1,
      ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩] j‖ = 1 := fun j => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    fin_cases j <;> simp <;> linear_combination h3 / 4
  rw [hv, mul_one] at eno
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · rw [if_neg (by decide)]
    simp at ere eno
    refine mem_interior_hole ?_ (by rw [ere]; nlinarith)
    nlinarith [norm_nonneg (slotCoord 1 (rootPass 0 X) - 1)]
  · rw [if_neg (by decide)]
    simp at ere eno
    refine mem_interior_hole ?_ (by rw [ere]; nlinarith)
    nlinarith [norm_nonneg (slotCoord 1 (rootPass 1 X) - 1)]
  · rw [if_pos rfl]
    simp at ere eno
    refine ⟨?_, fun hb => ?_⟩
    · nlinarith [norm_nonneg (slotCoord 1 (rootPass 2 X) - 1)]
    · nlinarith [hb.1]

/-- Conjugation keeps the open part of the hole and the outside. -/
theorem conj_mem_interior_hole_or_outer {z : ℂ} :
    (z ∈ interior hole → conj z ∈ interior hole) ∧ (z ∈ outer → conj z ∈ outer) := by
  have hn : ∀ z : ℂ, ‖conj z - 1‖ = ‖z - 1‖ := fun z => by
    rw [show conj z - 1 = conj (z - 1) by simp, RCLike.norm_conj]
  refine ⟨fun h => ?_, fun h => ⟨by rw [hn]; exact h.1, fun hb => h.2 ?_⟩⟩
  · refine interior_maximal (s := hole) (t := conj ⁻¹' interior hole) (fun y hy => ?_)
      (isOpen_interior.preimage Complex.continuous_conj)
      (show conj (conj z) ∈ interior hole by rwa [Complex.conj_conj])
    obtain ⟨a, b⟩ := interior_subset hy
    exact ⟨by rwa [hn] at a, by rwa [Complex.conj_re] at b⟩
  · obtain ⟨a, b, c⟩ := hb
    exact ⟨by rwa [Complex.conj_re] at a, by rwa [Complex.conj_re] at b,
      by rwa [Complex.conj_im, abs_neg] at c⟩

/-- The passes seen from slot `2`: the first outside, the last two through the hole. -/
theorem slotCoord_two_rootPass {X : ℝ} (hX : X ∈ Icc (3 : ℝ) (7 / 2)) (k : Fin 3) :
    if k = 0 then slotCoord 2 (rootPass k X) ∈ outer
    else slotCoord 2 (rootPass k X) ∈ interior hole := by
  have e : conj (rootPass k X) = rootPass (2 - k) X := by
    rw [rootPass_eq, rootPass_eq, map_add, map_one, map_mul, Complex.conj_ofReal]
    fin_cases k <;> simp [Complex.ext_iff]
  have h := slotCoord_one_rootPass hX (2 - k)
  rw [slotCoord_two, e]
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    exact conj_mem_interior_hole_or_outer.2 (by simpa using h)
  · rw [if_neg hk]
    rw [if_neg (fun hc => hk (sub_eq_self.1 hc))] at h
    exact conj_mem_interior_hole_or_outer.1 h

/-! ### The other two slots -/

/-- The band turned to another slot is outside the disc and band of a slot. -/
theorem slotDir_mul_mem_outer {n : Fin 3} (hn : n ≠ 0) {v : ℂ} (hv : v ∈ band) :
    slotDir n * v ∈ outer := by
  refine ⟨?_, fun hb => ?_⟩
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h4 : Real.sqrt 3 ^ 2 * (v.re ^ 2 + v.im ^ 2) = 3 * (v.re ^ 2 + v.im ^ 2) := by rw [h3]
    have key : (21 / 10 : ℝ) ^ 2 < ‖slotDir n * v - 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, slotDir_eq_cases]
      obtain rfl | rfl : n = 1 ∨ n = 2 := by revert hn; revert n; decide
      all_goals
        simp
        nlinarith [hv.1, sq_nonneg (v.im - Real.sqrt 3 / 2), sq_nonneg (v.im + Real.sqrt 3 / 2)]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) key
  · linarith [hb.1, re_slotDir_mul_lt hn hv]

end Clasper.RootedSlab
