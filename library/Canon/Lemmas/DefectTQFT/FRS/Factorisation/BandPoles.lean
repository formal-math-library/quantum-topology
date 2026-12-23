/-
The band of a circle read near the poles of the sheet cut along it.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandSqueeze
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheetPart

/-!
# The band near the poles

The squeeze of the outside of the middle of a band onto the caps sends the edge `|a| = 1` to the
circles of the radii `ρ b` around the poles, the heights between `1/2` and `1` into them, the
angle kept, and the rest of the sheet outside them.

## Main results

* `DefectTQFT.FRS.CircleCut.exists_capDisc_squeezeMap`: the heights up to the edge.
* `DefectTQFT.FRS.CircleCut.squeezeMap_ne_capDisc`, `DefectTQFT.FRS.CircleCut.rest_ne_capDisc`:
  the others.
-/

open CategoryTheory Set Metric Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε r : ℝ} {ρ : Bool → ℝ}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

theorem norm_smul_dir {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : ‖c • Net.dir t‖ = c := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  simp [Net.dir, EuclideanSpace.norm_eq]

namespace CircleCut

variable (Y : CircleCut X f ε i j i' j' φ φ')

/-- Up to the edge the heights go into the discs at the poles, the edge onto their circles. -/
theorem exists_capDisc_squeezeMap (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hρ : ∀ b, ρ b ∈ Ioc 0 (1 / 2)) {q : ℝ × ℝ} (h1 : 1 / 2 < |q.2|) (h2 : |q.2| ≤ 1) :
    ∃ w : EuclideanSpace ℝ (Fin 2), Y.squeezeMap r ρ q = Y.capDisc (decide (q.2 < 0)) w ∧
      w = ‖w‖ • Net.dir q.1 ∧ ‖w‖ ≤ ρ (decide (q.2 < 0)) ∧
      (‖w‖ = ρ (decide (q.2 < 0)) ↔ |q.2| = 1) := by
  obtain ⟨hlt, -⟩ := squeezeHeight_bounds hf hr hr3 hρ h1 (by linarith)
  set h := squeezeHeight r ρ q.2 with hh
  set b := decide (q.2 < 0) with hb
  have key : h = side b * -squeezeHalf r (ρ b) |q.2| := by
    rcases lt_or_ge q.2 0 with ha | ha
    · rw [hb, decide_eq_true ha, hh, squeezeHeight_of_nonpos ha.le, abs_of_neg ha]
      simp [side]
    · have ha' : 0 < q.2 := lt_of_le_of_ne ha fun e => by simp [← e] at h1; linarith
      rw [hb, decide_eq_false ha.not_gt, hh, squeezeHeight_of_pos ha', abs_of_pos ha']
      simp [side]
  have hmono := strictMonoOn_squeezeHalf hr (hρ b).1 (hρ b).2
  set s := √(1 - ρ b ^ 2) with hs
  have hs1 := sqrt_one_sub_sq_bounds (hρ b).1 (hρ b).2
  have hle : squeezeHalf r (ρ b) |q.2| ≤ -s := by
    rw [hs, ← squeezeHalf_one (r := r)]
    exact hmono.monotoneOn h1 (by norm_num : (1 : ℝ) / 2 < 1) h2
  have hpos : 0 ≤ 1 - h ^ 2 := (one_sub_sq_pos hlt).le
  have habs : h ^ 2 = squeezeHalf r (ρ b) |q.2| ^ 2 := by
    rw [key, mul_pow, pow_two (side b), side_mul_self, one_mul, neg_sq]
  refine ⟨√(1 - h ^ 2) • Net.dir q.1, ?_, by rw [norm_smul_dir (sqrt_nonneg _)], ?_, ?_⟩
  · have hsq : (√(1 - h ^ 2) * cos q.1) ^ 2 + (√(1 - h ^ 2) * sin q.1) ^ 2 = 1 - h ^ 2 := by
      rw [mul_pow, mul_pow, sq_sqrt hpos]
      linear_combination (1 - h ^ 2) * sin_sq_add_cos_sq q.1
    refine congrArg (Y.cap b) (Prod.ext (by simp [annulusPoint, capPoint, Net.dir, hh])
      (Prod.ext (by simp [annulusPoint, capPoint, Net.dir, hh]) ?_))
    simp only [annulusPoint, capPoint, Net.dir, PiLp.smul_apply, smul_eq_mul]
    simp
    rw [hsq, sub_sub_cancel, ← hh, Real.sqrt_sq_eq_abs,
      key, abs_mul, show |side b| = 1 by cases b <;> simp [side], one_mul,
      abs_of_nonneg (show 0 ≤ -squeezeHalf r (ρ b) |q.2| by linarith [sqrt_nonneg (1 - ρ b ^ 2)])]
  · rw [norm_smul_dir (sqrt_nonneg _), Real.sqrt_le_left (hρ b).1.le, habs]
    nlinarith [sq_sqrt (show 0 ≤ 1 - ρ b ^ 2 by nlinarith [(hρ b).1, (hρ b).2])]
  · rw [norm_smul_dir (sqrt_nonneg _), Real.sqrt_eq_iff_eq_sq hpos (hρ b).1.le, habs]
    constructor
    · intro e
      refine hmono.injOn h1 (by norm_num : (1 : ℝ) / 2 < 1) ?_
      rw [squeezeHalf_one, ← hs]
      nlinarith [sq_sqrt (show 0 ≤ 1 - ρ b ^ 2 by nlinarith [(hρ b).1, (hρ b).2])]
    · intro e
      rw [e, squeezeHalf_one, neg_sq, sq_sqrt (by nlinarith [(hρ b).1, (hρ b).2]), sub_sub_cancel]

/-- Beyond the edge the heights stay out of the discs at the poles. -/
theorem squeezeMap_ne_capDisc (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hρ : ∀ b, ρ b ∈ Ioc 0 (1 / 2)) {q : ℝ × ℝ} (h1 : 1 ≤ |q.2|) (h2 : |q.2| < 3) {b : Bool}
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ < ρ b) : Y.squeezeMap r ρ q ≠ Y.capDisc b w := by
  intro e
  have hw1 : w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_ball_zero_iff.2 (by linarith [(hρ b).2])
  obtain ⟨hb, hp⟩ := Y.cap_injective _ _ _ _ (squeezeMap_mem hf hr hr3 hρ (by linarith) h2)
    (capPoint_mem_sphereCap hf.width.1 hw1) e
  have hh : squeezeHeight r ρ q.2 = side b * √(1 - (w 0 ^ 2 + w 1 ^ 2)) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp
  have hn : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, sq_sqrt (by positivity)]
    simp
  have hgt : √(1 - ρ b ^ 2) < √(1 - (w 0 ^ 2 + w 1 ^ 2)) := by
    rw [hn]
    exact sqrt_lt_sqrt (by nlinarith [(hρ b).1, (hρ b).2]) (by nlinarith [norm_nonneg w])
  have hmono := (strictMonoOn_squeezeHalf hr (hρ b).1 (hρ b).2).monotoneOn
    (by norm_num : (1 : ℝ) / 2 < 1) (show (1 : ℝ) / 2 < |q.2| by linarith) h1
  rw [squeezeHalf_one] at hmono
  rcases lt_or_ge q.2 0 with ha | ha
  · rw [decide_eq_true ha] at hb
    subst hb
    rw [squeezeHeight_of_nonpos ha.le] at hh
    rw [abs_of_neg ha] at hmono
    simp [side] at hh
    linarith
  · have ha' : 0 < q.2 := lt_of_le_of_ne ha fun e => by simp [← e] at h1; linarith
    rw [decide_eq_false ha.not_gt] at hb
    subst hb
    rw [squeezeHeight_of_pos ha'] at hh
    rw [abs_of_pos ha'] at hmono
    simp [side] at hh
    linarith

/-- The rest misses the open caps over the sphere away from the circle. -/
theorem rest_ne_capDisc (hf : IsCircleCollar X f ε) {x : X.carrier} (hx : x ∉ f '' equator)
    {b : Bool} {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ < 1) :
    Y.rest x ≠ Y.capDisc b w := by
  intro e
  have hw1 : w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := mem_ball_zero_iff.2 hw
  have h := ((Y.overlap x hx b _ (capPoint_mem_sphereCap hf.width.1 hw1)).1 e).1
  have hs : side b * (capPoint b w).2.2 = √(1 - (w 0 ^ 2 + w 1 ^ 2)) := by
    rw [capPoint, ← mul_assoc, side_mul_self, one_mul]
  linarith [sqrt_nonneg (1 - (w 0 ^ 2 + w 1 ^ 2))]

end CircleCut

end DefectTQFT.FRS

end
