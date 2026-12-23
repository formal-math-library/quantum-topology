/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopCollapse
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopSweepMiddle

/-!
# The sweep of the plane region onto the circles of the loops

In polar coordinates about the centre of the first hole the circles of the loops and the segment
across them cut the region into one part about each hole and one inside the rim of the disc.
Each part is swept from its rim onto the core; the fibres of the outermost part are the radii,
bent where they reach the outer end of the segment.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.outerFlow`: the fibres of the outermost part.
* `FieldTheoryResults.SurgeryHQFT.loopSweep`: the sweep.

## Main results

* `FieldTheoryResults.SurgeryHQFT.outerFlow_spec`, `FieldTheoryResults.SurgeryHQFT.exists_outerFlow_eq`: the
  positions of the fibres, and they cover their part.
-/

open Set Function SkeinStructure.GraphBasis
open scoped Topology unitInterval

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-! ### The outermost part -/

/-- The radius of the rim of the disc in a direction from the centre of the first hole. -/
def rimRadius (g : ℕ) (z : Circle) : ℝ :=
  -3 * (z : ℂ).re + √(discSq g - 9 * (z : ℂ).im ^ 2)

/-- The coordinates of a direction are those of its angle. -/
theorem cos_sin_arg_circle (z : Circle) :
    Real.cos (Complex.arg (z : ℂ)) = (z : ℂ).re ∧ Real.sin (Complex.arg (z : ℂ)) = (z : ℂ).im := by
  rw [Complex.cos_arg (Circle.coe_ne_zero z), Complex.sin_arg, Circle.norm_coe, div_one, div_one]
  exact ⟨rfl, rfl⟩

/-- The rim of the disc in polar coordinates. -/
theorem rimRadius_spec {g : ℕ} (hg : 0 < g) (z : Circle) :
    outerRadius g < rimRadius g z ∧ ∀ r : ℝ, 0 ≤ r →
      (r ^ 2 + 6 * r * (z : ℂ).re + 9 ≤ discSq g ↔ r ≤ rimRadius g z) ∧
      (r ^ 2 + 6 * r * (z : ℂ).re + 9 < discSq g ↔ r < rimRadius g z) := by
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := Canon.sq_re_add_sq_im z
  obtain ⟨hre₁, hre₂⟩ := abs_le.1 (Complex.abs_re_le_norm (z : ℂ))
  rw [Circle.norm_coe] at hre₁ hre₂
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hD := lt_discSq g
  have hinner : (3 : ℝ) ^ 2 < discSq g - 9 * (z : ℂ).im ^ 2 := by
    nlinarith [sq_nonneg (z : ℂ).re]
  have h0 : 0 ≤ discSq g - 9 * (z : ℂ).im ^ 2 := by linarith
  have h3 : 3 < √(discSq g - 9 * (z : ℂ).im ^ 2) := (Real.lt_sqrt (by norm_num)).2 hinner
  have key : ∀ r : ℝ, 0 ≤ r →
      (r ^ 2 + 6 * r * (z : ℂ).re + 9 ≤ discSq g ↔ r ≤ rimRadius g z) ∧
      (r ^ 2 + 6 * r * (z : ℂ).re + 9 < discSq g ↔ r < rimRadius g z) := fun r hr => by
    have hsq := Real.sq_sqrt h0
    have hlow : -√(discSq g - 9 * (z : ℂ).im ^ 2) < r + 3 * (z : ℂ).re := by linarith
    simp only [rimRadius]
    constructor
    · constructor <;> intro h
      · nlinarith
      · nlinarith
    · constructor <;> intro h
      · nlinarith
      · nlinarith
  refine ⟨?_, key⟩
  have hR : 0 ≤ outerRadius g := by simp only [outerRadius]; linarith
  refine ((key _ hR).2).1 ?_
  simp only [outerRadius] at hR ⊢
  nlinarith

/-- The end of a radius of the outermost part. -/
def outerEnd (g : ℕ) (θ : ℝ) : ℝ :=
  max (3 * (g : ℝ) - 3 / 2) (outerRadius g * |θ| / Real.pi)

/-- The radius of a fibre of the outermost part. -/
def outerRad (g : ℕ) (z : Circle) (s : I) : ℝ :=
  (1 - (s : ℝ)) * rimRadius g z + (s : ℝ) * outerEnd g (Complex.arg (z : ℂ))

/-- The factor of the angle in the outermost part. -/
def outerFactor (g : ℕ) (z : Circle) (s : I) : ℝ :=
  outerRadius g / min (outerRad g z s) (outerRadius g)

/-- A fibre of the outermost part. -/
def outerFlow (g : ℕ) (z : Circle) (s : I) : ℝ × ℝ :=
  polarPoint (outerRad g z s) (Complex.arg (z : ℂ) * outerFactor g z s)

/-- The radii of the fibres of the outermost part. -/
theorem outerRad_mem {g : ℕ} (hg : 0 < g) (z : Circle) (s : I) :
    3 * (g : ℝ) - 3 / 2 ≤ outerEnd g (Complex.arg (z : ℂ)) ∧
      outerEnd g (Complex.arg (z : ℂ)) ≤ outerRadius g ∧
      outerEnd g (Complex.arg (z : ℂ)) ≤ outerRad g z s ∧ outerRad g z s ≤ rimRadius g z ∧
      (outerRad g z s = outerEnd g (Complex.arg (z : ℂ)) ↔ (s : ℝ) = 1) ∧
      ((s : ℝ) ≠ 0 → outerRad g z s < rimRadius g z) := by
  have hR : outerEnd g (Complex.arg (z : ℂ)) ≤ outerRadius g := by
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    refine max_le (by simp only [outerRadius]; linarith) ?_
    rw [div_le_iff₀ Real.pi_pos]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _)
      (by simp only [outerRadius]; linarith)
  have hlt := hR.trans_lt (rimRadius_spec hg z).1
  obtain ⟨hs₀, hs₁⟩ := s.2
  unfold outerRad
  refine ⟨le_max_left _ _, hR, by nlinarith, by nlinarith,
    ⟨fun h => ?_, fun h => by rw [h]; ring⟩, fun h => ?_⟩
  · by_contra hne
    nlinarith [lt_of_le_of_ne hs₁ hne]
  · nlinarith [lt_of_le_of_ne hs₀ (Ne.symm h)]

/-- The bent angles of the outermost part. -/
theorem abs_outerAngle_le {g : ℕ} (hg : 0 < g) (z : Circle) (s : I) :
    1 ≤ outerFactor g z s ∧ |Complex.arg (z : ℂ)| * outerFactor g z s ≤ Real.pi ∧
      (outerRadius g ≤ outerRad g z s → outerFactor g z s = 1) ∧
      ((s : ℝ) ≠ 1 → outerRad g z s ≤ outerRadius g →
        |Complex.arg (z : ℂ)| * outerFactor g z s < Real.pi) := by
  obtain ⟨h₁, h₂, h₃, -, hiff, -⟩ := outerRad_mem hg z s
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hR : 0 < outerRadius g := by simp only [outerRadius]; linarith
  have hm : 0 < min (outerRad g z s) (outerRadius g) := lt_min (by linarith) hR
  have hθ : outerRadius g * |Complex.arg (z : ℂ)| ≤ outerEnd g (Complex.arg (z : ℂ)) * Real.pi :=
    (div_le_iff₀ Real.pi_pos).1 (le_max_right _ _)
  refine ⟨(one_le_div hm).2 (min_le_right _ _), ?_, fun h => ?_, fun hs hle => ?_⟩
  · rw [outerFactor, mul_div_assoc', div_le_iff₀ hm, mul_comm]
    refine hθ.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_min h₃ h₂) Real.pi_pos.le
  · rw [outerFactor, min_eq_right h, div_self hR.ne']
  · rw [outerFactor, min_eq_left hle, mul_div_assoc', div_lt_iff₀ (by linarith), mul_comm]
    refine hθ.trans_lt ?_
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_ne h₃ fun e => hs (hiff.1 e.symm)) Real.pi_pos

/-- The bent angles are angles of polar coordinates before the ends. -/
theorem outerAngle_mem {g : ℕ} (hg : 0 < g) (z : Circle) (s : I) :
    |Complex.arg (z : ℂ) * outerFactor g z s| ≤ Real.pi ∧
      ((s : ℝ) ≠ 1 →
        Complex.arg (z : ℂ) * outerFactor g z s ∈ Ioc (-Real.pi) Real.pi) := by
  obtain ⟨h1, hle, hone, hlt⟩ := abs_outerAngle_le hg z s
  have habs : |Complex.arg (z : ℂ) * outerFactor g z s| =
      |Complex.arg (z : ℂ)| * outerFactor g z s := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ outerFactor g z s by linarith)]
  refine ⟨habs.trans_le hle, fun hs => ?_⟩
  rcases le_or_gt (outerRad g z s) (outerRadius g) with h | h
  · obtain ⟨a, b⟩ := abs_lt.1 (habs.trans_lt (hlt hs h))
    exact ⟨a, b.le⟩
  · rw [hone h.le, mul_one]
    exact Complex.arg_mem_Ioc _

/-- The fibres of the outermost part are continuous. -/
theorem continuous_outerFlow {g : ℕ} (hg : 0 < g) :
    Continuous fun x : Circle × I => outerFlow g x.1 x.2 := by
  have hz : Continuous fun x : Circle × I => (x.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have habs : Continuous fun x : Circle × I => |Complex.arg (x.1 : ℂ)| := by
    have e : (fun x : Circle × I => |Complex.arg (x.1 : ℂ)|) =
        fun x => Real.arccos (x.1 : ℂ).re := funext fun x => by
      rw [← (cos_sin_arg_circle x.1).1, ← Real.cos_abs,
        Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]
    rw [e]
    exact Real.continuous_arccos.comp (Complex.continuous_re.comp hz)
  have hr : Continuous fun x : Circle × I => outerRad g x.1 x.2 := by
    unfold outerRad rimRadius outerEnd
    have hs : Continuous fun x : Circle × I => (x.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub hs).mul ((continuous_const.mul
      (Complex.continuous_re.comp hz)).add ((continuous_const.sub (continuous_const.mul
        ((Complex.continuous_im.comp hz).pow 2))).sqrt))).add
      (hs.mul (continuous_const.max ((continuous_const.mul habs).div_const _)))
  have hk : Continuous fun x : Circle × I => outerFactor g x.1 x.2 - 1 := by
    refine (continuous_const.div (hr.min continuous_const) fun x => ?_).sub continuous_const
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    obtain ⟨h₁, -, h₃, -⟩ := outerRad_mem hg x.1 x.2
    refine (lt_min ?_ ?_).ne'
    · linarith
    · simp only [outerRadius]; linarith
  have ha := continuous_arg_mul continuous_fst hk
    (fun x => sub_nonneg.2 (abs_outerAngle_le hg x.1 x.2).1) fun x => by
      linarith [(abs_outerAngle_le hg x.1 x.2).2.1]
  have hd : Continuous fun x : Circle × I => (outerRad g x.1 x.2 : ℂ) *
      ((x.1 : ℂ) * Complex.exp ((((Complex.arg (x.1 : ℂ) * (outerFactor g x.1 x.2 - 1)) : ℝ) : ℂ) *
        Complex.I)) :=
    (Complex.continuous_ofReal.comp hr).mul (hz.mul
      ((Complex.continuous_ofReal.comp ha).mul continuous_const).cexp)
  simp only [coe_circle_mul_exp] at hd
  exact continuous_planePoint.comp hd

/-- Two fibres of the outermost part meet only at their ends. -/
theorem outerFlow_inj {g : ℕ} (hg : 0 < g) {z z' : Circle} {s s' : I} (hs : (s : ℝ) ≠ 1)
    (hs' : (s' : ℝ) ≠ 1) (h : outerFlow g z s = outerFlow g z' s') : z = z' ∧ s = s' := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨a₁, b₁, c₁, -⟩ := outerRad_mem hg z s
  obtain ⟨a₂, b₂, c₂, -⟩ := outerRad_mem hg z' s'
  obtain ⟨hr, hθ⟩ := polarPoint_inj (by linarith) (by linarith)
    ((outerAngle_mem hg z s).2 hs) ((outerAngle_mem hg z' s').2 hs') h
  have hz : z = z' := by
    have e : outerFactor g z' s' = outerFactor g z s := by rw [outerFactor, outerFactor, hr]
    rw [e] at hθ
    have := (abs_outerAngle_le hg z s).1
    exact Circle.injective_arg (mul_right_cancel₀ (by linarith) hθ)
  subst hz
  refine ⟨rfl, Subtype.ext ?_⟩
  have hlt := b₁.trans_lt (rimRadius_spec hg z).1
  simp only [outerRad] at hr
  nlinarith

/-- **The fibres of the outermost part**: their radii, the rim at their starts, the positivity of
the profile after it, and the core at their ends only. -/
theorem outerFlow_spec {g : ℕ} (hg : 0 < g) (z : Circle) (s : I) :
    3 * (g : ℝ) - 3 / 2 ≤ ‖planeCoord (outerFlow g z s)‖ ∧
      ((s : ℝ) ≠ 1 → 3 * (g : ℝ) - 3 / 2 < ‖planeCoord (outerFlow g z s)‖) ∧
      ((s : ℝ) = 0 → sheetProfile g (outerFlow g z s) = 0) ∧
      ((s : ℝ) ≠ 0 → 0 < sheetProfile g (outerFlow g z s)) ∧
      0 ≤ sheetProfile g (outerFlow g z s) ∧
      (((∃ i < g, ‖planeCoord (outerFlow g z s)‖ = loopRadius i) ∨
        (‖planeCoord (outerFlow g z s)‖ ∈ Icc innerRadius (outerRadius g) ∧
          Complex.arg (-planeCoord (outerFlow g z s)) = 0)) ↔ (s : ℝ) = 1) := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨hE, hER, hEr, hrB, hiff, hlt⟩ := outerRad_mem hg z s
  obtain ⟨hF, -, hone, hφlt⟩ := abs_outerAngle_le hg z s
  replace hF : 0 ≤ outerFactor g z s := zero_le_one.trans hF
  obtain ⟨hφ, -⟩ := outerAngle_mem hg z s
  obtain ⟨hB, hkey⟩ := rimRadius_spec hg z
  have hr0 : 0 < outerRad g z s := by linarith
  have hn : ‖planeCoord (outerFlow g z s)‖ = outerRad g z s :=
    norm_planeCoord_polarPoint hr0.le _
  have hdiscle : (outerFlow g z s).1 ^ 2 + (outerFlow g z s).2 ^ 2 ≤ discSq g := by
    rw [outerFlow, sq_add_sq_polarPoint]
    rcases le_or_gt (outerRad g z s) (outerRadius g) with h | h
    · exact (sq_lt_discSq_of_le hr0.le h _).le
    · rw [hone h.le, mul_one, (cos_sin_arg_circle z).1]
      exact (hkey _ hr0.le).1.2 hrB
  have hfar : ∀ i < g, holeSq g < ((outerFlow g z s).1 - centre i) ^ 2 +
      (outerFlow g z s).2 ^ 2 := fun i hi => by
    refine holeSq_lt_of_far hr0.le _ (le_trans ?_ (le_abs_self _))
    have : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
    linarith
  have hnonneg : 0 ≤ sheetProfile g (outerFlow g z s) :=
    (sheetProfile_nonneg_iff g).2 ⟨hdiscle, fun i hi => (hfar i hi).le⟩
  refine ⟨by rw [hn]; linarith, fun hs => ?_, fun hs => ?_, fun hs => ?_, hnonneg, ?_⟩
  · rw [hn]
    exact hE.trans_lt (lt_of_le_of_ne hEr fun e => hs (hiff.1 e.symm))
  · refine le_antisymm (not_lt.1 fun hp => ?_) hnonneg
    have h := ((sheetProfile_pos_iff g).1 hp).1
    have hr : outerRad g z s = rimRadius g z := by simp [outerRad, hs]
    rw [outerFlow, sq_add_sq_polarPoint, hone (hr ▸ hB.le), mul_one,
      (cos_sin_arg_circle z).1] at h
    exact ((hkey _ hr0.le).2.1 h).ne hr
  · refine (sheetProfile_pos_iff g).2 ⟨?_, hfar⟩
    rw [outerFlow, sq_add_sq_polarPoint]
    rcases le_or_gt (outerRad g z s) (outerRadius g) with h | h
    · exact sq_lt_discSq_of_le hr0.le h _
    · rw [hone h.le, mul_one, (cos_sin_arg_circle z).1]
      exact (hkey _ hr0.le).2.2 (hlt hs)
  · rw [hn, outerFlow, planeCoord_polarPoint, arg_neg_polar_eq_zero_iff hr0 hφ]
    constructor
    · intro h
      by_contra hs
      have hgt := hE.trans_lt (lt_of_le_of_ne hEr fun e => hs (hiff.1 e.symm))
      rcases h with ⟨i, hi, he⟩ | ⟨⟨-, h₂⟩, he⟩
      · have : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
        simp only [loopRadius] at he
        linarith
      · have := hφlt hs h₂
        rw [abs_mul, abs_of_nonneg hF] at he
        linarith
    · intro hs
      have he := hiff.2 hs
      rcases max_choice (3 * (g : ℝ) - 3 / 2)
        (outerRadius g * |Complex.arg (z : ℂ)| / Real.pi) with e | e
      · refine Or.inl ⟨g - 1, by omega, ?_⟩
        rw [he, outerEnd, e, loopRadius, Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
        ring
      · refine Or.inr ⟨⟨?_, he ▸ hER⟩, ?_⟩
        · simp only [innerRadius]; linarith
        · have hend : outerEnd g (Complex.arg (z : ℂ)) =
              outerRadius g * |Complex.arg (z : ℂ)| / Real.pi := e
          have hR : 0 < outerRadius g := by simp only [outerRadius]; linarith
          rw [abs_mul, abs_of_nonneg hF, outerFactor, he, min_eq_left hER, hend]
          have hne : |Complex.arg (z : ℂ)| ≠ 0 := fun h0 => by
            rw [hend, h0] at hE
            simp at hE
            linarith
          field_simp

/-- **The fibres cover the outermost part.** -/
theorem exists_outerFlow_eq {g : ℕ} (hg : 0 < g) {q : ℝ × ℝ}
    (h₁ : 3 * (g : ℝ) - 3 / 2 ≤ ‖planeCoord q‖) (h₂ : q.1 ^ 2 + q.2 ^ 2 ≤ discSq g) :
    ∃ z s, outerFlow g z s = q := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hR : 0 < outerRadius g := by simp only [outerRadius]; linarith
  set r := ‖planeCoord q‖ with hr
  set φ := Complex.arg (planeCoord q) with hφ
  set m := min r (outerRadius g) with hm
  have hmpos : 0 < m := lt_min (by linarith) hR
  have hfac : m / outerRadius g ≤ 1 := (div_le_one hR).2 (min_le_right _ _)
  have hθmem : φ * (m / outerRadius g) ∈ Ioc (-Real.pi) Real.pi := by
    obtain ⟨a, b⟩ := Complex.arg_mem_Ioc (planeCoord q)
    have := div_pos hmpos hR
    rcases le_or_gt 0 φ with h | h
    · exact ⟨by nlinarith [Real.pi_pos], by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith [Real.pi_pos]⟩
  set z := Circle.exp (φ * (m / outerRadius g))
  have hzarg : Complex.arg (z : ℂ) = φ * (m / outerRadius g) :=
    Circle.arg_exp hθmem.1 hθmem.2
  obtain ⟨hB, hkey⟩ := rimRadius_spec hg z
  have hend : outerEnd g (Complex.arg (z : ℂ)) ≤ r := by
    refine max_le h₁ ?_
    rw [hzarg, div_le_iff₀ Real.pi_pos, abs_mul, abs_of_pos (div_pos hmpos hR)]
    calc outerRadius g * (|φ| * (m / outerRadius g)) = |φ| * m := by field_simp
      _ ≤ Real.pi * r := mul_le_mul (Complex.abs_arg_le_pi _) (min_le_left _ _) hmpos.le
          Real.pi_pos.le
      _ = r * Real.pi := mul_comm _ _
  have hle : r ≤ rimRadius g z := by
    rcases le_or_gt r (outerRadius g) with h | h
    · exact h.trans hB.le
    · have hθ : Complex.arg (z : ℂ) = φ := by
        rw [hzarg, hm, min_eq_right h.le, div_self hR.ne', mul_one]
      refine (hkey _ (norm_nonneg _)).1.1 ?_
      rw [← (cos_sin_arg_circle z).1, hθ, ← sq_add_sq_polarPoint, hφ, polarPoint_arg]
      exact h₂
  have hd : 0 < rimRadius g z - outerEnd g (Complex.arg (z : ℂ)) := by
    linarith [(outerRad_mem hg z 0).2.1]
  refine ⟨z, ⟨(rimRadius g z - r) / (rimRadius g z - outerEnd g (Complex.arg (z : ℂ))),
    div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
  have hrad : outerRad g z ⟨(rimRadius g z - r) /
      (rimRadius g z - outerEnd g (Complex.arg (z : ℂ))),
      div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩ = r := by
    simp only [outerRad]
    field_simp
    ring
  rw [outerFlow, outerFactor, hrad, hzarg, ← hm,
    show φ * (m / outerRadius g) * (outerRadius g / m) = φ by field_simp, hr, hφ, polarPoint_arg]

/-! ### The sweep -/

/-- The fibres of the parts about the holes and of the outermost part. -/
def loopFlow (g : ℕ) (b : Fin (g + 1) × Circle) (s : I) : ℝ × ℝ :=
  if (b.1 : ℕ) = 0 then innerFlow g b.2 s
  else if (b.1 : ℕ) = g then outerFlow g b.2 s else middleFlow g b.1 b.2 s

/-- The number of a part of the loops, read off a radius off the loops. -/
def partIndex (r : ℝ) : ℕ := ⌊(r + 3 / 2) / 3⌋₊

/-- **The fibres of the parts**: the rim at their starts, the positivity of the profile after
it, the core at their ends only, and the part before the ends. -/
theorem loopFlow_spec {g : ℕ} (hg : 0 < g) (b : Fin (g + 1) × Circle) (s : I) :
    ((s : ℝ) = 0 → sheetProfile g (loopFlow g b s) = 0) ∧
      ((s : ℝ) ≠ 0 → 0 < sheetProfile g (loopFlow g b s)) ∧
      0 ≤ sheetProfile g (loopFlow g b s) ∧
      (loopFlow g b s ∈ loopCore g ↔ (s : ℝ) = 1) ∧
      ((s : ℝ) ≠ 1 → min (partIndex ‖planeCoord (loopFlow g b s)‖) g = b.1) := by
  obtain ⟨⟨j, hj⟩, z⟩ := b
  unfold loopFlow
  split_ifs with h0 hgj
  · obtain ⟨-, h₁, h₂, h₃, h₄, h₅⟩ := innerFlow_spec hg z s
    refine ⟨h₂, h₃, h₄, h₅, fun hs => ?_⟩
    have h := h₁ hs
    simp only [loopRadius, Nat.cast_zero] at h
    show min (partIndex ‖planeCoord (innerFlow g z s)‖) g = j
    rw [show j = 0 from h0, partIndex, Nat.floor_eq_zero.2 ((div_lt_one (by norm_num)).2 (by linarith)),
      Nat.zero_min]
  · obtain ⟨-, h₁, h₂, h₃, h₄, h₅⟩ := outerFlow_spec hg z s
    refine ⟨h₂, h₃, h₄, h₅, fun hs => ?_⟩
    show min (partIndex ‖planeCoord (outerFlow g z s)‖) g = j
    rw [show j = g from hgj, min_eq_right]
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by norm_num)]
    linarith [h₁ hs]
  · simp only at h0 hgj
    obtain ⟨-, h₁, h₂, h₃, h₄, h₅⟩ :=
      middleFlow_spec (g := g) (Nat.pos_of_ne_zero h0) (by omega) z s
    refine ⟨h₂, h₃, h₄, h₅, fun hs => ?_⟩
    obtain ⟨ha, hb⟩ := abs_lt.1 (h₁ hs)
    have hfl : partIndex ‖planeCoord (middleFlow g j z s)‖ = j :=
      (Nat.floor_eq_iff (by positivity)).2
        ⟨(le_div_iff₀ (by norm_num)).2 (by linarith), (div_lt_iff₀ (by norm_num)).2 (by linarith)⟩
    show min (partIndex ‖planeCoord (middleFlow g j z s)‖) g = j
    rw [hfl, min_eq_left (by omega)]

/-- The fibres are continuous. -/
theorem continuous_loopFlow {g : ℕ} (hg : 0 < g) : Continuous (uncurry (loopFlow g)) := by
  have h : Continuous fun y : Fin (g + 1) × (Circle × I) => loopFlow g (y.1, y.2.1) y.2.2 := by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    simp only [loopFlow]
    split_ifs with h0 hgi
    · exact continuous_innerFlow g
    · exact continuous_outerFlow hg
    · exact continuous_middleFlow (Nat.pos_of_ne_zero h0)
  exact h.comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

/-- **The sweep of the region onto the core of the loops.** -/
def loopSweep {g : ℕ} (hg : 0 < g) :
    PlanarSweep (Fin (g + 1) × Circle) {q | 0 ≤ sheetProfile g q} (loopCore g) where
  flow := loopFlow g
  continuous_flow := continuous_loopFlow hg
  range_flow := by
    refine Subset.antisymm (range_subset_iff.2 fun x => (loopFlow_spec hg x.1 x.2).2.2.1)
      fun q hq => ?_
    obtain ⟨hd, hh⟩ := (sheetProfile_nonneg_iff g).1 hq
    rcases le_or_gt ‖planeCoord q‖ (loopRadius 0) with hin | hin
    · have hρ : holeRadius g ≤ ‖planeCoord q‖ := by
        refine (Real.sqrt_le_left (norm_nonneg _)).2 ((hh 0 hg).trans_eq ?_)
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [planeCoord, centre]
        ring
      obtain ⟨z, s, h⟩ := exists_innerFlow_eq hρ hin
      exact ⟨(((0 : Fin (g + 1)), z), s), by simpa [uncurry, loopFlow] using h⟩
    rcases le_or_gt (3 * (g : ℝ) - 3 / 2) ‖planeCoord q‖ with hout | hout
    · obtain ⟨z, s, h⟩ := exists_outerFlow_eq hg hout hd
      exact ⟨((Fin.last g, z), s), by simpa [uncurry, loopFlow, hg.ne'] using h⟩
    simp only [loopRadius, Nat.cast_zero] at hin
    have hlow := (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).1
      (Nat.floor_le (show 0 ≤ (‖planeCoord q‖ + 3 / 2) / 3 by positivity))
    have hup := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).1
      (Nat.lt_floor_add_one ((‖planeCoord q‖ + 3 / 2) / 3))
    have hjg : partIndex ‖planeCoord q‖ < g :=
      (Nat.floor_lt (by positivity)).2 ((div_lt_iff₀ (by norm_num)).2 (by linarith))
    have hj0 : 0 < partIndex ‖planeCoord q‖ :=
      Nat.floor_pos.2 ((one_le_div (by norm_num)).2 (by linarith))
    obtain ⟨z, s, h⟩ := exists_middleFlow_eq (g := g) hj0 (q := q)
      (abs_le.2 ⟨by simp only [partIndex]; linarith, by simp only [partIndex]; linarith⟩)
      (hh _ hjg)
    exact ⟨((⟨_, hjg.trans g.lt_succ_self⟩, z), s),
      by simpa [uncurry, loopFlow, hj0.ne', hjg.ne] using h⟩
  mem_core_iff b s := (loopFlow_spec hg b s).2.2.2.1
  flow_inj b b' s s' hs h := by
    obtain ⟨-, -, -, hc, hi⟩ := loopFlow_spec hg b s
    obtain ⟨-, -, -, hc', hi'⟩ := loopFlow_spec hg b' s'
    have hs' : (s' : ℝ) ≠ 1 := fun e => hs.ne (hc.1 (h ▸ hc'.2 e))
    have hidx : b.1 = b'.1 := Fin.ext (by rw [← hi hs.ne, ← hi' hs', h])
    obtain ⟨i, z⟩ := b
    obtain ⟨i', z'⟩ := b'
    simp only at hidx
    subst hidx
    simp only [loopFlow] at h
    split_ifs at h with h0 hgi
    · obtain ⟨rfl, rfl⟩ := innerFlow_inj g hs.ne hs' h
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := outerFlow_inj hg hs.ne hs' h
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := middleFlow_inj (Nat.pos_of_ne_zero h0) hs.ne hs' h
      exact ⟨rfl, rfl⟩

end FieldTheoryResults.SurgeryHQFT

end
