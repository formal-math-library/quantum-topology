/-
The arc between two punctures of the thrice-punctured sphere.
-/
import Canon.Lemmas.ComplementaryLemmas.Horocycles
import Canon.Lemmas.ComplementaryLemmas.ThricePunctured.Marking
import Canon.Skein.Teichmuller.Higher.Lamination
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# The arc between two punctures of the thrice-punctured sphere

The geodesic from `0` to `∞` becomes half a great circle of the sphere, which joins the punctures
`(-1, 0, 0)` and `(1, 0, 0)`. The horocycles of the Farey decoration at these punctures have
length two.
-/

noncomputable section

open Set Topology Real Matrix Hyperboloid

namespace ComplementaryLemmas.ThricePunctured

/-- An element of the level two group which fixes the cusp `∞` translates its horocycle. -/
theorem translate_top {g : level2} (h : sphereAction.toHom g ![1, 1, 0] = ![1, 1, 0])
    {ξ : Fin 3 → ℝ} (hξ : mostlyMinusPairing ξ ![1, 1, 0] = 1) :
    minkowskiForm (sphereAction.toHom g ξ - ξ) (sphereAction.toHom g ξ - ξ) = ent g 0 1 ^ 2 ∧
      ent g 1 0 = 0 := by
  rw [sphereAction_apply] at h ⊢
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have hd := ent_det g
  simp only [sv_zero, sv_one, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons,
    mul_one, mul_zero, add_zero] at e0 e1
  have hc : ent g 1 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  rw [hc] at e0 e1 hd ⊢
  have ha : ent g 0 0 ^ 2 = 1 := by linarith
  rw [mul_zero, sub_zero] at hd
  have had : ent g 1 1 = ent g 0 0 := by
    linear_combination ent g 0 0 * hd - ent g 1 1 * ha
  have hξ' : ξ 0 - ξ 1 = 1 := by simpa [mostlyMinusPairing_apply] using hξ
  refine ⟨?_, rfl⟩
  rw [minkowskiForm_three, had]
  simp only [Pi.sub_apply, sv_zero, sv_one, sv_two]
  set a := ent g 0 0
  set b := ent g 0 1
  have f0 : (a ^ 2 + b ^ 2 + 0 ^ 2 + a ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 + 0 ^ 2 - a ^ 2) / 2 * ξ 1 +
      (a * b + 0 * a) * ξ 2 - ξ 0 = b ^ 2 / 2 + a * b * ξ 2 := by
    linear_combination ξ 0 * ha + b ^ 2 / 2 * hξ'
  have f1 : (a ^ 2 + b ^ 2 - 0 ^ 2 - a ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 - 0 ^ 2 + a ^ 2) / 2 * ξ 1 +
      (a * b - 0 * a) * ξ 2 - ξ 1 = b ^ 2 / 2 + a * b * ξ 2 := by
    linear_combination ξ 1 * ha + b ^ 2 / 2 * hξ'
  have f2 : (a * 0 + b * a) * ξ 0 + (a * 0 - b * a) * ξ 1 + (a * a + b * 0) * ξ 2 - ξ 2 =
      a * b := by
    linear_combination a * b * hξ' + ξ 2 * ha
  rw [f0, f1, f2]
  linear_combination b ^ 2 * ha

/-- The horocycle of the decoration at `∞` has length two. -/
theorem sInf_horocycleSteps_top : sInf (horocycleSteps gamma2 ![1, 1, 0]) = 2 := by
  have h2 : (2 : ℝ) ∈ horocycleSteps gamma2 ![1, 1, 0] := by
    refine ⟨toG uP, fun h => mk_ne_one_of_k one_ne_zero (toG_injective (h.trans toG.map_one.symm)),
      ?_, ![1, 0, 0], ⟨(mem_upperSheet_iff _).1 ⟨by rw [minkowskiForm_three]; simp, by simp⟩,
        by simp [mostlyMinusPairing_apply]⟩, ?_⟩
    · rw [toG_mulVec, uP, apply_mk]
      funext i
      fin_cases i <;> simp [sv] <;> norm_num
    · rw [toG_mulVec, uP, apply_mk, minkowskiForm_three]
      simp [sv]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  refine le_antisymm (csInf_le ⟨0, ?_⟩ h2) (le_csInf ⟨2, h2⟩ ?_)
  · rintro _ ⟨-, -, -, -, -, rfl⟩
    exact sqrt_nonneg _
  · rintro _ ⟨g, hg, hgx, ξ, hξ, rfl⟩
    obtain ⟨k, rfl⟩ := toG_surjective g
    rw [toG_mulVec] at hgx ⊢
    obtain ⟨h1, h3⟩ := translate_top hgx hξ.2
    obtain ⟨-, -, n, -, -, -, h01, -⟩ := level2_entries k
    rw [h1, le_sqrt' zero_lt_two, ent, h01]
    have hn : n ≠ 0 := by
      rintro rfl
      exact hg (by rw [level2_eq_one (by rw [h01, mul_zero]) (Int.cast_eq_zero.1 h3), map_one])
    have := one_le_sq_of_ne hn
    push_cast
    linarith

/-- An element of the level two group which fixes the cusp `0` translates its horocycle. -/
theorem translate_bot {g : level2} (h : sphereAction.toHom g ![1, -1, 0] = ![1, -1, 0])
    {ξ : Fin 3 → ℝ} (hξ : mostlyMinusPairing ξ ![1, -1, 0] = 1) :
    minkowskiForm (sphereAction.toHom g ξ - ξ) (sphereAction.toHom g ξ - ξ) = ent g 1 0 ^ 2 ∧
      ent g 0 1 = 0 := by
  rw [sphereAction_apply] at h ⊢
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have hd := ent_det g
  simp only [sv_zero, sv_one, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons,
    mul_one, mul_neg, mul_zero, add_zero] at e0 e1
  have hb : ent g 0 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  rw [hb] at e0 e1 hd ⊢
  have hd' : ent g 1 1 ^ 2 = 1 := by linarith
  rw [zero_mul, sub_zero] at hd
  have had : ent g 0 0 = ent g 1 1 := by
    linear_combination ent g 1 1 * hd - ent g 0 0 * hd'
  have hξ' : ξ 0 + ξ 1 = 1 := by simpa [mostlyMinusPairing_apply] using hξ
  refine ⟨?_, rfl⟩
  rw [minkowskiForm_three, had]
  simp only [Pi.sub_apply, sv_zero, sv_one, sv_two]
  set d := ent g 1 1
  set c := ent g 1 0
  have f0 : (d ^ 2 + 0 ^ 2 + c ^ 2 + d ^ 2) / 2 * ξ 0 + (d ^ 2 - 0 ^ 2 + c ^ 2 - d ^ 2) / 2 * ξ 1 +
      (d * 0 + c * d) * ξ 2 - ξ 0 = c ^ 2 / 2 + c * d * ξ 2 := by
    linear_combination ξ 0 * hd' + c ^ 2 / 2 * hξ'
  have f1 : (d ^ 2 + 0 ^ 2 - c ^ 2 - d ^ 2) / 2 * ξ 0 + (d ^ 2 - 0 ^ 2 - c ^ 2 + d ^ 2) / 2 * ξ 1 +
      (d * 0 - c * d) * ξ 2 - ξ 1 = -(c ^ 2 / 2 + c * d * ξ 2) := by
    linear_combination ξ 1 * hd' - c ^ 2 / 2 * hξ'
  have f2 : (d * c + 0 * d) * ξ 0 + (d * c - 0 * d) * ξ 1 + (d * d + 0 * c) * ξ 2 - ξ 2 =
      d * c := by
    linear_combination d * c * hξ' + ξ 2 * hd'
  rw [f0, f1, f2]
  linear_combination c ^ 2 * hd'

/-- The horocycle of the decoration at `0` has length two. -/
theorem sInf_horocycleSteps_bot : sInf (horocycleSteps gamma2 ![1, -1, 0]) = 2 := by
  have h2 : (2 : ℝ) ∈ horocycleSteps gamma2 ![1, -1, 0] := by
    refine ⟨toG lP, fun h => mk_ne_one_of_l one_ne_zero (toG_injective (h.trans toG.map_one.symm)),
      ?_, ![1, 0, 0], ⟨(mem_upperSheet_iff _).1 ⟨by rw [minkowskiForm_three]; simp, by simp⟩,
        by simp [mostlyMinusPairing_apply]⟩, ?_⟩
    · rw [toG_mulVec, lP, apply_mk]
      funext i
      fin_cases i <;> simp [sv] <;> norm_num
    · rw [toG_mulVec, lP, apply_mk, minkowskiForm_three]
      simp [sv]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  refine le_antisymm (csInf_le ⟨0, ?_⟩ h2) (le_csInf ⟨2, h2⟩ ?_)
  · rintro _ ⟨-, -, -, -, -, rfl⟩
    exact sqrt_nonneg _
  · rintro _ ⟨g, hg, hgx, ξ, hξ, rfl⟩
    obtain ⟨k, rfl⟩ := toG_surjective g
    rw [toG_mulVec] at hgx ⊢
    obtain ⟨h1, h3⟩ := translate_bot hgx hξ.2
    obtain ⟨-, -, -, n, -, -, -, h10⟩ := level2_entries k
    rw [h1, le_sqrt' zero_lt_two, ent, h10]
    have hn : n ≠ 0 := by
      rintro rfl
      exact hg (by rw [level2_eq_one (Int.cast_eq_zero.1 h3) (by rw [h10, mul_zero]), map_one])
    have := one_le_sq_of_ne hn
    push_cast
    linarith

/-- The geodesic from `0` to `∞`. -/
def axis (t : ℝ) : upperSheet 2 :=
  ⟨![cosh t, sinh t, 0], by
    rw [minkowskiForm_three]
    simp only [cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons, mul_zero, add_zero]
    linear_combination -cosh_sq t, cosh_pos t⟩

theorem axis_mem_square (t : ℝ) : axis t ∈ square := by
  rw [mem_square_iff]
  show |(0 : ℝ)| ≤ cosh t - |sinh t|
  rw [abs_zero]
  exact (sub_pos.2 (abs_lt_of_mem (axis t).2)).le

/-- The image of the geodesic on the thrice-punctured sphere. -/
def axisPoint (t : ℝ) : pants.carrier := foldSquare ⟨axis t, axis_mem_square t⟩

theorem marking_axisPoint (t : ℝ) : marking (axisPoint t) = Quot.mk _ (axis t) :=
  marking_foldSquare _

theorem axisPoint_val (t : ℝ) (i : Fin 3) : (axisPoint t).1.1 i = ![tanh t, (cosh t)⁻¹, 0] i := by
  have h1 : along (axis t) = tanh t := (tanh_eq_sinh_div_cosh t).symm
  have h2 : angle (axis t) = 0 := by
    show π * (0 / _) = 0
    rw [zero_div, mul_zero]
  have h3 : √(1 - tanh t ^ 2) = (cosh t)⁻¹ := by
    rw [tanh_eq_sinh_div_cosh, sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.2 (cosh_pos t))]
    have := cosh_pos t
    field_simp
    linarith [cosh_sq t]
  fin_cases i
  · exact h1
  · show √(1 - along (axis t) ^ 2) * cos (angle (axis t)) = (cosh t)⁻¹
    rw [h1, h2, h3, cos_zero, mul_one]
  · show √(1 - along (axis t) ^ 2) * sin (angle (axis t)) = 0
    rw [h2, sin_zero, mul_zero]

/-- The image of the geodesic is half a great circle. -/
theorem image_range_axisPoint :
    Subtype.val '' range axisPoint = {p : Sphere | p.1 2 = 0 ∧ 0 < p.1 1} := by
  ext p
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨axisPoint_val t 2, by rw [axisPoint_val t 1]; exact inv_pos.2 (cosh_pos t)⟩
  · rintro ⟨h2, h1⟩
    have hp := (mem_sphere_iff p.1).1 p.2
    have hc : cosh (arsinh (p.1 0 / p.1 1)) = (p.1 1)⁻¹ := by
      rw [cosh_arsinh, sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.2 h1)]
      rw [h2] at hp
      field_simp
      linarith
    refine ⟨axisPoint (arsinh (p.1 0 / p.1 1)), ⟨_, rfl⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    rw [axisPoint_val, tanh_eq_sinh_div_cosh, sinh_arsinh, hc]
    fin_cases i
    · show p.1 0 / p.1 1 / (p.1 1)⁻¹ = p.1 0
      field_simp
    · exact inv_inv _
    · exact h2.symm

/-- Half a great circle from the puncture `(-1, 0, 0)` to the puncture `(1, 0, 0)`. -/
def halfCircle : C(unitInterval, Sphere) where
  toFun t := point (-cos (π * t)) (sin (π * t)) 0
    (by linear_combination sin_sq_add_cos_sq (π * t))
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact (continuous_cos.comp (continuous_const.mul continuous_subtype_val)).neg
    · exact continuous_sin.comp (continuous_const.mul continuous_subtype_val)
    · exact continuous_const

theorem sin_halfCircle (t : unitInterval) :
    0 ≤ sin (π * t) ∧ (sin (π * t) = 0 ↔ t = 0 ∨ t = 1) := by
  have h0 : 0 ≤ π * t := mul_nonneg pi_pos.le t.2.1
  have h1 : π * t ≤ π := mul_le_of_le_one_right pi_pos.le t.2.2
  refine ⟨sin_nonneg_of_nonneg_of_le_pi h0 h1, fun h => ?_, ?_⟩
  · by_contra! hne
    refine (sin_pos_of_pos_of_lt_pi (h0.lt_of_ne fun h' => hne.1 ?_)
      (h1.lt_of_ne fun h' => hne.2 ?_)).ne' h
    · exact Subtype.ext ((mul_eq_zero.1 h'.symm).resolve_left pi_pos.ne')
    · exact Subtype.ext ((mul_eq_left₀ pi_pos.ne').1 h')
  · rintro (rfl | rfl) <;> simp

theorem halfCircle_mem_punctures (t : unitInterval) :
    halfCircle t ∈ pants.punctures ↔ t = 0 ∨ t = 1 := by
  have h : halfCircle t ∈ pants.punctures ↔ ¬ halfCircle t ∈ pants.carrier :=
    (not_not (a := halfCircle t ∈ pants.punctures)).symm
  rw [h, mem_carrier, ← (sin_halfCircle t).2]
  show ¬ ((-cos (π * t)) ^ 2 ≠ 1 ∧ ¬ (-cos (π * t) = 0 ∧ sin (π * t) = -1)) ↔ _
  have h1 := sin_sq_add_cos_sq (π * t)
  constructor
  · intro h2
    by_contra h3
    refine h2 ⟨fun h4 => h3 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)), fun h4 => ?_⟩
    linarith [(sin_halfCircle t).1, h4.2]
  · intro h2 h3
    rw [h2] at h1
    exact h3.1 (by linarith)

/-- The geodesic is the half circle without its ends. -/
theorem image_range_axisPoint_eq :
    Subtype.val '' range axisPoint = range halfCircle \ (pants.punctures : Set Sphere) := by
  rw [image_range_axisPoint]
  ext p
  constructor
  · rintro ⟨h2, h1⟩
    have h3 := (mem_sphere_iff p.1).1 p.2
    rw [h2] at h3
    have h4 : |-p.1 0| ≤ 1 := by
      rw [abs_neg, ← sq_le_one_iff_abs_le_one]
      nlinarith
    refine ⟨⟨⟨arccos (-p.1 0) / π, div_nonneg (arccos_nonneg _) pi_pos.le,
      (div_le_one pi_pos).2 (arccos_le_pi _)⟩,
      ((eq_point_iff (h := (mem_sphere_iff _).1 (halfCircle _).2)).2 ?_).symm⟩,
      mem_carrier.2 ⟨fun h => by nlinarith, fun h => by linarith [h.2]⟩⟩
    show p.1 0 = -cos (π * (arccos (-p.1 0) / π)) ∧ p.1 1 = sin (π * (arccos (-p.1 0) / π)) ∧ _
    rw [mul_div_cancel₀ _ pi_pos.ne', cos_arccos (abs_le.1 h4).1 (abs_le.1 h4).2, sin_arccos]
    refine ⟨(neg_neg _).symm, ?_, h2⟩
    rw [eq_comm, sqrt_eq_iff_mul_self_eq_of_pos h1]
    linarith
  · rintro ⟨⟨t, rfl⟩, h⟩
    exact ⟨rfl, (sin_halfCircle t).1.lt_of_ne fun h' =>
      h ((halfCircle_mem_punctures t).2 ((sin_halfCircle t).2.1 h'.symm))⟩

/-- The geodesic joins the punctures `(-1, 0, 0)` and `(1, 0, 0)`. -/
theorem isHoleArc_axis : pants.IsHoleArc (range axisPoint) := by
  refine ⟨halfCircle, halfCircle_mem_punctures, fun s t h => Or.inl ?_, image_range_axisPoint_eq⟩
  have h1 : -cos (π * s) = -cos (π * t) := congrArg (fun p => p.1 0) h
  have h2 : ∀ t : unitInterval, π * t ∈ Icc 0 π := fun t =>
    ⟨mul_nonneg pi_pos.le t.2.1, mul_le_of_le_one_right pi_pos.le t.2.2⟩
  exact Subtype.ext (mul_left_cancel₀ pi_pos.ne' (injOn_cos (h2 s) (h2 t) (neg_injective h1)))

theorem tendsto_cosh_inv : Filter.Tendsto (fun t : ℝ => (cosh t)⁻¹) Filter.atTop (𝓝 0) := by
  refine Filter.Tendsto.inv_tendsto_atTop (Filter.tendsto_atTop_mono (fun t => ?_)
    (tendsto_exp_atTop.atTop_div_const zero_lt_two))
  rw [cosh_eq]
  linarith [exp_pos (-t)]

theorem tendsto_tanh : Filter.Tendsto tanh Filter.atTop (𝓝 1) := by
  have h : ∀ t : ℝ, tanh t = 1 - exp (-t) * (cosh t)⁻¹ := fun t => by
    have := cosh_pos t
    rw [tanh_eq_sinh_div_cosh, ← cosh_sub_sinh]
    field_simp
    ring
  have h1 := (tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).mul tendsto_cosh_inv
  rw [mul_zero] at h1
  simpa [Function.comp_def, ← h] using h1.const_sub 1

theorem tanh_mul_sign {ε : ℝ} (hε : ε ^ 2 = 1) (t : ℝ) :
    tanh (ε * t) = ε * tanh t ∧ cosh (ε * t) = cosh t := by
  rcases mul_self_eq_one_iff.1 ((pow_two ε).symm.trans hε) with rfl | rfl <;> simp

/-- The two ends of the geodesic, for `ε = 1` at `∞` and for `ε = -1` at `0`. -/
theorem tendsto_axisPoint {ε : ℝ} (hε : ε ^ 2 = 1) :
    Filter.Tendsto (fun t => (axisPoint (ε * t) : Sphere)) Filter.atTop
      (𝓝 (point ε 0 0 (by rw [hε]; norm_num))) := by
  have h1 : ∀ t, (axisPoint (ε * t)).1.1 = WithLp.toLp 2 ![ε * tanh t, (cosh t)⁻¹, 0] := fun t =>
    PiLp.ext fun i => (axisPoint_val _ i).trans (by rw [(tanh_mul_sign hε t).1, (tanh_mul_sign hε t).2])
  rw [tendsto_subtype_rng]
  simp only [h1]
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
  fin_cases i
  · simpa using tendsto_tanh.const_mul ε
  · exact tendsto_cosh_inv
  · exact tendsto_const_nhds

/-- The two ends of the geodesic on the circle at infinity. -/
theorem tendsto_axis {ε : ℝ} (hε : ε ^ 2 = 1) :
    Filter.Tendsto (fun t => ((axis (ε * t)).1 0)⁻¹ • (axis (ε * t)).1) Filter.atTop
      (𝓝 ![1, ε, 0]) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · refine tendsto_const_nhds.congr fun t => ?_
    exact (inv_mul_cancel₀ (cosh_pos _).ne').symm
  · have h : Filter.Tendsto (fun t => ε * tanh t) Filter.atTop (𝓝 ε) := by
      simpa using tendsto_tanh.const_mul ε
    refine h.congr fun t => ?_
    rw [← (tanh_mul_sign hε t).1, tanh_eq_sinh_div_cosh, div_eq_inv_mul]
    rfl
  · refine tendsto_const_nhds.congr fun t => ?_
    exact (mul_zero _).symm

/-- The puncture `(-1, 0, 0)`. -/
def leftHole : pants.punctures :=
  ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self (point (-1) 0 0 (by norm_num)) _)⟩

/-- The puncture `(1, 0, 0)`. -/
def rightHole : pants.punctures := ⟨_, Finset.mem_insert_self (point 1 0 0 (by norm_num)) _⟩

theorem continuous_axis : Continuous axis := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact continuous_cosh
  · exact continuous_sinh
  · exact continuous_const

theorem tendsto_atBot_of_neg {Y : Type*} {f : ℝ → Y} {l : Filter Y}
    (h : Filter.Tendsto (fun t => f (-1 * t)) Filter.atTop l) : Filter.Tendsto f Filter.atBot l := by
  have h1 := h.comp Filter.tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using h1

/-- The geodesic begins at the puncture `(-1, 0, 0)`. -/
theorem tendsto_axisPoint_atBot :
    Filter.Tendsto (fun t => (axisPoint t : Sphere)) Filter.atBot (𝓝 leftHole) :=
  tendsto_atBot_of_neg (f := fun t => (axisPoint t : Sphere)) (tendsto_axisPoint (by norm_num))

/-- The geodesic ends at the puncture `(1, 0, 0)`. -/
theorem tendsto_axisPoint_atTop :
    Filter.Tendsto (fun t => (axisPoint t : Sphere)) Filter.atTop (𝓝 rightHole) := by
  have h := tendsto_axisPoint (ε := 1) (by norm_num)
  simp only [one_mul] at h
  exact h

theorem tendsto_axis_atBot : Filter.Tendsto (fun t => ((axis t).1 0)⁻¹ • (axis t).1) Filter.atBot
    (𝓝 ((![1, -1, 0] 0 : ℝ)⁻¹ • ![1, -1, 0])) := by
  have h := tendsto_atBot_of_neg (f := fun t => ((axis t).1 0)⁻¹ • (axis t).1)
    (tendsto_axis (ε := -1) (by norm_num))
  rwa [cons_val_zero, inv_one, one_smul]

theorem tendsto_axis_atTop : Filter.Tendsto (fun t => ((axis t).1 0)⁻¹ • (axis t).1) Filter.atTop
    (𝓝 ((![1, 1, 0] 0 : ℝ)⁻¹ • ![1, 1, 0])) := by
  have h := tendsto_axis (ε := 1) (by norm_num)
  simp only [one_mul] at h
  rwa [cons_val_zero, inv_one, one_smul]

/-- The horocycles of the Farey decoration at the two ends of the geodesic. -/
theorem ends_mem_decoration :
    ![1, -1, 0] ∈ sphereDecoration.vectors ∧ ![1, 1, 0] ∈ sphereDecoration.vectors := by
  refine ⟨⟨0, 1, isCoprime_zero_left.2 isUnit_one, ?_⟩, ⟨1, 0, isCoprime_one_left, ?_⟩⟩ <;>
    simp [ThricePunctured.sq]

/-- The arc is not a closed curve. -/
theorem not_isSimpleClosedCurve_axis : ¬ Surface.IsSimpleClosedCurve (range axisPoint) := by
  rintro ⟨γ, hγ, h⟩
  have hc : Continuous fun z : Circle => (γ z).1.1 1 :=
    (PiLp.continuous_apply 2 _ 1).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp hγ.continuous))
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨t, ht⟩ := h.subset ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := h.symm.subset ⟨|t| + 1, rfl⟩
  have h1 : (γ z).1.1 1 ≤ (γ w).1.1 1 := hz (mem_univ w)
  rw [hw, ← ht, axisPoint_val, axisPoint_val] at h1
  have h2 : cosh (|t| + 1) ≤ cosh t := (inv_le_inv₀ (cosh_pos _) (cosh_pos _)).1 h1
  rw [cosh_le_cosh, abs_of_nonneg (by positivity)] at h2
  linarith

/-- The lamination of the thrice-punctured sphere by the arc, with the orientations `ε` of the
holes. -/
def axisLamination (ε : pants.punctures → ℤˣ) : pants.FiniteXLamination where
  leaves := {range axisPoint}
  weight _ := 1
  orientation := ε
  isLeaf C hC := Or.inl (Finset.mem_singleton.1 hC ▸ isHoleArc_axis)
  weight_pos _ _ := one_pos
  pairwiseDisjoint := by
    rw [Finset.coe_singleton]
    exact pairwiseDisjoint_singleton _ _

end ComplementaryLemmas.ThricePunctured
