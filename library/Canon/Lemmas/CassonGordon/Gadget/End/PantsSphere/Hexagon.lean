/-
The upper hexagon of the plane identified with that of the sphere.
-/
import Canon.Lemmas.CassonGordon.Gadget.End.PantsSphere.Outline

/-!
# The upper hexagon of the plane

The closed upper half plane without the half discs of radius `1 / 4` about `0`, `1` and without
the outside of the half disc of radius `4` is parametrised by a square through the logarithm; the
same square parametrises the upper hexagon of the sphere by the cone over its outline.  So the
first hexagon goes to the second, the half circle of radius `1 / 4` about `0` or `1` by the disc
coordinate `4 x` or `4 (x - 1)`, that of radius `4` by `-4 / x`.

## Main results

* `CassonGordon.PantsSphere.continuousOn_hexagonMap`, `CassonGordon.PantsSphere.hexagonMap_injOn`,
  `CassonGordon.PantsSphere.hexagonMap_image`.
* `CassonGordon.PantsSphere.hexagonMap_of_norm_eq_quarter` and its two companions.
* `CassonGordon.PantsSphere.hexagonMap_snd_eq_zero_iff`.
-/

open Set Real Knot.PretzelCover

noncomputable section

namespace CassonGordon.PantsSphere

variable (σ : ℝ)

/-- The closed unit ball of the maximum norm. -/
def square : Set (ℝ × ℝ) := {Z | ‖Z‖ ≤ 1}

/-- The upper hexagon of the plane. -/
def hexagon : Set ℂ := {x | 0 ≤ x.im ∧ 1 / 4 ≤ ‖x‖ ∧ 1 / 4 ≤ ‖x - 1‖ ∧ ‖x‖ ≤ 4}

/-- The upper hexagon of the sphere. -/
def topHexagon : Set (ℂ × ℝ) := {q | q ∈ sphereTwo ∧ 0 ≤ q.2 ∧ ∀ i, 1 ≤ discRadius σ i q}

/-- The least argument in the hexagon at the distance `X` from the origin. -/
def floorAngle (X : ℝ) : ℝ := arccos ((X + 15 / 16 / X) / 2)

/-- The argument of the point of a square over `(a, c)`. -/
def heightAngle (Z : ℝ × ℝ) : ℝ :=
  floorAngle (exp (log 4 * Z.1)) + (Z.2 + 1) / 2 * (π - floorAngle (exp (log 4 * Z.1)))

/-- The hexagon of the plane parametrised by the square. -/
def planePoint (Z : ℝ × ℝ) : ℂ :=
  Complex.exp ((log 4 * Z.1 : ℝ) + (heightAngle Z : ℝ) * Complex.I)

/-- The horizontal part of the cone over the outline. -/
def horizontal (Z : ℝ × ℝ) : ℂ :=
  (‖Z‖ * rim σ (outline (‖Z‖⁻¹ • Z)) : ℝ) * outline (‖Z‖⁻¹ • Z)

/-- The hexagon of the sphere parametrised by the square. -/
def spherePoint (Z : ℝ × ℝ) : ℂ × ℝ := (horizontal σ Z, √(1 - ‖horizontal σ Z‖ ^ 2))

/-- **The hexagon of the plane sent to that of the sphere.** -/
def hexagonMap (x : ℂ) : ℂ × ℝ := spherePoint σ (Function.invFunOn planePoint square x)

/-! ### The plane -/

theorem isCompact_square : IsCompact square := by
  have : square = Metric.closedBall (0 : ℝ × ℝ) 1 := by ext; simp [square]
  rw [this]
  exact isCompact_closedBall _ _

theorem mem_square {Z : ℝ × ℝ} : Z ∈ square ↔ Z.1 ∈ Icc (-1) 1 ∧ Z.2 ∈ Icc (-1) 1 := by
  rw [square, mem_ofPred_eq, Prod.norm_def, max_le_iff, norm_eq_abs, norm_eq_abs, abs_le, abs_le]
  rfl

theorem floorAngle_lt_pi {X : ℝ} (hX : 0 < X) : floorAngle X < π :=
  (arccos_lt_pi_div_two.2 (by positivity)).trans (by linarith [pi_pos])

theorem heightAngle_mem {Z : ℝ × ℝ} (hZ : Z ∈ square) :
    heightAngle Z ∈ Icc (floorAngle (exp (log 4 * Z.1))) π := by
  obtain ⟨-, hc1, hc2⟩ := mem_square.1 hZ
  have h := floorAngle_lt_pi (exp_pos (log 4 * Z.1))
  constructor <;> unfold heightAngle <;> nlinarith

theorem norm_planePoint (Z : ℝ × ℝ) : ‖planePoint Z‖ = exp (log 4 * Z.1) := by
  rw [planePoint, Complex.norm_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem planePoint_eq (Z : ℝ × ℝ) :
    planePoint Z = (exp (log 4 * Z.1) : ℝ) *
      Complex.exp ((heightAngle Z : ℝ) * Complex.I) := by
  rw [planePoint, Complex.exp_add, Complex.ofReal_exp]

theorem re_planePoint (Z : ℝ × ℝ) :
    (planePoint Z).re = exp (log 4 * Z.1) * cos (heightAngle Z) := by
  rw [planePoint, Complex.exp_re]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
    mul_one, zero_add]

theorem im_planePoint (Z : ℝ × ℝ) :
    (planePoint Z).im = exp (log 4 * Z.1) * sin (heightAngle Z) := by
  rw [planePoint, Complex.exp_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
    mul_one, zero_add]

theorem continuous_planePoint : Continuous planePoint := by
  have h : Continuous fun Z : ℝ × ℝ => floorAngle (exp (log 4 * Z.1)) := by
    unfold floorAngle
    exact continuous_arccos.comp ((Continuous.add (by fun_prop)
      (continuous_const.div (by fun_prop) fun _ => (exp_pos _).ne')).div_const _)
  unfold planePoint heightAngle
  fun_prop

theorem sq_norm_sub_one (x : ℂ) : ‖x - 1‖ ^ 2 = ‖x‖ ^ 2 - 2 * x.re + 1 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
  ring

/-- Being outside the disc about one in polar coordinates. -/
theorem quarter_le_iff {X y : ℝ} (hX : 0 < X) (hy : y ∈ Icc 0 π) :
    1 / 16 ≤ X ^ 2 - 2 * (X * cos y) + 1 ↔ floorAngle X ≤ y := by
  have h : 1 / 16 ≤ X ^ 2 - 2 * (X * cos y) + 1 ↔ cos y ≤ (X + 15 / 16 / X) / 2 := by
    rw [show (X + 15 / 16 / X) / 2 = (X ^ 2 + 15 / 16) / (2 * X) by field_simp,
      le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  rw [h, floorAngle]
  constructor
  · intro hc
    calc arccos ((X + 15 / 16 / X) / 2) ≤ arccos (cos y) := arccos_le_arccos hc
      _ = y := arccos_cos hy.1 hy.2
  · intro hb
    rcases le_or_gt 1 ((X + 15 / 16 / X) / 2) with h1 | h1
    · exact (cos_le_one y).trans h1
    · calc cos y ≤ cos (arccos ((X + 15 / 16 / X) / 2)) :=
            cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hy.2 hb
        _ = _ := cos_arccos (le_trans (by norm_num) (show (0 : ℝ) ≤ _ by positivity)) h1.le

theorem planePoint_mem {Z : ℝ × ℝ} (hZ : Z ∈ square) : planePoint Z ∈ hexagon := by
  obtain ⟨h1, h2⟩ := heightAngle_mem hZ
  have h0 : (0 : ℝ) ≤ heightAngle Z := (arccos_nonneg _).trans h1
  obtain ⟨hX1, hX2⟩ := exp_log_four_mul_mem (mem_square.1 hZ).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [im_planePoint]
    exact mul_nonneg (exp_pos _).le (sin_nonneg_of_nonneg_of_le_pi h0 h2)
  · rwa [norm_planePoint]
  · have h := (quarter_le_iff (exp_pos _) ⟨h0, h2⟩).2 h1
    rw [← re_planePoint, ← norm_planePoint, ← sq_norm_sub_one] at h
    nlinarith [norm_nonneg (planePoint Z - 1)]
  · rwa [norm_planePoint]

theorem planePoint_injOn : InjOn planePoint square := by
  intro Z hZ Z' hZ' h
  have hb : ∀ {W : ℝ × ℝ}, W ∈ square → Complex.log (planePoint W) =
      ((log 4 * W.1 : ℝ) : ℂ) + (heightAngle W : ℝ) * Complex.I := fun {W} hW => by
    obtain ⟨h1, h2⟩ := heightAngle_mem hW
    rw [planePoint, Complex.log_exp] <;>
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, add_zero, zero_add] <;>
      linarith [pi_pos, show 0 ≤ floorAngle (exp (log 4 * W.1)) from arccos_nonneg _]
  have e := congrArg Complex.log h
  rw [hb hZ, hb hZ'] at e
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
    mul_one, zero_add] at e1 e2
  have ha := mul_left_cancel₀ (log_pos (by norm_num : (1 : ℝ) < 4)).ne' e1
  refine Prod.ext ha ?_
  unfold heightAngle at e2
  rw [ha] at e2
  have hp := floorAngle_lt_pi (exp_pos (log 4 * Z'.1))
  have := mul_right_cancel₀ (sub_ne_zero.2 hp.ne') (add_left_cancel e2)
  linarith

theorem exists_planePoint_eq {x : ℂ} (hx : x ∈ hexagon) : ∃ Z ∈ square, planePoint Z = x := by
  obtain ⟨him, h1, h2, h3⟩ := hx
  have hX : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.1 hX
  have hy : Complex.arg x ∈ Icc 0 π := ⟨Complex.arg_nonneg_iff.2 him, Complex.arg_le_pi x⟩
  have hre : x.re = ‖x‖ * cos (Complex.arg x) := (Complex.norm_mul_cos_arg x).symm
  have hb : floorAngle ‖x‖ ≤ Complex.arg x := by
    rw [← quarter_le_iff hX hy, ← hre, ← sq_norm_sub_one]
    nlinarith
  have hp := floorAngle_lt_pi hX
  have hl : 0 < log (4 : ℝ) := log_pos (by norm_num)
  let Z : ℝ × ℝ := (log ‖x‖ / log 4, 2 * ((Complex.arg x - floorAngle ‖x‖) / (π - floorAngle ‖x‖)) - 1)
  have hexp : exp (log 4 * Z.1) = ‖x‖ := by
    rw [mul_div_cancel₀ _ hl.ne', exp_log hX]
  have hlo : -log 4 ≤ log ‖x‖ := by
    rw [← log_inv]
    exact log_le_log (by norm_num) (by linarith)
  refine ⟨Z, mem_square.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ hl]; linarith
  · rw [div_le_one hl]; exact log_le_log hX h3
  · have : 0 ≤ (Complex.arg x - floorAngle ‖x‖) / (π - floorAngle ‖x‖) :=
      div_nonneg (by linarith) (by linarith)
    show -1 ≤ 2 * _ - 1
    linarith
  · have : (Complex.arg x - floorAngle ‖x‖) / (π - floorAngle ‖x‖) ≤ 1 :=
      (div_le_one (by linarith)).2 (by linarith [hy.2])
    show 2 * _ - 1 ≤ (1 : ℝ)
    linarith
  · have hh : heightAngle Z = Complex.arg x := by
      rw [heightAngle, hexp]
      simp only [Z]
      field_simp [(sub_pos.2 hp).ne']
      ring
    rw [planePoint_eq, hexp, hh, Complex.norm_mul_exp_arg_mul_I]

theorem hexagon_eq_image : planePoint '' square = hexagon :=
  Subset.antisymm (image_subset_iff.2 fun _ h => planePoint_mem h) fun _ h => exists_planePoint_eq h

theorem hexagonMap_planePoint {Z : ℝ × ℝ} (hZ : Z ∈ square) :
    hexagonMap σ (planePoint Z) = spherePoint σ Z := by
  rw [hexagonMap, planePoint_injOn.leftInvOn_invFunOn hZ]

/-! ### The sphere -/

theorem inv_norm_smul_mem_border {Z : ℝ × ℝ} (hZ : Z ≠ 0) : ‖Z‖⁻¹ • Z ∈ border := by
  rw [border, mem_ofPred_eq, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hZ)]

theorem spherePoint_of_mem_border {Z : ℝ × ℝ} (hZ : Z ∈ border) :
    spherePoint σ Z = ((rim σ (outline Z) : ℂ) * outline Z, √(1 - rim σ (outline Z) ^ 2)) := by
  have h : ‖Z‖ = 1 := hZ
  have hh : horizontal σ Z = (rim σ (outline Z) : ℂ) * outline Z := by
    rw [horizontal, h, inv_one, one_smul, one_mul]
  rw [spherePoint, hh, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_eq_abs, sq_abs]

variable {σ}
variable (hσ : 0 < σ) (hσ1 : σ < 1)
include hσ hσ1

theorem norm_horizontal (Z : ℝ × ℝ) :
    ‖horizontal σ Z‖ = ‖Z‖ * rim σ (outline (‖Z‖⁻¹ • Z)) := by
  rw [horizontal, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg Z) (rim_pos hσ hσ1 _).le)]

omit hσ hσ1 in
theorem norm_horizontal_le (Z : ℝ × ℝ) : ‖horizontal σ Z‖ ≤ ‖Z‖ := by
  rw [horizontal, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_mul, norm_norm,
    Real.norm_of_nonneg (show 0 ≤ rim σ _ from sqrt_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg Z) (rim_le_one _)

theorem continuousOn_spherePoint : ContinuousOn (spherePoint σ) square := by
  have h : Continuous fun Z : ℝ × ℝ => horizontal σ Z := by
    rw [continuous_iff_continuousAt]
    intro Z
    rcases eq_or_ne Z 0 with rfl | hZ
    · rw [ContinuousAt, show horizontal σ 0 = 0 by simp [horizontal]]
      exact squeeze_zero_norm norm_horizontal_le
        (by simpa using (continuous_norm (E := ℝ × ℝ)).tendsto 0)
    · have hO : IsOpen {W : ℝ × ℝ | W ≠ 0} := isOpen_ne
      have hc : ContinuousOn (fun W : ℝ × ℝ => outline (‖W‖⁻¹ • W)) {W | W ≠ 0} :=
        continuousOn_outline.comp (ContinuousOn.smul (continuous_norm.continuousOn.inv₀
          fun W hW => norm_ne_zero_iff.2 hW) continuousOn_id) fun W hW => inv_norm_smul_mem_border hW
      refine ((ContinuousOn.mul ?_ (continuous_subtype_val.comp_continuousOn hc)).continuousAt
        (hO.mem_nhds hZ))
      exact Complex.continuous_ofReal.comp_continuousOn
        (continuous_norm.continuousOn.mul ((continuous_rim hσ hσ1).comp_continuousOn hc))
  exact (h.prodMk (by fun_prop)).continuousOn

theorem spherePoint_mem {Z : ℝ × ℝ} (hZ : Z ∈ square) : spherePoint σ Z ∈ topHexagon σ := by
  have hn : ‖horizontal σ Z‖ ≤ 1 := (norm_horizontal_le Z).trans hZ
  have hs : spherePoint σ Z ∈ sphereTwo := by
    show ‖horizontal σ Z‖ ^ 2 + √(1 - ‖horizontal σ Z‖ ^ 2) ^ 2 = 1
    rw [sq_sqrt (by nlinarith [norm_nonneg (horizontal σ Z)])]
    ring
  refine ⟨hs, sqrt_nonneg _, ?_⟩
  rcases eq_or_ne (horizontal σ Z) 0 with h0 | h0
  · exact fun i => (discRadius_eq_one_of_fst_eq_zero hσ hσ1 hs h0).ge
  · refine (forall_one_le_iff hσ hσ1 hs (e := outline (‖Z‖⁻¹ • Z)) ?_ h0).2 ?_
    · show horizontal σ Z = (‖horizontal σ Z‖ : ℂ) * _
      rw [norm_horizontal hσ hσ1]
      rfl
    · rw [spherePoint, norm_horizontal hσ hσ1]
      exact mul_le_of_le_one_left (rim_pos hσ hσ1 _).le hZ

theorem spherePoint_injOn : InjOn (spherePoint σ) square := by
  intro Z _ Z' _ h
  have e : horizontal σ Z = horizontal σ Z' := congrArg Prod.fst h
  have en := congrArg (‖·‖) e
  simp only [norm_horizontal hσ hσ1] at en
  rcases eq_or_ne Z 0 with rfl | hZ
  · rw [norm_zero, zero_mul, eq_comm, mul_eq_zero, or_iff_left (rim_pos hσ hσ1 _).ne',
      norm_eq_zero] at en
    exact en.symm
  · have hr := mul_pos (norm_pos_iff.2 hZ) (rim_pos hσ hσ1 (outline (‖Z‖⁻¹ • Z)))
    have hZ' : Z' ≠ 0 := by
      rintro rfl
      rw [norm_zero, zero_mul] at en
      linarith
    unfold horizontal at e
    rw [← en] at e
    have eo : outline (‖Z‖⁻¹ • Z) = outline (‖Z'‖⁻¹ • Z') :=
      Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') e)
    rw [← eo] at en
    have hn := mul_right_cancel₀ (rim_pos hσ hσ1 _).ne' en
    have es := outline_injOn (inv_norm_smul_mem_border hZ) (inv_norm_smul_mem_border hZ') eo
    rw [hn] at es
    exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hZ')) es

theorem exists_spherePoint_eq {q : ℂ × ℝ} (hq : q ∈ topHexagon σ) :
    ∃ Z ∈ square, spherePoint σ Z = q := by
  obtain ⟨hs, h0, h⟩ := hq
  have hsq : ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 := hs
  suffices ∃ Z ∈ square, horizontal σ Z = q.1 by
    obtain ⟨Z, hZ, e⟩ := this
    refine ⟨Z, hZ, Prod.ext e ?_⟩
    show √(1 - ‖horizontal σ Z‖ ^ 2) = q.2
    rw [e, show 1 - ‖q.1‖ ^ 2 = q.2 ^ 2 by linarith, sqrt_sq h0]
  rcases eq_or_ne q.1 0 with hq0 | hq0
  · exact ⟨0, by simp [square], by simp [horizontal, hq0]⟩
  have hn := norm_pos_iff.2 hq0
  obtain ⟨W, hW, e⟩ := exists_outline_eq (Circle.exp (Complex.arg q.1))
  have hdir : q.1 = (‖q.1‖ : ℂ) * Circle.exp (Complex.arg q.1) := by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hle := (forall_one_le_iff hσ hσ1 hs hdir hq0).1 h
  have hr := rim_pos hσ hσ1 (Circle.exp (Complex.arg q.1))
  set t := ‖q.1‖ / rim σ (Circle.exp (Complex.arg q.1))
  have ht : 0 < t := div_pos hn hr
  have hW1 : ‖W‖ = 1 := hW
  have htn : ‖t • W‖ = t := by rw [norm_smul, hW1, mul_one, Real.norm_of_nonneg ht.le]
  refine ⟨t • W, show ‖t • W‖ ≤ 1 from htn.trans_le ((div_le_one hr).2 hle), ?_⟩
  rw [horizontal, htn, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, e, div_mul_cancel₀ _ hr.ne']
  exact hdir.symm

theorem sphere_image : spherePoint σ '' square = topHexagon σ :=
  Subset.antisymm (image_subset_iff.2 fun _ h => spherePoint_mem hσ hσ1 h)
    fun _ h => exists_spherePoint_eq hσ hσ1 h

/-! ### The map -/

theorem continuousOn_hexagonMap : ContinuousOn (hexagonMap σ) hexagon := by
  refine continuousOn_iff_isClosed.2 fun t ht => ?_
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 (continuousOn_spherePoint hσ hσ1) t ht
  refine ⟨planePoint '' (u ∩ square),
    ((isCompact_square.inter_left hu).image continuous_planePoint).isClosed, ?_⟩
  rw [← hexagon_eq_image]
  ext x
  constructor
  · rintro ⟨hx, Z, hZ, rfl⟩
    refine ⟨⟨Z, ?_, rfl⟩, mem_image_of_mem _ hZ⟩
    rw [← hu']
    exact ⟨by rwa [mem_preimage, hexagonMap_planePoint σ hZ] at hx, hZ⟩
  · rintro ⟨⟨Z, hZ, rfl⟩, -⟩
    rw [← hu'] at hZ
    exact ⟨by rw [mem_preimage, hexagonMap_planePoint σ hZ.2]; exact hZ.1,
      mem_image_of_mem _ hZ.2⟩

theorem hexagonMap_injOn : InjOn (hexagonMap σ) hexagon := by
  rw [← hexagon_eq_image]
  rintro _ ⟨Z, hZ, rfl⟩ _ ⟨Z', hZ', rfl⟩ h
  rw [hexagonMap_planePoint σ hZ, hexagonMap_planePoint σ hZ'] at h
  rw [spherePoint_injOn hσ hσ1 hZ hZ' h]

theorem hexagonMap_image : hexagonMap σ '' hexagon = topHexagon σ := by
  rw [← hexagon_eq_image, image_image, ← sphere_image hσ hσ1]
  exact image_congr fun Z hZ => hexagonMap_planePoint σ hZ

/-- The cone over the outline on a half circle. -/
theorem hexagonMap_eq_disc {Z : ℝ × ℝ} (hZ : Z ∈ border) (i : Fin 3) {w : ℂ} (hw : ‖w‖ = 1)
    (him : 0 ≤ w.im) (e : outline Z = Circle.exp (bandAngle i + w.re)) :
    hexagonMap σ (planePoint Z) = disc σ i w := by
  rw [hexagonMap_planePoint σ (show ‖Z‖ ≤ 1 from hZ.le), spherePoint_of_mem_border σ hZ,
    ← rim_mul_eq_disc hσ hσ1 i hw him, e]
  refine Prod.ext rfl ?_
  show √(1 - rim σ _ ^ 2) = lowest σ _
  have h1 := lowest_lt_one hσ hσ1 (Circle.exp (bandAngle i + w.re))
  have h0 := lowest_nonneg hσ (Circle.exp (bandAngle i + w.re))
  rw [rim, sq_sqrt (by nlinarith), sub_sub_cancel, sqrt_sq h0]

theorem hexagonMap_of_norm_eq_quarter {x : ℂ} (hx : x ∈ hexagon) (h : ‖x‖ = 1 / 4) :
    hexagonMap σ x = disc σ 0 (4 * x) := by
  obtain ⟨Z, hZ, rfl⟩ := exists_planePoint_eq hx
  have hX : exp (log 4 * Z.1) = 1 / 4 := (norm_planePoint Z).symm.trans h
  have ha : Z.1 = -1 := by
    have e := congrArg log hX
    rw [log_exp, one_div, log_inv] at e
    exact mul_left_cancel₀ (log_pos (by norm_num : (1 : ℝ) < 4)).ne' (e.trans (mul_neg_one _).symm)
  have hy : heightAngle Z = π * (Z.2 + 1) / 2 := by
    rw [heightAngle, hX, floorAngle, arccos_eq_zero.2 (by norm_num)]
    ring
  obtain ⟨h1, h2⟩ := mem_square.1 hZ
  refine hexagonMap_eq_disc hσ hσ1 (mem_border.2 ⟨h1, h2, Or.inl ha⟩) 0 ?_ ?_ ?_
  · rw [norm_mul, h]; norm_num
  · simpa using hx.1
  · rw [outline_left ha]
    congr 1
    simp [re_planePoint, hX, hy, leftAngle, bandAngle]

theorem hexagonMap_of_norm_eq_four {x : ℂ} (hx : x ∈ hexagon) (h : ‖x‖ = 4) :
    hexagonMap σ x = disc σ 2 (-(4 / x)) := by
  obtain ⟨Z, hZ, rfl⟩ := exists_planePoint_eq hx
  have hX : exp (log 4 * Z.1) = 4 := (norm_planePoint Z).symm.trans h
  have ha : Z.1 = 1 := by
    have e := congrArg log hX
    rw [log_exp] at e
    exact mul_left_cancel₀ (log_pos (by norm_num : (1 : ℝ) < 4)).ne' (e.trans (mul_one _).symm)
  have hy : heightAngle Z = π * (Z.2 + 1) / 2 := by
    rw [heightAngle, hX, floorAngle, arccos_eq_zero.2 (by norm_num)]
    ring
  obtain ⟨h1, h2⟩ := mem_square.1 hZ
  have hn : Complex.normSq (planePoint Z) = 16 := by
    rw [← Complex.sq_norm, h]
    norm_num
  refine hexagonMap_eq_disc hσ hσ1 (mem_border.2 ⟨h1, h2, Or.inr (Or.inr (Or.inl ha))⟩) 2 ?_ ?_ ?_
  · rw [norm_neg, norm_div, h]; norm_num
  · simp only [Complex.neg_im, Complex.div_im, hn]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, zero_div, zero_sub, neg_neg]
    have := hx.1
    positivity
  · rw [outline_right ha]
    congr 1
    simp only [Complex.neg_re, Complex.div_re, hn, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      zero_div, add_zero, re_planePoint, hX, hy, rightAngle, bandAngle]
    norm_num
    ring

theorem hexagonMap_of_norm_sub_one {x : ℂ} (hx : x ∈ hexagon) (h : ‖x - 1‖ = 1 / 4) :
    hexagonMap σ x = disc σ 1 (4 * (x - 1)) := by
  obtain ⟨Z, hZ, rfl⟩ := exists_planePoint_eq hx
  have hsq := sq_norm_sub_one (planePoint Z)
  rw [h, norm_planePoint, re_planePoint] at hsq
  set X := exp (log 4 * Z.1) with hXdef
  have hX : 0 < X := exp_pos _
  have hlo : 3 / 4 ≤ X := by
    have := norm_sub_norm_le (1 : ℂ) (planePoint Z)
    rw [norm_one, norm_planePoint, norm_sub_rev, h] at this
    linarith
  have hhi : X ≤ 5 / 4 := by
    have := norm_le_norm_add_norm_sub' (planePoint Z) (1 : ℂ)
    rw [norm_one, norm_planePoint, h] at this
    linarith
  have hcos : cos (heightAngle Z) = (X + 15 / 16 / X) / 2 := by
    field_simp
    linear_combination (norm := ring_nf) 16 * hsq
  have hc : Z.2 = -1 := by
    obtain ⟨g1, g2⟩ := heightAngle_mem hZ
    have hb : floorAngle X = heightAngle Z := by
      rw [floorAngle, ← hcos, arccos_cos ((arccos_nonneg _).trans g1) g2]
    have e : (Z.2 + 1) / 2 * (π - floorAngle X) = 0 := by
      have e' : heightAngle Z = floorAngle X + (Z.2 + 1) / 2 * (π - floorAngle X) := rfl
      linarith
    rcases mul_eq_zero.1 e with e | e
    · linarith
    · linarith [floorAngle_lt_pi hX]
  obtain ⟨h1, h2⟩ := mem_square.1 hZ
  refine hexagonMap_eq_disc hσ hσ1 (mem_border.2 ⟨h1, h2, Or.inr (Or.inl hc)⟩) 1 ?_ ?_ ?_
  · rw [norm_mul, h]; norm_num
  · simpa using hx.1
  · rw [outline_bottom hc]
    congr 1
    rw [bottomAngle, ← hXdef, bump, min_eq_right hlo, min_eq_left hhi, max_eq_right hlo,
      max_eq_right hhi]
    simp only [bandAngle, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re,
      Complex.one_re, zero_mul, sub_zero, re_planePoint, ← hXdef]
    norm_num
    linarith

omit hσ1 in
/-- A direction between two discs. -/
theorem gap_exp_eq_one (hσ1 : σ < 1) {φ : ℝ} (h : φ ∈ Icc 1 (2 * π - 1))
    (h1 : 1 ≤ |φ - 2 * π / 3|) (h2 : 1 ≤ |φ - 4 * π / 3|) : gap σ (Circle.exp φ) = 1 := by
  refine Finset.prod_eq_one fun j _ => discRadius_exp_eq_one hσ hσ1 ?_ ?_ <;>
    fin_cases j <;> simp [bandAngle]
  · exact le_abs.2 (Or.inl h.1)
  · exact h1
  · rwa [show (2 : ℝ) * π * 2 / 3 = 4 * π / 3 by ring]
  all_goals rw [abs_le]; constructor <;> linarith [h.1, h.2, pi_gt_three]

theorem hexagonMap_snd_eq_zero_iff {x : ℂ} (hx : x ∈ hexagon) :
    (hexagonMap σ x).2 = 0 ↔ x.im = 0 := by
  have hd : ∀ {i : Fin 3} {w : ℂ}, hexagonMap σ x = disc σ i w →
      ((hexagonMap σ x).2 = 0 ↔ w.im = 0) := fun {i w} e => by
    rw [e]
    exact mul_eq_zero.trans (or_iff_right hσ.ne')
  by_cases hA : ‖x‖ = 1 / 4
  · simpa using hd (hexagonMap_of_norm_eq_quarter hσ hσ1 hx hA)
  by_cases hB : ‖x - 1‖ = 1 / 4
  · simpa using hd (hexagonMap_of_norm_sub_one hσ hσ1 hx hB)
  by_cases hC : ‖x‖ = 4
  · have hn : Complex.normSq x ≠ 0 := by rw [← Complex.sq_norm, hC]; norm_num
    refine (hd (hexagonMap_of_norm_eq_four hσ hσ1 hx hC)).trans ?_
    simp [Complex.div_im, hn]
  obtain ⟨Z, hZ, rfl⟩ := exists_planePoint_eq hx
  obtain ⟨ha, hc⟩ := mem_square.1 hZ
  obtain ⟨hXlo, hXhi⟩ := exp_log_four_mul_mem ha
  set X := exp (log 4 * Z.1) with hXdef
  obtain ⟨g1, g2⟩ := heightAngle_mem hZ
  have g0 : 0 ≤ heightAngle Z := (arccos_nonneg _).trans g1
  have hp := floorAngle_lt_pi (exp_pos (log 4 * Z.1))
  have he : heightAngle Z = floorAngle X + (Z.2 + 1) / 2 * (π - floorAngle X) := rfl
  rw [hexagonMap_planePoint σ hZ, im_planePoint, mul_eq_zero, or_iff_right (exp_pos _).ne']
  constructor
  · intro h
    have hge : 1 ≤ ‖horizontal σ Z‖ := by
      have := sqrt_eq_zero'.1 h
      nlinarith [norm_nonneg (horizontal σ Z)]
    have hZ1 : ‖Z‖ = 1 := le_antisymm hZ (hge.trans (norm_horizontal_le Z))
    obtain ⟨-, -, hside⟩ := mem_border.1 (show Z ∈ border from hZ1)
    rcases hside with hs | hs | hs | hs
    · refine absurd ((norm_planePoint Z).trans ?_) hA
      rw [hs, mul_neg_one, exp_neg, exp_log (by norm_num), one_div]
    · rw [he, hs]
      norm_num
      rcases le_or_gt 1 ((X + 15 / 16 / X) / 2) with h1 | h1
      · rw [floorAngle, arccos_eq_zero.2 h1, sin_zero]
      · refine absurd ?_ hB
        have h' : ‖planePoint Z - 1‖ ^ 2 = (1 / 4) ^ 2 := by
          rw [sq_norm_sub_one, norm_planePoint, re_planePoint, ← hXdef, he, hs]
          norm_num
          rw [floorAngle, cos_arccos (le_trans (by norm_num) (show (0 : ℝ) ≤ _ by positivity)) h1.le]
          field_simp
          ring
        nlinarith [norm_nonneg (planePoint Z - 1)]
    · refine absurd ((norm_planePoint Z).trans ?_) hC
      rw [hs, mul_one, exp_log (by norm_num)]
    · rw [he, hs]
      norm_num
  · intro h
    rcases (g0.lt_or_eq) with hpos | hzero
    · have hpi : heightAngle Z = π := by
        by_contra hne
        exact (sin_pos_of_pos_of_lt_pi hpos (lt_of_le_of_ne g2 hne)).ne' h
      have hc1 : Z.2 = 1 := by nlinarith
      have hg : gap σ (outline Z) = 1 := by
        rw [outline_top hc1]
        refine gap_exp_eq_one hσ hσ1 ⟨?_, ?_⟩ (le_abs.2 (Or.inl ?_)) (le_abs.2 (Or.inl ?_)) <;>
          unfold topAngle <;> nlinarith [pi_gt_three, ha.1, ha.2]
      rw [spherePoint_of_mem_border σ (mem_border.2 ⟨ha, hc, Or.inr (Or.inr (Or.inr hc1))⟩),
        (rim_eq_one_iff hσ hσ1 _).2 hg]
      simp
    · have hb : floorAngle X = 0 := le_antisymm (g1.trans hzero.ge) (arccos_nonneg _)
      have hc1 : Z.2 = -1 := by
        rw [hb] at he
        nlinarith [pi_pos]
      have hX : X ≤ 3 / 4 ∨ 5 / 4 ≤ X := by
        have h' := (quarter_le_iff (exp_pos (log 4 * Z.1)) ⟨g0, g2⟩).2 g1
        rw [← hzero, cos_zero, mul_one, ← hXdef] at h'
        by_contra hcon
        push Not at hcon
        nlinarith
      have hg : gap σ (outline Z) = 1 := by
        have hm := strictMonoOn_bump.monotoneOn
        have b3 : bump (3 / 4) = 2 * π / 3 - 1 := by norm_num [bump]; ring
        have b5 : bump (5 / 4) = 2 * π / 3 + 1 := by norm_num [bump]; ring
        have hlo := hm ⟨le_rfl, by norm_num⟩ ⟨hXlo, hXhi⟩ hXlo
        have hhi := hm ⟨hXlo, hXhi⟩ ⟨by norm_num, le_rfl⟩ hXhi
        rw [bump_quarter] at hlo
        rw [bump_four] at hhi
        rw [outline_bottom hc1]
        refine gap_exp_eq_one hσ hσ1 ⟨hlo, ?_⟩ (le_abs.2 ?_) (le_abs.2 (Or.inr ?_)) <;>
          rw [bottomAngle, ← hXdef]
        · linarith [pi_gt_three]
        · rcases hX with hX | hX
          · exact Or.inr (by linarith [hm ⟨hXlo, hXhi⟩ ⟨by norm_num, by norm_num⟩ hX])
          · exact Or.inl (by linarith [hm ⟨by norm_num, by norm_num⟩ ⟨hXlo, hXhi⟩ hX])
        · linarith
      rw [spherePoint_of_mem_border σ (mem_border.2 ⟨ha, hc, Or.inr (Or.inl hc1)⟩),
        (rim_eq_one_iff hσ hσ1 _).2 hg]
      simp

end CassonGordon.PantsSphere
