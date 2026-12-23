/-
Plumbing of two families over the disc along an end of the strip: the model of a rectangle near
the two ends of its modulus.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.HeegaardFloer.CauchyRiemann
import Canon.Lemmas.HeegaardFloer.StripMap
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The model of the rectangle

In the coordinates `s + i t` of the strip the translation by `R` is the automorphism
`stripShift R` of the disc.  Two families over the disc, the first equal to a path `P` of the
strip coordinate on the end `t > T` and the second on the end `t < -T`, are plumbed for `R ≥ T`
into one family: the first translated down and the second translated up by `R`, joined on the
middle of the strip, where both are `P`.  With the families of two triangles this is the family
of a rectangle with the vertices `-i`, `stripShift (-R) (-1)`, `stripShift R (-1)`, `i`, which
for `R → ∞` degenerates into the two triangles (Ozsváth and Szabó, §8.4.3).  There are no error
terms: on each of two overlapping open sets that cover the disc the family is a translate.

The ends are written as the inequalities `e^{πT} |1 - i z| < |1 + i z|` for `t < -T` and
`e^{πT} |1 + i z| < |1 - i z|` for `t > T`.

## Main results

* `FloerAnalysis.stripShift`: the translation, with its group law and its action on the ends.
* `FloerAnalysis.plumb_eq_left`, `FloerAnalysis.plumb_eq_right`: the plumbed family is a
  translate on each of the two open sets.
* `FloerAnalysis.contMDiffOn_plumb`: it is smooth when the two families are.
* `FloerAnalysis.plumb_eq_of_incoming`, `FloerAnalysis.plumb_eq_of_outgoing`: its two ends.
* `FloerAnalysis.mfderiv_comp_stripShift_I_eq`: a map that is holomorphic for the plumbed family
  is, translated back, holomorphic for either family.
-/

open Complex Set Metric Filter HeegaardFloer
open scoped Real Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

/-! ### Translations -/

/-- The translation of the strip by `R` in the direction of `t`, as a map of the disc. -/
def stripShift (R : ℝ) (z : ℂ) : ℂ :=
  diskTranslationFun (-Real.tanh (π * R / 2)) z

/-- The parameter of a translation has modulus less than one. -/
theorem abs_neg_tanh_lt_one (x : ℝ) : |-Real.tanh x| < 1 := by
  rw [abs_neg]
  exact Real.abs_tanh_lt_one _

/-- A translation keeps the closed disc. -/
theorem norm_stripShift_le (R : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖stripShift R z‖ ≤ 1 :=
  norm_diskTranslationFun_le (abs_neg_tanh_lt_one _) hz

/-- A translation keeps the open disc. -/
theorem norm_stripShift_lt (R : ℝ) {z : ℂ} (hz : ‖z‖ < 1) : ‖stripShift R z‖ < 1 :=
  norm_diskTranslationFun_lt (abs_neg_tanh_lt_one _) hz

/-- A translation keeps the circle. -/
theorem norm_stripShift_eq (R : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : ‖stripShift R z‖ = 1 :=
  norm_diskTranslationFun_eq (abs_neg_tanh_lt_one _) hz

/-- A translation fixes `i`. -/
theorem stripShift_I (R : ℝ) : stripShift R I = I :=
  diskTranslationFun_I (abs_neg_tanh_lt_one _)

/-- A translation fixes `-i`. -/
theorem stripShift_neg_I (R : ℝ) : stripShift R (-I) = -I :=
  diskTranslationFun_neg_I (abs_neg_tanh_lt_one _)

/-- The translation by zero is the identity. -/
theorem stripShift_zero (z : ℂ) : stripShift 0 z = z := by
  simp [stripShift, diskTranslationFun_zero]

/-- Translations add up. -/
theorem stripShift_add (a b : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    stripShift a (stripShift b z) = stripShift (a + b) z := by
  rw [stripShift, stripShift, stripShift,
    diskTranslationFun_comp (abs_neg_tanh_lt_one _) (abs_neg_tanh_lt_one _) hz]
  congr 1
  rw [show π * (a + b) / 2 = π * a / 2 + π * b / 2 by ring, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add]
  have h1 := Real.cosh_pos (π * a / 2)
  have h2 := Real.cosh_pos (π * b / 2)
  field_simp
  ring

/-- The two translations by `R` are inverse to each other. -/
theorem stripShift_neg_stripShift (R : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    stripShift (-R) (stripShift R z) = z := by
  rw [stripShift_add _ _ hz, neg_add_cancel, stripShift_zero]

/-- The translations do not change the strip coordinate. -/
theorem stripCoordinate_stripShift (R : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    stripCoordinate (stripShift R z) = stripCoordinate z := by
  rw [stripCoordinate, stripCoordinate, stripShift,
    arg_diskTranslationFun (abs_neg_tanh_lt_one _) hz]

/-- The translation is complex differentiable on the closed disc. -/
theorem exists_hasDerivAt_stripShift (R : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (stripShift R) c z := by
  set c : ℝ := -Real.tanh (π * R / 2) with hc
  have hlt : |c| < 1 := abs_neg_tanh_lt_one _
  have hne := one_add_I_mul_ne_zero hlt hz
  refine ⟨_, div_ne_zero ?_ (pow_ne_zero 2 hne), hasDerivAt_diskTranslationFun c hne⟩
  have h1 : (1 : ℝ) - c ^ 2 ≠ 0 := by
    have := abs_lt.1 hlt
    nlinarith
  exact_mod_cast h1

/-- The translation is smooth on the closed disc. -/
theorem contDiffOn_stripShift (R : ℝ) :
    ContDiffOn ℝ ∞ (stripShift R) (closedBall 0 1) := fun z hz => by
  have hne := one_add_I_mul_ne_zero (abs_neg_tanh_lt_one (π * R / 2))
    (mem_closedBall_zero_iff.1 hz)
  exact (((contDiffAt_id.sub contDiffAt_const).div
    ((contDiffAt_const (c := (1 : ℂ))).add (contDiffAt_const.mul contDiffAt_id))
      hne).restrict_scalars ℝ).contDiffWithinAt

/-- The translations multiply the ratio of `|1 - i z|` and `|1 + i z|` by `e^{πR}`. -/
theorem norm_one_sub_I_mul_stripShift (R : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ k : ℝ, 0 < k ∧ ‖1 - I * stripShift R z‖ = k * (Real.exp (π * R) * ‖1 - I * z‖) ∧
      ‖1 + I * stripShift R z‖ = k * ‖1 + I * z‖ := by
  set c : ℝ := -Real.tanh (π * R / 2) with hc
  have hlt : |c| < 1 := abs_neg_tanh_lt_one _
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hlt
  have hD := one_add_I_mul_ne_zero hlt hz
  have hDpos : 0 < ‖1 + I * (c : ℂ) * z‖ := norm_pos_iff.2 hD
  have hTD : stripShift R z * (1 + I * c * z) = z - I * c := by
    rw [stripShift, diskTranslationFun, div_mul_cancel₀ _ hD]
  have hnum : (1 + I * stripShift R z) * (1 + I * c * z) = ((1 + c : ℝ) : ℂ) * (1 + I * z) := by
    push_cast
    linear_combination I * hTD - (c : ℂ) * I_mul_I
  have hden : (1 - I * stripShift R z) * (1 + I * c * z) = ((1 - c : ℝ) : ℂ) * (1 - I * z) := by
    push_cast
    linear_combination (-I) * hTD + (c : ℂ) * I_mul_I
  have hexp : 1 - c = Real.exp (π * R) * (1 + c) := by
    have hx : Real.exp (π * R) = Real.exp (π * R / 2) * Real.exp (π * R / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpos := add_pos (Real.exp_pos (π * R / 2)) (Real.exp_pos (-(π * R / 2)))
    have hy : Real.exp (π * R / 2) * Real.exp (-(π * R / 2)) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [hc, Real.tanh_eq, hx]
    field_simp
    linear_combination (-2 * Real.exp (π * R / 2)) * hy
  refine ⟨(1 + c) / ‖1 + I * (c : ℂ) * z‖, div_pos (by linarith) hDpos, ?_, ?_⟩
  · have h := congrArg norm hden
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - c),
      hexp] at h
    field_simp
    linear_combination h
  · have h := congrArg norm hnum
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 + c)] at h
    field_simp
    linear_combination h

/-- A translate lies below the height `-T` exactly when the point lies below `-(T + R)`. -/
theorem incoming_stripShift_iff (R T : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Real.exp (π * T) * ‖1 - I * stripShift R z‖ < ‖1 + I * stripShift R z‖ ↔
      Real.exp (π * (T + R)) * ‖1 - I * z‖ < ‖1 + I * z‖ := by
  obtain ⟨k, hk, h1, h2⟩ := norm_one_sub_I_mul_stripShift R hz
  rw [h1, h2, mul_add, Real.exp_add, mul_left_comm (Real.exp (π * T)) k, mul_assoc]
  exact mul_lt_mul_iff_right₀ hk

/-- A translate lies above the height `T` exactly when the point lies above `T - R`. -/
theorem outgoing_stripShift_iff (R T : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Real.exp (π * T) * ‖1 + I * stripShift R z‖ < ‖1 - I * stripShift R z‖ ↔
      Real.exp (π * (T - R)) * ‖1 + I * z‖ < ‖1 - I * z‖ := by
  obtain ⟨k, hk, h1, h2⟩ := norm_one_sub_I_mul_stripShift R hz
  rw [h1, h2, mul_left_comm (Real.exp (π * T)) k, mul_lt_mul_iff_right₀ hk]
  have hE : Real.exp (π * T) = Real.exp (π * R) * Real.exp (π * (T - R)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hE, mul_assoc]
  exact mul_lt_mul_iff_right₀ (Real.exp_pos _)

/-- The height is negative exactly where `|1 - i z| < |1 + i z|`. -/
theorem normSq_one_sub_sub_normSq_one_add (z : ℂ) :
    normSq (1 - I * z) - normSq (1 + I * z) = 4 * z.im := by
  simp [normSq_apply]
  ring

/-- Below the real axis a point is in every incoming end of negative size. -/
theorem incoming_of_im_nonpos {K : ℝ} (hK : K < 0) {z : ℂ} (hz : z.im ≤ 0) :
    Real.exp (π * K) * ‖1 - I * z‖ < ‖1 + I * z‖ := by
  have hle : ‖1 - I * z‖ ≤ ‖1 + I * z‖ := by
    have h := normSq_one_sub_sub_normSq_one_add z
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  have hpos : 0 < ‖1 + I * z‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have hzI : z = I := by linear_combination (-I) * h + z * I_mul_I
    rw [hzI, I_im] at hz
    linarith
  have hlt : Real.exp (π * K) < 1 := Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.pi_pos hK)
  calc Real.exp (π * K) * ‖1 - I * z‖ ≤ Real.exp (π * K) * ‖1 + I * z‖ :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ < 1 * ‖1 + I * z‖ := mul_lt_mul_of_pos_right hlt hpos
    _ = ‖1 + I * z‖ := one_mul _

/-- Above the real axis a point is in every outgoing end of negative size. -/
theorem outgoing_of_im_nonneg {K : ℝ} (hK : K < 0) {z : ℂ} (hz : 0 ≤ z.im) :
    Real.exp (π * K) * ‖1 + I * z‖ < ‖1 - I * z‖ := by
  have h := incoming_of_im_nonpos hK (z := -z) (by simpa using hz)
  simpa [sub_eq_add_neg] using h

/-! ### Plumbing -/

variable {α : Type*}

/-- The family that is the translate of `F₁` below the middle of the strip and of `F₂` above. -/
def plumb (R : ℝ) (F₁ F₂ : ℂ → α) (z : ℂ) : α :=
  if z.im ≤ 0 then F₁ (stripShift R z) else F₂ (stripShift (-R) z)

/-- Plumbing commutes with every map of the values. -/
theorem apply_plumb {β : Type*} (g : α → β) (R : ℝ) (F₁ F₂ : ℂ → α) (z : ℂ) :
    g (plumb R F₁ F₂ z) = plumb R (fun ζ => g (F₁ ζ)) (fun ζ => g (F₂ ζ)) z :=
  apply_ite g _ _ _

/-- What plumbing asks of two families: beyond the height `T` the first, and before `-T` the
second, is the path `P` at the strip coordinate. -/
structure IsPlumbable (T : ℝ) (D₁ D₂ : Set ℂ) (F₁ F₂ : ℂ → α) (P : ℝ → α) : Prop where
  left : ∀ ζ ∈ D₁, Real.exp (π * T) * ‖1 + I * ζ‖ < ‖1 - I * ζ‖ → F₁ ζ = P (stripCoordinate ζ)
  right : ∀ ζ ∈ D₂, Real.exp (π * T) * ‖1 - I * ζ‖ < ‖1 + I * ζ‖ → F₂ ζ = P (stripCoordinate ζ)

/-- The points of the closed disc at which the plumbed family is defined by the two families. -/
def plumbDomain (T R : ℝ) (D₁ D₂ : Set ℂ) : Set ℂ :=
  {z | z ∈ closedBall (0 : ℂ) 1 ∧
    (Real.exp (π * (T - R)) * ‖1 - I * z‖ < ‖1 + I * z‖ → stripShift R z ∈ D₁) ∧
    (Real.exp (π * (T - R)) * ‖1 + I * z‖ < ‖1 - I * z‖ → stripShift (-R) z ∈ D₂)}

variable {T R : ℝ} {D₁ D₂ : Set ℂ} {F₁ F₂ : ℂ → α} {P : ℝ → α}

/-- Below the height `R - T` the plumbed family is the first family translated down by `R`. -/
theorem plumb_eq_left (hTR : T < R) (h : IsPlumbable T D₁ D₂ F₁ F₂ P) {z : ℂ}
    (hz : z ∈ plumbDomain T R D₁ D₂)
    (hb : Real.exp (π * (T - R)) * ‖1 - I * z‖ < ‖1 + I * z‖) :
    plumb R F₁ F₂ z = F₁ (stripShift R z) := by
  obtain ⟨hzc, h1, h2⟩ := hz
  rw [mem_closedBall_zero_iff] at hzc
  by_cases him : z.im ≤ 0
  · exact if_pos him
  have ha := outgoing_of_im_nonneg (sub_neg.2 hTR) (not_le.1 him).le
  rw [plumb, if_neg him,
    h.left _ (h1 hb) ((outgoing_stripShift_iff R T hzc).2 ha),
    h.right _ (h2 ha) ((incoming_stripShift_iff (-R) T hzc).2 (by rwa [← sub_eq_add_neg])),
    stripCoordinate_stripShift _ hzc, stripCoordinate_stripShift _ hzc]

/-- Above the height `T - R` the plumbed family is the second family translated up by `R`. -/
theorem plumb_eq_right (hTR : T < R) (h : IsPlumbable T D₁ D₂ F₁ F₂ P) {z : ℂ}
    (hz : z ∈ plumbDomain T R D₁ D₂)
    (ha : Real.exp (π * (T - R)) * ‖1 + I * z‖ < ‖1 - I * z‖) :
    plumb R F₁ F₂ z = F₂ (stripShift (-R) z) := by
  obtain ⟨hzc, h1, h2⟩ := hz
  rw [mem_closedBall_zero_iff] at hzc
  by_cases him : z.im ≤ 0
  · have hb := incoming_of_im_nonpos (sub_neg.2 hTR) him
    rw [plumb, if_pos him,
      h.left _ (h1 hb) ((outgoing_stripShift_iff R T hzc).2 ha),
      h.right _ (h2 ha) ((incoming_stripShift_iff (-R) T hzc).2 (by rwa [← sub_eq_add_neg])),
      stripCoordinate_stripShift _ hzc, stripCoordinate_stripShift _ hzc]
  · exact if_neg him

/-- The values of the plumbed family are values of the two families. -/
theorem plumb_induction (hTR : T < R) {p : α → Prop} (h₁ : ∀ ζ ∈ D₁, p (F₁ ζ))
    (h₂ : ∀ ζ ∈ D₂, p (F₂ ζ)) {z : ℂ} (hz : z ∈ plumbDomain T R D₁ D₂) :
    p (plumb R F₁ F₂ z) := by
  by_cases him : z.im ≤ 0
  · rw [plumb, if_pos him]
    exact h₁ _ (hz.2.1 (incoming_of_im_nonpos (sub_neg.2 hTR) him))
  · rw [plumb, if_neg him]
    exact h₂ _ (hz.2.2 (outgoing_of_im_nonneg (sub_neg.2 hTR) (not_le.1 him).le))

/-- Far down the plumbed family is the first family's end, when that end is a path. -/
theorem plumb_eq_of_incoming (hTR : T < R) (hT : 0 ≤ T) (h : IsPlumbable T D₁ D₂ F₁ F₂ P)
    {Q : ℝ → α}
    (hQ : ∀ ζ ∈ D₁, Real.exp (π * T) * ‖1 - I * ζ‖ < ‖1 + I * ζ‖ → F₁ ζ = Q (stripCoordinate ζ))
    {z : ℂ} (hz : z ∈ plumbDomain T R D₁ D₂)
    (hb : Real.exp (π * (T + R)) * ‖1 - I * z‖ < ‖1 + I * z‖) :
    plumb R F₁ F₂ z = Q (stripCoordinate z) := by
  have hb' : Real.exp (π * (T - R)) * ‖1 - I * z‖ < ‖1 + I * z‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le))
      (norm_nonneg _)) hb
  have hzc := mem_closedBall_zero_iff.1 hz.1
  rw [plumb_eq_left hTR h hz hb', hQ _ (hz.2.1 hb') ((incoming_stripShift_iff R T hzc).2 hb),
    stripCoordinate_stripShift _ hzc]

/-- Far up the plumbed family is the second family's end, when that end is a path. -/
theorem plumb_eq_of_outgoing (hTR : T < R) (hT : 0 ≤ T) (h : IsPlumbable T D₁ D₂ F₁ F₂ P)
    {Q : ℝ → α}
    (hQ : ∀ ζ ∈ D₂, Real.exp (π * T) * ‖1 + I * ζ‖ < ‖1 - I * ζ‖ → F₂ ζ = Q (stripCoordinate ζ))
    {z : ℂ} (hz : z ∈ plumbDomain T R D₁ D₂)
    (ha : Real.exp (π * (T + R)) * ‖1 + I * z‖ < ‖1 - I * z‖) :
    plumb R F₁ F₂ z = Q (stripCoordinate z) := by
  have ha' : Real.exp (π * (T - R)) * ‖1 + I * z‖ < ‖1 - I * z‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le))
      (norm_nonneg _)) ha
  have hzc := mem_closedBall_zero_iff.1 hz.1
  rw [plumb_eq_right hTR h hz ha',
    hQ _ (hz.2.2 ha') ((outgoing_stripShift_iff (-R) T hzc).2 (by rwa [sub_neg_eq_add])),
    stripCoordinate_stripShift _ hzc]

/-- The left vertex `-1` of the first family stays below the middle: near it the plumbed family is
the first family translated. -/
theorem incoming_of_norm_stripShift_add_one (hT : 1 ≤ T) (hTR : T ≤ R) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : ‖stripShift R z + 1‖ ≤ 1 / 7) :
    Real.exp (π * (T - R)) * ‖1 - I * z‖ < ‖1 + I * z‖ := by
  rw [show T - R = T - 2 * R + R by ring, ← incoming_stripShift_iff R _ hz]
  generalize hζ : stripShift R z = ζ at h ⊢
  have hi : ‖(1 : ℂ) + I‖ = Real.sqrt 2 := by simp [Complex.norm_def, normSq_apply]; norm_num
  have hi' : ‖(1 : ℂ) - I‖ = Real.sqrt 2 := by simp [Complex.norm_def, normSq_apply]; norm_num
  have h2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 3 / 2 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
  have hI : ‖I * (ζ + 1)‖ ≤ 1 / 7 := by rwa [norm_mul, norm_I, one_mul]
  have e1 : ‖1 - I * ζ‖ ≤ 2 := by
    rw [show (1 : ℂ) - I * ζ = (1 + I) - I * (ζ + 1) by ring]
    linarith [norm_sub_le (1 + I) (I * (ζ + 1))]
  have e2 : 1 ≤ ‖1 + I * ζ‖ := by
    have h3 := norm_sub_norm_le (1 - I) (-(I * (ζ + 1)))
    rw [show (1 - I) - -(I * (ζ + 1)) = 1 + I * ζ by ring, norm_neg] at h3
    linarith
  have e3 : Real.exp (π * (T - 2 * R)) ≤ 1 / 4 := by
    have h4 : Real.exp (π * (T - 2 * R)) ≤ Real.exp (-π) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have h5 : (4 : ℝ) ≤ Real.exp π := by
      linarith [Real.add_one_le_exp π, Real.pi_gt_three]
    rw [Real.exp_neg, ← one_div] at h4
    exact h4.trans (one_div_le_one_div_of_le (by norm_num) h5)
  calc Real.exp (π * (T - 2 * R)) * ‖1 - I * ζ‖ ≤ 1 / 4 * 2 :=
        mul_le_mul e3 e1 (norm_nonneg _) (by norm_num)
    _ < ‖1 + I * ζ‖ := by linarith

/-- Conjugation reverses the translations of the strip. -/
theorem stripShift_conj (R : ℝ) (z : ℂ) :
    stripShift R (conj z) = conj (stripShift (-R) z) := by
  simp only [stripShift, diskTranslationFun, map_div₀, map_sub, map_add, map_mul, map_one, conj_I,
    conj_ofReal]
  rw [show π * -R / 2 = -(π * R / 2) by ring, Real.tanh_neg]
  push_cast
  ring

/-- The left vertex `-1` of the second family stays above the middle: near it the plumbed family
is the second family translated. -/
theorem outgoing_of_norm_stripShift_add_one (hT : 1 ≤ T) (hTR : T ≤ R) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : ‖stripShift (-R) z + 1‖ ≤ 1 / 7) :
    Real.exp (π * (T - R)) * ‖1 + I * z‖ < ‖1 - I * z‖ := by
  have hflip : ∀ a : ℂ, ‖1 - I * conj a‖ = ‖1 + I * a‖ := fun a => by
    rw [← RCLike.norm_conj (1 + I * a)]
    simp [sub_eq_add_neg]
  have h' := incoming_of_norm_stripShift_add_one hT hTR (z := conj z)
    (by rwa [RCLike.norm_conj]) (by
      rw [stripShift_conj, ← map_one (starRingEnd ℂ), ← map_add, RCLike.norm_conj]
      exact h)
  have h2 : ‖1 + I * conj z‖ = ‖1 - I * z‖ := by
    rw [← RCLike.norm_conj (1 - I * z)]
    simp [sub_eq_add_neg]
  rwa [hflip, h2] at h'

/-- The vertices of the rectangle plumbed from two triangles: `-i`, the translates of `-1` by
`-R` and by `R`, and `i`. -/
def rectangleVertices (R : ℝ) : Set ℂ :=
  {-I, stripShift (-R) (-1), stripShift R (-1), I}

/-- Off its four vertices the rectangle is covered by the two punctured triangles. -/
theorem mem_plumbDomain_of_notMem_rectangleVertices (T R : ℝ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hv : z ∉ rectangleVertices R) :
    z ∈ plumbDomain T R (closedBall 0 1 \ {-I, -1, I}) (closedBall 0 1 \ {-I, -1, I}) := by
  simp only [rectangleVertices, mem_insert_iff, mem_singleton_iff, not_or] at hv
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have hzc := mem_closedBall_zero_iff.1 hz
  have key : ∀ r v w, stripShift r z = v → stripShift (-r) v = w → z = w := fun r v w e e' => by
    rw [← e', ← e, stripShift_neg_stripShift _ hzc]
  have hin : ∀ r, stripShift (-r) (-1) ≠ z → stripShift r z ∈ closedBall 0 1 \ {-I, -1, I} := by
    intro r hr
    refine ⟨mem_closedBall_zero_iff.2 (norm_stripShift_le _ hzc), ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun e => h1 (key _ _ _ e (stripShift_neg_I _)), fun e => hr (key _ _ _ e rfl).symm,
      fun e => h4 (key _ _ _ e (stripShift_I _))⟩
  exact ⟨hz, fun _ => hin R (Ne.symm h2), fun _ => hin (-R) (by rw [neg_neg]; exact Ne.symm h3)⟩

section Smooth

/-- The translations are smooth in the size and the point together. -/
theorem contDiffOn_stripShift_prod :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => stripShift q.1 q.2) (univ ×ˢ closedBall 0 1) := by
  intro q hq
  have hne := one_add_I_mul_ne_zero (abs_neg_tanh_lt_one (π * q.1 / 2))
    (mem_closedBall_zero_iff.1 hq.2)
  have ht : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ((-Real.tanh (π * q.1 / 2) : ℝ) : ℂ)) q := by
    have hu : ContDiff ℝ ∞ fun q : ℝ × ℂ => π * q.1 / 2 :=
      (contDiff_const.mul contDiff_fst).div_const 2
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact ofRealCLM.contDiff.contDiffAt.comp q ((Real.contDiff_sinh.comp hu).contDiffAt.div
      (Real.contDiff_cosh.comp hu).contDiffAt (Real.cosh_pos _).ne').neg
  have hnum : ContDiffAt ℝ ∞
      (fun q : ℝ × ℂ => q.2 - I * ((-Real.tanh (π * q.1 / 2) : ℝ) : ℂ)) q :=
    contDiffAt_snd.sub (contDiffAt_const.mul ht)
  have hden : ContDiffAt ℝ ∞
      (fun q : ℝ × ℂ => 1 + I * ((-Real.tanh (π * q.1 / 2) : ℝ) : ℂ) * q.2) q :=
    contDiffAt_const.add ((contDiffAt_const.mul ht).mul contDiffAt_snd)
  exact ((hnum.mul (hden.inv hne)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
    simp [stripShift, diskTranslationFun, div_eq_mul_inv])).contDiffWithinAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I' : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ρ : W → ℝ} {φ : W → ℂ} {Ω : Set W}

/-- Plumbed at a size and read at a point that depend smoothly on parameters, two smooth families
give a family that is smooth in the parameters. -/
theorem contMDiffOn_plumb {Φ₁ Φ₂ : ℂ → M → N} {Q : ℝ → M → N}
    (h : IsPlumbable T D₁ D₂ Φ₁ Φ₂ Q) (hρ : ContDiffOn ℝ ∞ ρ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hTR : ∀ w ∈ Ω, T < ρ w) (hdom : ∀ w ∈ Ω, φ w ∈ plumbDomain T (ρ w) D₁ D₂)
    (h₁ : ContMDiffOn (𝓘(ℝ, ℂ).prod I') J' ∞ (fun p : ℂ × M => Φ₁ p.1 p.2) (D₁ ×ˢ univ))
    (h₂ : ContMDiffOn (𝓘(ℝ, ℂ).prod I') J' ∞ (fun p : ℂ × M => Φ₂ p.1 p.2) (D₂ ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, W).prod I') J' ∞ (fun p : W × M => plumb (ρ p.1) Φ₁ Φ₂ (φ p.1) p.2)
      (Ω ×ˢ univ) := by
  have hmap : ∀ σ : W → ℝ, ContDiffOn ℝ ∞ σ Ω → ContMDiffOn (𝓘(ℝ, W).prod I')
      (𝓘(ℝ, ℂ).prod I') ∞ (fun p : W × M => (stripShift (σ p.1) (φ p.1), p.2)) (Ω ×ˢ univ) :=
    fun σ hσ => (contDiffOn_stripShift_prod.comp (hσ.prodMk hφ)
      fun w hw => ⟨mem_univ _, (hdom w hw).1⟩).contMDiffOn.prodMap contMDiffOn_id
  rintro ⟨w, m⟩ ⟨hw, -⟩
  have hcρ : ContinuousWithinAt ρ Ω w := hρ.continuousOn w hw
  have hcφ : ContinuousWithinAt φ Ω w := hφ.continuousOn w hw
  have hnhds : ∀ {p : W → Prop}, (∀ᶠ v in 𝓝[Ω] w, p v) →
      {q : W × M | p q.1} ∈ 𝓝[Ω ×ˢ univ] (w, m) := fun hp =>
    (continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun q hq => hq.1).eventually hp
  rcases le_or_gt (φ w).im 0 with him | him
  · have hb : Real.exp (π * (T - ρ w)) * ‖1 - I * φ w‖ < ‖1 + I * φ w‖ :=
      incoming_of_im_nonpos (sub_neg.2 (hTR w hw)) him
    have hev : ∀ᶠ v in 𝓝[Ω] w,
        Real.exp (π * (T - ρ v)) * ‖1 - I * φ v‖ < ‖1 + I * φ v‖ := by
      refine Tendsto.eventually_lt ?_ ?_ hb
      · exact ((continuousWithinAt_const.mul (continuousWithinAt_const.sub hcρ)).rexp.mul
          (continuousWithinAt_const.sub (continuousWithinAt_const.mul hcφ)).norm).tendsto
      · exact (continuousWithinAt_const.add (continuousWithinAt_const.mul hcφ)).norm.tendsto
    refine (contMDiffWithinAt_inter' (hnhds hev)).1 ?_
    refine ContMDiffWithinAt.congr
      (f := fun p : W × M => Φ₁ (stripShift (ρ p.1) (φ p.1)) p.2) ?_
      (fun p hp => congrFun (plumb_eq_left (hTR _ hp.1.1) h (hdom _ hp.1.1) hp.2) p.2)
      (congrFun (plumb_eq_left (hTR w hw) h (hdom w hw) hb) m)
    have hmem : MapsTo (fun p : W × M => (stripShift (ρ p.1) (φ p.1), p.2))
        ((Ω ×ˢ univ) ∩ {q | Real.exp (π * (T - ρ q.1)) * ‖1 - I * φ q.1‖ <
          ‖1 + I * φ q.1‖}) (D₁ ×ˢ univ) :=
      fun p hp => ⟨(hdom _ hp.1.1).2.1 hp.2, mem_univ _⟩
    exact ContMDiffWithinAt.comp (w, m)
      (h₁ (stripShift (ρ w) (φ w), m) ⟨(hdom w hw).2.1 hb, mem_univ _⟩)
      ((hmap ρ hρ (w, m) (mk_mem_prod hw (mem_univ _))).mono inter_subset_left)
      hmem
  · have ha : Real.exp (π * (T - ρ w)) * ‖1 + I * φ w‖ < ‖1 - I * φ w‖ :=
      outgoing_of_im_nonneg (sub_neg.2 (hTR w hw)) him.le
    have hev : ∀ᶠ v in 𝓝[Ω] w,
        Real.exp (π * (T - ρ v)) * ‖1 + I * φ v‖ < ‖1 - I * φ v‖ := by
      refine Tendsto.eventually_lt ?_ ?_ ha
      · exact ((continuousWithinAt_const.mul (continuousWithinAt_const.sub hcρ)).rexp.mul
          (continuousWithinAt_const.add (continuousWithinAt_const.mul hcφ)).norm).tendsto
      · exact (continuousWithinAt_const.sub (continuousWithinAt_const.mul hcφ)).norm.tendsto
    refine (contMDiffWithinAt_inter' (hnhds hev)).1 ?_
    refine ContMDiffWithinAt.congr
      (f := fun p : W × M => Φ₂ (stripShift (-ρ p.1) (φ p.1)) p.2) ?_
      (fun p hp => congrFun (plumb_eq_right (hTR _ hp.1.1) h (hdom _ hp.1.1) hp.2) p.2)
      (congrFun (plumb_eq_right (hTR w hw) h (hdom w hw) ha) m)
    have hmem : MapsTo (fun p : W × M => (stripShift (-ρ p.1) (φ p.1), p.2))
        ((Ω ×ˢ univ) ∩ {q | Real.exp (π * (T - ρ q.1)) * ‖1 + I * φ q.1‖ <
          ‖1 - I * φ q.1‖}) (D₂ ×ˢ univ) :=
      fun p hp => ⟨(hdom _ hp.1.1).2.2 hp.2, mem_univ _⟩
    exact ContMDiffWithinAt.comp (w, m)
      (h₂ (stripShift (-ρ w) (φ w), m) ⟨(hdom w hw).2.2 ha, mem_univ _⟩)
      ((hmap (fun v => -ρ v) hρ.neg (w, m) (mk_mem_prod hw (mem_univ _))).mono inter_subset_left)
      hmem

end Smooth

/-- A map that satisfies the equation of a family at a translate satisfies, translated, the
equation of the translated family. -/
theorem mfderiv_comp_stripShift_I_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I' : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] {f : ℂ → X} {w : ℂ} (r : ℝ) (hw : ‖w‖ ≤ 1)
    {j : TangentSpace I' (f (stripShift r w)) →L[ℝ] TangentSpace I' (f (stripShift r w))}
    (hj : ∀ v, j (j v) = -v) (hf : MDifferentiableAt 𝓘(ℝ, ℂ) I' f (stripShift r w))
    (h : mfderiv 𝓘(ℝ, ℂ) I' f (stripShift r w) I =
      j (mfderiv 𝓘(ℝ, ℂ) I' f (stripShift r w) (1 : ℂ))) :
    mfderiv 𝓘(ℝ, ℂ) I' (f ∘ stripShift r) w I =
      j (mfderiv 𝓘(ℝ, ℂ) I' (f ∘ stripShift r) w (1 : ℂ)) := by
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_stripShift r hw
  exact mfderiv_comp_I_eq hj hf hc h

end FloerAnalysis
