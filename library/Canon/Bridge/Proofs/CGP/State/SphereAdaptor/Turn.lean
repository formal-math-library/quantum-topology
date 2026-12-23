/-
The turn of the sphere that carries the marked points of `Ŝ_k` to those of the grading spheres.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The turn of the sphere between the two families of grading spheres

A half turn about the vertical axis, composed with a twist about this axis, a twist about the
first axis, the radial image of the doubling of the last two coordinates and a boost along the
vertical axis carries the points `(∓1, 0, 0)` and `(0, 0, 1)` to `(±4/5, 0, 3/5)` and
`(0, 0, 1)` and turns the second unit vector at them along the great circle.  Each of the five
maps comes in a family through the identity; the same formula maps the closed ball to itself.

## Main definitions

* `CGP.SphereAdaptor.spaceTurn`: the family in space.
-/

noncomputable section

open Set Function Metric Module Real
open scoped Manifold ContDiff

namespace CGP.SphereAdaptor

open Canon (UnitSphere)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The rotation about the vertical axis by an angle. -/
def turnAboutVertical (θ : ℝ) (v : E3) : E3 :=
  !₂[cos θ * v 0 - sin θ * v 1, sin θ * v 0 + cos θ * v 1, v 2]

/-- The rotation about the first axis by an angle. -/
def turnAboutFirst (θ : ℝ) (v : E3) : E3 :=
  !₂[v 0, cos θ * v 1 - sin θ * v 2, sin θ * v 1 + cos θ * v 2]

/-- The radial image of the scaling of the last two coordinates by a factor. -/
def normalScale (a : ℝ) (v : E3) : E3 :=
  (√(v 0 ^ 2 + a ^ 2 * (v 1 ^ 2 + v 2 ^ 2)))⁻¹ • !₂[v 0, a * v 1, a * v 2]

/-- The boost along the vertical axis. -/
def verticalBoost (t : ℝ) (v : E3) : E3 :=
  (1 + t * v 2)⁻¹ • !₂[√(1 - t ^ 2) * v 0, √(1 - t ^ 2) * v 1, v 2 + t]

/-- The family of turns in space, constant before the time `0` and after the time `1`. -/
def spaceTurn (s : ℝ) (v : E3) : E3 :=
  let σ := smoothTransition s
  let w := turnAboutVertical (σ * π * (1 + v 2 ^ 2 / 2)) v
  verticalBoost (3 * σ / 5) (normalScale (1 + σ) (turnAboutFirst (σ * π / 2 * w 0 ^ 2) w))

/-- The inverses of the turns on the sphere. -/
def spaceTurnInv (s : ℝ) (v : E3) : E3 :=
  let σ := smoothTransition s
  let w := normalScale (1 + σ)⁻¹ (verticalBoost (-(3 * σ / 5)) v)
  let u := turnAboutFirst (-(σ * π / 2 * w 0 ^ 2)) w
  turnAboutVertical (-(σ * π * (1 + u 2 ^ 2 / 2))) u

lemma norm_eq_one_iff {v : E3} : ‖v‖ = 1 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

lemma turnAboutVertical_apply_two (θ : ℝ) (v : E3) : turnAboutVertical θ v 2 = v 2 := by
  simp [turnAboutVertical]

lemma turnAboutFirst_apply_zero (θ : ℝ) (v : E3) : turnAboutFirst θ v 0 = v 0 := by
  simp [turnAboutFirst]

lemma turnAboutVertical_neg (θ : ℝ) (v : E3) :
    turnAboutVertical (-θ) (turnAboutVertical θ v) = v := by
  have h := sin_sq_add_cos_sq θ
  ext i
  fin_cases i <;> simp [turnAboutVertical]
  · linear_combination v 0 * h
  · linear_combination v 1 * h

lemma turnAboutFirst_neg (θ : ℝ) (v : E3) : turnAboutFirst (-θ) (turnAboutFirst θ v) = v := by
  have h := sin_sq_add_cos_sq θ
  ext i
  fin_cases i <;> simp [turnAboutFirst]
  · linear_combination v 1 * h
  · linear_combination v 2 * h

lemma norm_turnAboutVertical {θ : ℝ} {v : E3} (h : ‖v‖ = 1) : ‖turnAboutVertical θ v‖ = 1 := by
  rw [norm_eq_one_iff] at h ⊢
  simp [turnAboutVertical]
  linear_combination h + (v 0 ^ 2 + v 1 ^ 2) * sin_sq_add_cos_sq θ

lemma norm_turnAboutFirst {θ : ℝ} {v : E3} (h : ‖v‖ = 1) : ‖turnAboutFirst θ v‖ = 1 := by
  rw [norm_eq_one_iff] at h ⊢
  simp [turnAboutFirst]
  linear_combination h + (v 1 ^ 2 + v 2 ^ 2) * sin_sq_add_cos_sq θ

lemma normalScale_radicand_pos {a : ℝ} (ha : 0 < a) {v : E3} (h : ‖v‖ = 1) :
    0 < v 0 ^ 2 + a ^ 2 * (v 1 ^ 2 + v 2 ^ 2) := by
  rw [norm_eq_one_iff] at h
  by_cases h0 : v 0 = 0
  · rw [h0] at h ⊢
    have : v 1 ^ 2 + v 2 ^ 2 = 1 := by linarith
    rw [this]
    positivity
  · positivity

lemma norm_normalScale {a : ℝ} (ha : 0 < a) {v : E3} (h : ‖v‖ = 1) : ‖normalScale a v‖ = 1 := by
  have hd := normalScale_radicand_pos ha h
  rw [norm_eq_one_iff]
  simp [normalScale, mul_pow, inv_pow, sq_sqrt hd.le]
  field_simp
  ring

lemma normalScale_inv {a : ℝ} (ha : 0 < a) {v : E3} (h : ‖v‖ = 1) :
    normalScale a⁻¹ (normalScale a v) = v := by
  have hd := normalScale_radicand_pos ha h
  set N := √(v 0 ^ 2 + a ^ 2 * (v 1 ^ 2 + v 2 ^ 2)) with hN
  have hN0 : 0 < N := sqrt_pos.2 hd
  have h' := norm_eq_one_iff.1 h
  have e : √((normalScale a v 0) ^ 2 + a⁻¹ ^ 2 *
      ((normalScale a v 1) ^ 2 + (normalScale a v 2) ^ 2)) = N⁻¹ := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    simp [normalScale, ← hN, mul_pow, inv_pow]
    field_simp
    linear_combination h'
  ext i
  fin_cases i <;> simp only [normalScale] at e ⊢ <;> rw [e] <;>
    simp [← hN] <;> field_simp

lemma one_add_mul_pos {t : ℝ} (ht : |t| < 1) {v : E3} (h : ‖v‖ = 1) : 0 < 1 + t * v 2 := by
  have h2 : |v 2| ≤ 1 := h ▸ (by simpa using PiLp.norm_apply_le (p := 2) v 2)
  have h3 : |t * v 2| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg t, abs_nonneg (v 2)]
  linarith [neg_abs_le (t * v 2)]

lemma norm_verticalBoost {t : ℝ} (ht : |t| < 1) {v : E3} (h : ‖v‖ = 1) :
    ‖verticalBoost t v‖ = 1 := by
  have hd := one_add_mul_pos ht h
  have hr : 0 ≤ 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  rw [norm_eq_one_iff] at h ⊢
  simp [verticalBoost, mul_pow, inv_pow, sq_sqrt hr]
  field_simp
  linear_combination (1 - t ^ 2) * h

lemma verticalBoost_neg {t : ℝ} (ht : |t| < 1) {v : E3} (h : ‖v‖ = 1) :
    verticalBoost (-t) (verticalBoost t v) = v := by
  have hd := one_add_mul_pos ht h
  have hr : 0 < 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have e : 1 + -t * verticalBoost t v 2 = (1 - t ^ 2) / (1 + t * v 2) := by
    simp [verticalBoost]
    field_simp
    ring
  ext i
  fin_cases i <;> simp only [verticalBoost] at e ⊢ <;> rw [e] <;> simp <;> field_simp <;>
    first
      | linear_combination v 0 * sq_sqrt hr.le
      | linear_combination v 1 * sq_sqrt hr.le
      | ring

lemma abs_boost_lt (s : ℝ) : |3 * smoothTransition s / 5| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [smoothTransition.nonneg s, smoothTransition.le_one s]

lemma scale_pos (s : ℝ) : 0 < 1 + smoothTransition s := by
  linarith [smoothTransition.nonneg s]

/-- The turns map the sphere to itself. -/
theorem norm_spaceTurn (s : ℝ) {v : E3} (h : ‖v‖ = 1) : ‖spaceTurn s v‖ = 1 :=
  norm_verticalBoost (abs_boost_lt s)
    (norm_normalScale (scale_pos s) (norm_turnAboutFirst (norm_turnAboutVertical h)))

/-- So do the inverses. -/
theorem norm_spaceTurnInv (s : ℝ) {v : E3} (h : ‖v‖ = 1) : ‖spaceTurnInv s v‖ = 1 :=
  norm_turnAboutVertical (norm_turnAboutFirst (norm_normalScale (inv_pos.2 (scale_pos s))
    (norm_verticalBoost (by rw [abs_neg]; exact abs_boost_lt s) h)))

/-- The inverses undo the turns on the sphere. -/
theorem spaceTurnInv_spaceTurn (s : ℝ) {v : E3} (h : ‖v‖ = 1) :
    spaceTurnInv s (spaceTurn s v) = v := by
  unfold spaceTurnInv spaceTurn
  simp only []
  set σ := smoothTransition s
  set w := turnAboutVertical (σ * π * (1 + v 2 ^ 2 / 2)) v
  have hw : ‖w‖ = 1 := norm_turnAboutVertical h
  set u := turnAboutFirst (σ * π / 2 * w 0 ^ 2) w
  have hu : ‖u‖ = 1 := norm_turnAboutFirst hw
  rw [verticalBoost_neg (abs_boost_lt s) (norm_normalScale (scale_pos s) hu),
    normalScale_inv (scale_pos s) hu, show u 0 = w 0 from turnAboutFirst_apply_zero _ _,
    turnAboutFirst_neg, show w 2 = v 2 from turnAboutVertical_apply_two _ _, turnAboutVertical_neg]

/-- The turns undo the inverses on the sphere. -/
theorem spaceTurn_spaceTurnInv (s : ℝ) {v : E3} (h : ‖v‖ = 1) :
    spaceTurn s (spaceTurnInv s v) = v := by
  unfold spaceTurnInv spaceTurn
  simp only []
  set σ := smoothTransition s
  have hb : |-(3 * σ / 5)| < 1 := by rw [abs_neg]; exact abs_boost_lt s
  set b := verticalBoost (-(3 * σ / 5)) v
  have hn : ‖b‖ = 1 := norm_verticalBoost hb h
  set w := normalScale (1 + σ)⁻¹ b
  set u := turnAboutFirst (-(σ * π / 2 * w 0 ^ 2)) w
  have e1 : turnAboutVertical (σ * π * (1 + u 2 ^ 2 / 2))
      (turnAboutVertical (-(σ * π * (1 + u 2 ^ 2 / 2))) u) = u := by
    simpa using turnAboutVertical_neg (-(σ * π * (1 + u 2 ^ 2 / 2))) u
  rw [turnAboutVertical_apply_two, e1, show u 0 = w 0 from turnAboutFirst_apply_zero _ _,
    show turnAboutFirst (σ * π / 2 * w 0 ^ 2) u = w by
      simpa using turnAboutFirst_neg (-(σ * π / 2 * w 0 ^ 2)) w,
    show normalScale (1 + σ) w = b by
      simpa using normalScale_inv (inv_pos.2 (scale_pos s)) hn,
    show verticalBoost (3 * σ / 5) b = v by simpa using verticalBoost_neg hb h]

/-! ### Smoothness -/

private lemma contDiffAt_turnAboutVertical {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {g : X → E3} {x : X} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun p => turnAboutVertical (f p) (g p)) x := by
  have hc := contDiffAt_euclidean.1 hg
  have hcos := contDiff_cos.contDiffAt.comp x hf
  have hsin := contDiff_sin.contDiffAt.comp x hf
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i <;> simp [turnAboutVertical]
  exacts [(hcos.mul (hc 0)).sub (hsin.mul (hc 1)), (hsin.mul (hc 0)).add (hcos.mul (hc 1)), hc 2]

private lemma contDiffAt_turnAboutFirst {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {g : X → E3} {x : X} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun p => turnAboutFirst (f p) (g p)) x := by
  have hc := contDiffAt_euclidean.1 hg
  have hcos := contDiff_cos.contDiffAt.comp x hf
  have hsin := contDiff_sin.contDiffAt.comp x hf
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i <;> simp [turnAboutFirst]
  exacts [hc 0, (hcos.mul (hc 1)).sub (hsin.mul (hc 2)), (hsin.mul (hc 1)).add (hcos.mul (hc 2))]

private lemma contDiffAt_normalScale {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {g : X → E3} {x : X} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (h : g x 0 ^ 2 + f x ^ 2 * (g x 1 ^ 2 + g x 2 ^ 2) ≠ 0) :
    ContDiffAt ℝ ∞ (fun p => normalScale (f p) (g p)) x := by
  have hc := contDiffAt_euclidean.1 hg
  have hN := (((hc 0).pow 2).add ((hf.pow 2).mul (((hc 1).pow 2).add ((hc 2).pow 2)))).sqrt h
  refine (hN.inv (sqrt_ne_zero'.2 ?_)).smul (contDiffAt_euclidean.2 fun i => ?_)
  · exact lt_of_le_of_ne (by positivity) h.symm
  · fin_cases i <;> simp
    exacts [hc 0, hf.mul (hc 1), hf.mul (hc 2)]

private lemma contDiffAt_verticalBoost {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {g : X → E3} {x : X} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (ht : |f x| < 1) (h : 1 + f x * g x 2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p => verticalBoost (f p) (g p)) x := by
  have hc := contDiffAt_euclidean.1 hg
  have hr : 1 - f x ^ 2 ≠ 0 := by nlinarith [sq_abs (f x), abs_nonneg (f x)]
  have hs := (contDiffAt_const.sub (hf.pow 2)).sqrt hr
  refine ((contDiffAt_const.add (hf.mul (hc 2))).inv h).smul (contDiffAt_euclidean.2 fun i => ?_)
  fin_cases i <;> simp
  exacts [hs.mul (hc 0), hs.mul (hc 1), (hc 2).add hf]

private lemma contDiffAt_smoothTransition_fst (p : ℝ × E3) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E3 => smoothTransition q.1) p :=
  smoothTransition.contDiff.contDiffAt.comp p contDiffAt_fst

/-- The family is smooth near the sphere. -/
theorem contDiffAt_spaceTurn {p : ℝ × E3} (h : ‖p.2‖ = 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E3 => spaceTurn q.1 q.2) p := by
  have hσ := contDiffAt_smoothTransition_fst p
  have hv : ContDiffAt ℝ ∞ (fun q : ℝ × E3 => q.2) p := contDiffAt_snd
  have hw := contDiffAt_turnAboutVertical
    ((hσ.mul (contDiffAt_const (c := π))).mul
      ((contDiffAt_const (c := (1 : ℝ))).add
        (((contDiffAt_euclidean.1 hv 2).pow 2).div_const 2))) hv
  have hu := contDiffAt_turnAboutFirst
    (((hσ.mul (contDiffAt_const (c := π))).div_const 2).mul
      ((contDiffAt_euclidean.1 hw 0).pow 2)) hw
  have hn := contDiffAt_normalScale ((contDiffAt_const (c := (1 : ℝ))).add hσ) hu
    (normalScale_radicand_pos (scale_pos p.1)
      (norm_turnAboutFirst (norm_turnAboutVertical h))).ne'
  exact contDiffAt_verticalBoost (((contDiffAt_const (c := (3 : ℝ))).mul hσ).div_const 5) hn
    (abs_boost_lt p.1)
    (one_add_mul_pos (abs_boost_lt p.1) (norm_normalScale (scale_pos p.1)
      (norm_turnAboutFirst (norm_turnAboutVertical h)))).ne'

/-- So are the inverses. -/
theorem contDiffAt_spaceTurnInv {p : ℝ × E3} (h : ‖p.2‖ = 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E3 => spaceTurnInv q.1 q.2) p := by
  have hσ := contDiffAt_smoothTransition_fst p
  have hv : ContDiffAt ℝ ∞ (fun q : ℝ × E3 => q.2) p := contDiffAt_snd
  have ht : |-(3 * smoothTransition p.1 / 5)| < 1 := by rw [abs_neg]; exact abs_boost_lt p.1
  have hb := contDiffAt_verticalBoost
    (((contDiffAt_const (c := (3 : ℝ))).mul hσ).div_const 5).neg hv ht
    (one_add_mul_pos ht h).ne'
  have hn := contDiffAt_normalScale
    (((contDiffAt_const (c := (1 : ℝ))).add hσ).inv (scale_pos p.1).ne') hb
    (normalScale_radicand_pos (inv_pos.2 (scale_pos p.1)) (norm_verticalBoost ht h)).ne'
  have hu := contDiffAt_turnAboutFirst
    (((hσ.mul (contDiffAt_const (c := π))).div_const 2).mul
      ((contDiffAt_euclidean.1 hn 0).pow 2)).neg hn
  exact contDiffAt_turnAboutVertical
    ((hσ.mul (contDiffAt_const (c := π))).mul
      ((contDiffAt_const (c := (1 : ℝ))).add
        (((contDiffAt_euclidean.1 hu 2).pow 2).div_const 2))).neg hu

/-! ### The three points -/

/-- The south pole stays. -/
theorem spaceTurn_bottom (s : ℝ) : spaceTurn s !₂[0, 0, -1] = !₂[0, 0, -1] := by
  set σ := smoothTransition s
  have hw : ∀ θ, turnAboutVertical θ !₂[0, 0, -1] = !₂[0, 0, -1] := fun θ => by
    ext i; fin_cases i <;> simp [turnAboutVertical]
  have hu : turnAboutFirst 0 !₂[(0 : ℝ), 0, -1] = !₂[0, 0, -1] := by
    ext i; fin_cases i <;> simp [turnAboutFirst]
  have hn : normalScale (1 + σ) !₂[0, 0, -1] = !₂[0, 0, -1] := by
    have h1 : 0 < 1 + σ := scale_pos s
    ext i
    fin_cases i <;> simp [normalScale, sqrt_sq h1.le]
    field_simp
    ring
  have hb : verticalBoost (3 * σ / 5) !₂[0, 0, -1] = !₂[0, 0, -1] := by
    have h2 : 1 - 3 * σ / 5 ≠ 0 := by linarith [smoothTransition.le_one s]
    ext i
    fin_cases i <;> simp [verticalBoost, ← sub_eq_add_neg]
    rw [inv_mul_eq_iff_eq_mul₀ h2]
    ring
  simp only [spaceTurn]
  rw [hw, show (!₂[(0 : ℝ), 0, -1] : E3) 0 = 0 by simp, zero_pow two_ne_zero, mul_zero, hu, hn, hb]

end CGP.SphereAdaptor

end
