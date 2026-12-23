/-
The Bloch–Wigner function as a homomorphism on the pre-Bloch group.
-/
import Canon.Lemmas.ExtendedBloch.FiveTerm
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Lemmas.StateIntegral.Volume
import Canon.RingTheory.KTheory.PreBloch

/-!
# The Bloch–Wigner function on the pre-Bloch group

The imaginary part of the continuous Rogers value at a point `(a, b)` of the curve
`exp a + exp b = 1`, plus half of `Re a Im b - Im a Re b`, depends on `z = exp a` only. It kills
the five-term relation, so it is a homomorphism on the pre-Bloch group, equal to `2 Λ (π/4)` at
`[i]` and to its negative at `[-i]`.

## Main definitions and results

* `FiniteTypeFoundations.blochWignerHom`
* `FiniteTypeFoundations.blochWignerHom_symbol_I`, `blochWignerHom_symbol_neg_I`
-/

noncomputable section

open Complex RogersSheets
open scoped Real

namespace FiniteTypeFoundations

/-- The imaginary part of a class modulo the real number `4π²`. -/
def imMod : ℂ ⧸ periods →+ ℝ :=
  QuotientAddGroup.lift _ imAddGroupHom <| AddSubgroup.zmultiples_le.2 <| by
    simp [AddMonoidHom.mem_ker, ← ofReal_pow]

/-- The imaginary part of a class is that of any representative. -/
theorem imMod_mk (u : ℂ) : imMod (u : ℂ ⧸ periods) = u.im :=
  rfl

/-- The Bloch–Wigner function of a pair of logarithms. -/
def wignerValue (w : ℂ × ℂ) : ℝ :=
  imMod (value w) + (w.1.re * w.2.im - w.1.im * w.2.re) / 2

/-- It depends only on the exponentials. -/
theorem wignerValue_congr {v w : ℂ × ℂ} (hw : w ∈ curve) (h₁ : exp v.1 = exp w.1)
    (h₂ : exp v.2 = exp w.2) : wignerValue v = wignerValue w := by
  obtain ⟨p, hp⟩ := exp_eq_exp_iff_exists_int.1 h₁
  obtain ⟨q, hq⟩ := exp_eq_exp_iff_exists_int.1 h₂
  have hv : v = (w.1 + p * (2 * π * I), w.2 + q * (2 * π * I)) := Prod.ext hp hq
  rw [hv, wignerValue, wignerValue, value_add_periods hw, map_add, imMod_mk]
  simp [pow_two]
  ring

/-- The function at the principal logarithms of a shape. -/
def wignerShape (z : PreBloch.Shape) : ℝ :=
  wignerValue (log z.1, log (1 - z.1))

/-- It may be computed at any logarithms. -/
theorem wignerShape_eq (z : PreBloch.Shape) {a b : ℂ} (h : exp a + exp b = 1) (ha : exp a = z.1) :
    wignerShape z = wignerValue (a, b) := by
  refine wignerValue_congr h ?_ ?_
  · rw [exp_log z.2.1, ha]
  · rw [exp_log (sub_ne_zero.2 z.2.2.symm)]
    show (1 : ℂ) - z.1 = exp b
    linear_combination ha - h

/-- Over five distinct points the cross-ratios of the last three tetrahedra are determined by
those of the first two and their complements. -/
theorem crossRatio_five (x : Fin 5 → OnePoint ℂ) (hx : Function.Injective x)
    (s : Fin 5 → PreBloch.Shape)
    (hs : ∀ i, s i = PreBloch.shape (x ∘ i.succAbove) (hx.comp Fin.succAbove_right_injective)) :
    (s 2).1 * (s 0).1 = (s 1).1 ∧
      (s 3).1 * ((s 0).1 * (1 - (s 1).1)) = (s 1).1 * (1 - (s 0).1) ∧
      (s 4).1 * (1 - (s 1).1) = 1 - (s 0).1 := by
  have d : ∀ i j : Fin 5, i ≠ j → PreBloch.det (x i) (x j) ≠ 0 := fun i j hij h =>
    hij (hx ((PreBloch.det_eq_zero_iff _ _).1 h))
  have c : ∀ i : Fin 5, (s i).1 = PreBloch.crossRatio (x (i.succAbove 0)) (x (i.succAbove 1))
      (x (i.succAbove 2)) (x (i.succAbove 3)) := fun i => by rw [hs]; rfl
  have c' : ∀ i : Fin 5, 1 - (s i).1 =
      PreBloch.det (x (i.succAbove 0)) (x (i.succAbove 1)) *
          PreBloch.det (x (i.succAbove 2)) (x (i.succAbove 3)) /
        (PreBloch.det (x (i.succAbove 3)) (x (i.succAbove 1)) *
          PreBloch.det (x (i.succAbove 2)) (x (i.succAbove 0))) := fun i => by
    rw [c]
    refine (PreBloch.crossRatio_spec ?_).2.2
    rw [show ![x (i.succAbove 0), x (i.succAbove 1), x (i.succAbove 2), x (i.succAbove 3)] =
      x ∘ i.succAbove from funext fun j => by fin_cases j <;> rfl]
    exact hx.comp Fin.succAbove_right_injective
  have sw : ∀ i j : Fin 5, PreBloch.det (x j) (x i) = -PreBloch.det (x i) (x j) := fun i j => by
    simp only [PreBloch.det]; ring
  refine ⟨?_, ?_, ?_⟩
  all_goals
    try simp only [c']
    simp only [c, PreBloch.crossRatio]
    simp [Fin.succAbove, Fin.lt_def, sw 0 2, sw 0 3, sw 0 4, sw 1 2, sw 1 3, sw 1 4, sw 2 3,
      sw 2 4]
    field_simp [d 0 1 (by decide), d 0 2 (by decide), d 0 3 (by decide), d 0 4 (by decide),
      d 1 2 (by decide), d 1 3 (by decide), d 1 4 (by decide), d 2 3 (by decide),
      d 2 4 (by decide), d 3 4 (by decide)]

/-- **The five-term relation of the Bloch–Wigner function.** -/
theorem wignerShape_five (x : Fin 5 → OnePoint ℂ) (hx : Function.Injective x) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) •
      wignerShape (PreBloch.shape (x ∘ i.succAbove) (hx.comp Fin.succAbove_right_injective)) =
        0 := by
  set s : Fin 5 → PreBloch.Shape := fun i =>
    PreBloch.shape (x ∘ i.succAbove) (hx.comp Fin.succAbove_right_injective) with hs
  obtain ⟨r₂, r₃, r₄⟩ := crossRatio_five x hx s fun _ => rfl
  have n : ∀ i, (1 : ℂ) - (s i).1 ≠ 0 := fun i => sub_ne_zero.2 (s i).2.2.symm
  set a := log (s 0).1
  set b := log (1 - (s 0).1)
  set c := log (s 1).1
  set d := log (1 - (s 1).1)
  set e := log (1 - (s 2).1)
  have ea : exp a = (s 0).1 := exp_log (s 0).2.1
  have eb : exp b = 1 - (s 0).1 := exp_log (n 0)
  have ec : exp c = (s 1).1 := exp_log (s 1).2.1
  have ed : exp d = 1 - (s 1).1 := exp_log (n 1)
  have e₂ : exp (c - a) = (s 2).1 := by
    rw [exp_sub, ea, ec, div_eq_iff (s 0).2.1, r₂]
  have h0 : exp a + exp b = 1 := by rw [ea, eb]; ring
  have h1 : exp c + exp d = 1 := by rw [ec, ed]; ring
  have h2 : exp (c - a) + exp e = 1 := by rw [e₂, exp_log (n 2)]; ring
  have e₃ : exp (c - a + b - d) = (s 3).1 := by
    rw [exp_sub, exp_add, exp_sub, ea, eb, ec, ed, div_mul_eq_mul_div, div_div,
      div_eq_iff (mul_ne_zero (s 0).2.1 (n 1)), r₃]
  have e₄ : exp (b - d) = (s 4).1 := by
    rw [exp_sub, eb, ed, div_eq_iff (n 1), r₄]
  have h3 := fourth_mem_curve h0 h1 h2
  have h4 := fifth_mem_curve h0 h1 h2
  have h := congrArg imMod (fiveSum_eq_zero h0 h1 h2)
  simp only [fiveSum, map_add, map_sub, map_zero] at h
  rw [Fin.sum_univ_five]
  show (-1 : ℤ) ^ 0 • wignerShape (s 0) + (-1 : ℤ) ^ 1 • wignerShape (s 1) +
    (-1 : ℤ) ^ 2 • wignerShape (s 2) + (-1 : ℤ) ^ 3 • wignerShape (s 3) +
    (-1 : ℤ) ^ 4 • wignerShape (s 4) = 0
  rw [wignerShape_eq (s 0) h0 ea, wignerShape_eq (s 1) h1 ec, wignerShape_eq (s 2) h2 e₂,
    wignerShape_eq (s 3) h3 e₃, wignerShape_eq (s 4) h4 e₄]
  simp only [wignerValue, zsmul_eq_mul]
  norm_num [sub_re, sub_im, add_re, add_im]
  linear_combination h

/-- **The Bloch–Wigner function on the pre-Bloch group.** -/
def blochWignerHom : PreBloch.Group →+ ℝ :=
  QuotientAddGroup.lift _ (Finsupp.liftAddHom fun z => zmultiplesHom ℝ (wignerShape z)) <|
    (AddSubgroup.closure_le _).2 <| by
      rintro _ ⟨x, hx, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum, map_zsmul,
        Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
      exact wignerShape_five x hx

/-- Its value at a symbol. -/
theorem blochWignerHom_symbol (z : PreBloch.Shape) :
    blochWignerHom (PreBloch.Group.symbol z) = wignerShape z := by
  rw [blochWignerHom, PreBloch.Group.symbol, QuotientAddGroup.mk'_apply]
  erw [QuotientAddGroup.lift_mk]
  simp

/-- Off the cut the function is `Im Li₂ z + arg (1 - z) log ‖z‖`. -/
theorem wignerShape_eq_dilog (z : PreBloch.Shape) (h : 1 - z.1 ∈ slitPlane) :
    wignerShape z = (dilog z.1).im + (log z.1).re * (log (1 - z.1)).im := by
  rw [wignerShape, wignerValue, value_eq_sheet (by rwa [exp_log z.2.1]), imMod_mk, sheet,
    exp_log z.2.1]
  simp [pow_two]
  ring

/-- **The value at `[i]` is `2 Λ (π/4)`.** -/
theorem blochWignerHom_symbol_I (z : PreBloch.Shape) (hz : z.1 = I) :
    blochWignerHom (PreBloch.Group.symbol z) = 2 * Hyperbolic.lobachevsky (π / 4) := by
  rw [blochWignerHom_symbol, wignerShape_eq_dilog z (by simp [hz, mem_slitPlane_iff]), hz,
    log_re, norm_I, Real.log_one, zero_mul, add_zero,
    show (I : ℂ) = exp ((π / 2 : ℝ) * I) by push_cast; rw [exp_pi_div_two_mul_I],
    dilog_exp_mul_I_im]
  congr 2
  ring

/-- **The value at `[-i]` is `-2 Λ (π/4)`.** -/
theorem blochWignerHom_symbol_neg_I (z : PreBloch.Shape) (hz : z.1 = -I) :
    blochWignerHom (PreBloch.Group.symbol z) = -(2 * Hyperbolic.lobachevsky (π / 4)) := by
  rw [blochWignerHom_symbol, wignerShape_eq_dilog z (by simp [hz, mem_slitPlane_iff]), hz,
    log_re, norm_neg, norm_I, Real.log_one, zero_mul, add_zero,
    show (-I : ℂ) = exp ((-(π / 2) : ℝ) * I) by push_cast; rw [neg_mul, exp_neg,
      exp_pi_div_two_mul_I, inv_I],
    dilog_exp_mul_I_im, show -(π / 2) / 2 = -(π / 4) by ring, Hyperbolic.lobachevsky_neg]
  ring

end FiniteTypeFoundations

end
