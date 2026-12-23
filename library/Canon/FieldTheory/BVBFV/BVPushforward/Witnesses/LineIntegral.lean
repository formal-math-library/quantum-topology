/-
The fibre BV integral over a line, for functions given by power series.
-/
import Canon.FieldTheory.BVBFV.BVPushforward.Witnesses.LineDensity
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.BVPushforward

/-!
# The fibre integral over a line

For a power series `ψ` the half-density `√(dx dξ) exp (i a x² / 2ħ) ψ(x)` has the same stationary
phase series in every frame of the line of `x`: the Gaussian integral times the moments of `ψ`.

## Main results

* `eq_of_isFibreFrame`: the frames of the line.
* `integral_iff`: the sum of the series in one frame.
* `moment_cubicSeries`, `moment_weightSeries`: the moments of `exp (i x³ / 6ħ)` and of another
  quadratic exponential.
-/

noncomputable section

namespace BVBFV.BVPushforwardSanity

open Module PowerSeries
open OddSymplecticSanity (pair form standard)
open GaussianPushforwardSanity (zeroLine)
open Supplements.QuadraticFibre (Zero zeroMap weight)

/-! ### Frames of the line -/

/-- **The frames of the line**: a multiple of the unit vector. -/
theorem eq_of_isFibreFrame {m : ℕ} {u : GradedBasis Zero} {e f : Fin m → Σ g, pair g}
    {v : GradedBasis pair} (h : IsFibreFrame form zeroMap zeroLine u e f v) :
    ∃ (_ : m = 1) (c : ℝ), c ≠ 0 ∧ (∀ r, e r = ⟨0, fun _ => c⟩) ∧
      berezinian standard v = c ^ 2 := by
  obtain ⟨hL, hspan, -, hdual, hrange⟩ := h
  have h1 : ∀ r, ∃ c : ℝ, e r = ⟨0, fun _ => c⟩ := fun r => by
    have h0 : (e r).1 = 0 := by
      by_contra hne
      have h2 := hL r
      rw [zeroLine, if_neg hne, Submodule.mem_bot] at h2
      have h3 := hdual r r
      rw [h2, map_zero, if_pos rfl] at h3
      exact zero_ne_one h3
    obtain ⟨c, hc⟩ := exists_eq_const (e r).2 (Or.inl h0)
    refine ⟨c, ?_⟩
    generalize e r = x at h0 hc
    obtain ⟨g, x⟩ := x
    obtain rfl : g = 0 := h0
    exact congrArg _ hc
  choose c hc using h1
  have h2 : ∀ s, ∃ d : ℝ, f s = ⟨-1, fun _ => d⟩ := fun s => by
    have h3 := hdual s s
    rw [hc s, if_pos rfl] at h3
    have h0 : (f s).1 = -1 := by
      by_contra hne
      simp [form, hne] at h3
    obtain ⟨d, hd⟩ := exists_eq_const (f s).2 (Or.inr h0)
    refine ⟨d, ?_⟩
    generalize f s = x at h0 hd
    obtain ⟨g, x⟩ := x
    obtain rfl : g = -1 := h0
    exact congrArg _ hd
  choose d hd using h2
  have h3 : ∀ r s, c r * d s = if r = s then 1 else 0 := fun r s => by
    rw [← hdual r s, hc r, hd s]
    exact (form_const (by norm_num) (Or.inl rfl) _ _).symm
  have hm : m = 1 := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      have h4 := h3 ⟨0, by omega⟩ ⟨1, hlt⟩
      have h5 := h3 ⟨0, by omega⟩ ⟨0, by omega⟩
      have h6 := h3 ⟨1, hlt⟩ ⟨1, hlt⟩
      simp only [Fin.mk.injEq, zero_ne_one, if_false, if_true, mul_eq_zero] at h4 h5 h6
      rcases h4 with h4 | h4 <;> simp [h4] at h5 h6
    · by_contra! hlt
      obtain rfl : m = 0 := by omega
      have h4 := hspan 0
      rw [show {x : pair 0 | ∃ r : Fin 0, e r = ⟨0, x⟩} = ∅ from
        Set.eq_empty_of_forall_notMem fun x ⟨r, _⟩ => r.elim0, Submodule.span_empty, zeroLine,
        if_pos rfl] at h4
      exact GaussianPushforwardSanity.one_notMem_bot (h4 ▸ Submodule.mem_top)
  subst hm
  have h5 := h3 0 0
  rw [if_pos rfl] at h5
  have hc0 : c 0 ≠ 0 := fun h => by simp [h] at h5
  refine ⟨rfl, c 0, hc0, fun r => by rw [hc r, Subsingleton.elim r 0], ?_⟩
  have hv0 : ∀ i, v 0 i = fun _ => c 0 := fun i => by
    obtain ⟨i, -⟩ | ⟨r, hr⟩ | ⟨r, hr⟩ := (hrange 0 (v 0 i)).1 ⟨i, rfl⟩
    · exact (Fin.cast Module.finrank_zero_of_subsingleton i).elim0
    · rw [hc r, Subsingleton.elim r 0] at hr
      exact (eq_of_heq (Sigma.mk.inj_iff.1 hr).2).symm
    · rw [hd r] at hr
      exact absurd (congrArg Sigma.fst hr) (by norm_num)
  have hv1 : ∀ i, v (-1) i = fun _ => d 0 := fun i => by
    obtain ⟨i, -⟩ | ⟨r, hr⟩ | ⟨r, hr⟩ := (hrange (-1) (v (-1) i)).1 ⟨i, rfl⟩
    · exact (Fin.cast Module.finrank_zero_of_subsingleton i).elim0
    · rw [hc r] at hr
      exact absurd (congrArg Sigma.fst hr) (by norm_num)
    · rw [hd r, Subsingleton.elim r 0] at hr
      exact (eq_of_heq (Sigma.mk.inj_iff.1 hr).2).symm
  rw [OddSymplecticSanity.berezinian_eq, det_standard_const (Or.inl rfl) hv0,
    det_standard_const (Or.inr rfl) hv1, eq_inv_of_mul_eq_one_right h5, inv_inv, sq]

/-- The unit vectors are a frame of the line. -/
theorem isFibreFrame_unit (u : GradedBasis Zero) : IsFibreFrame form zeroMap zeroLine u
    (fun _ : Fin 1 => ⟨0, fun _ => 1⟩) (fun _ => ⟨-1, fun _ => 1⟩) standard := by
  have h := lineFrame (d := 1) (v := standard) (fun k i => by
    rw [Supplements.QuadraticFibre.standard_apply, ite_self]) u
  refine ⟨fun r => trivial, h.1, fun r => ?_, fun r t => ?_, h.2⟩
  · rw [show (fun k => LinearMap.range (zeroMap k)) = fun _ => ⊥ from
      funext fun k => LinearMap.range_zero, GaussianPushforwardSanity.orthogonal_bot]
    trivial
  · rw [if_pos (Subsingleton.elim r t)]
    exact (form_const (by norm_num) (Or.inl rfl) 1 1).trans (mul_one 1)

open Classical in
/-- The map to the pair sends points to points. -/
theorem sumImage_fibreMap {B : GradedSpace.{0}} {R : Type*} [CommRing R] {m : ℕ}
    (e : Fin m → Σ g, pair g)
    (x : (((GradedSpace.ofDegrees Zero).prod B).prod (lineSpace fun r => (e r).1)).Point)
    (g : ((GradedSpace.ofDegrees pair).prod B).Point → R) (hg : ∀ i, g ⟨i, 0⟩ = 0) :
    (fibreMap zeroMap e).sumImage x g = g (fibrePoint zeroMap e x) := by
  obtain ⟨(k | i) | r, x⟩ := x <;>
    exact DFinsupp.sum_single_index (hg _)

/-- The Gaussian integral in another coordinate. -/
theorem gaussianIntegral_scale {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    gaussianIntegral ![0] !![a * c ^ 2] 1 = ((|c|⁻¹ : ℝ) : ℂ) * gaussianIntegral ![0] !![a] 1 := by
  have h (b : ℝ) (hb : b ≠ 0) : gaussianIntegral ![0] !![b] 1 =
      gaussianNormalisation ![0] !![b] 1 :=
    gaussianIntegral_eq_of_det_ne_zero one_pos (fun r s _ => by simp)
      (fun r s => by simp [koszulSign, Subsingleton.elim r s]) (by simpa)
  have hs : SignType.sign (a * c ^ 2) = SignType.sign a := by
    rw [sign_mul, sign_pos (by positivity : 0 < c ^ 2), mul_one]
  rw [h _ (mul_ne_zero ha (pow_ne_zero 2 hc)), h a ha,
    GaussianPushforwardSanity.gaussianNormalisation_one,
    GaussianPushforwardSanity.gaussianNormalisation_one, hs, abs_mul, abs_pow, sq_abs,
    Real.sqrt_mul (abs_nonneg a), Real.sqrt_sq_eq_abs, mul_inv]
  push_cast
  ring

/-! ### Moments -/

section Line

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- **The expectation value of a function on the line**: the moments. -/
theorem coeff_expectationValue_line {deg : Fin 1 → ℤ} {W : GradedSpace.{0}} (q : GL (Fin 1) ℝ)
    (ψ : PowerSeries K) (k : ℕ) (l : List W.Point) :
    (expectationValue deg q W (ofCoordinate lineHeight ψ) l).coeff k = if l = [] then
      ((Complex.I / 2) ^ k / (k.factorial : ℂ)) •
        (algebraMap ℝ K (q 0 0)⁻¹ ^ k * ((2 * k).factorial * coeff (2 * k) ψ)) else 0 := by
  have hq : ((q : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) 0 0 = (q 0 0)⁻¹ := by
    rw [Matrix.inv_subsingleton]
    simp
  rw [expectationValue, coeff_mk, iterate_contraction_line (c := algebraMap ℝ K (q 0 0)⁻¹)
    (p := ⟨Sum.inr (0 : Fin 1), (1 : ℝ)⟩) rfl fun g l => by
      rw [wickContraction, Fin.sum_univ_one, Fin.sum_univ_one, hq, Algebra.smul_def],
    ofCoordinate_C_mul]
  obtain _ | ⟨x, l⟩ := l
  · rw [if_pos rfl, List.map_nil, ofCoordinate, List.map_nil, List.prod_nil, one_smul,
      List.length_nil, Nat.factorial_zero, Nat.cast_one, one_mul, coeff_zero_eq_constantCoeff,
      constantCoeff_iterate_derivative]
  · have hx : lineHeight (W := W) (deg := deg) ⟨Sum.inl x.1, x.2⟩ = 0 := rfl
    rw [if_neg (List.cons_ne_nil _ _), ofCoordinate, List.map_cons, List.map_cons, List.prod_cons,
      hx, zero_mul, zero_smul, mul_zero, smul_zero]

/-- The term of order `k` of the stationary phase series of `exp (i a x² / 2ħ) ψ(x)`: the Gaussian
integral times the moment of order `2 k`. -/
def moment (a : ℝ) (s : K) (ψ : PowerSeries K) (k : ℕ) : K :=
  gaussianIntegral ![0] !![a] 1 • (s ^ (2 * k + 1) * ((Complex.I / 2) ^ k / (k.factorial : ℂ)) •
    (algebraMap ℝ K a⁻¹ ^ k * ((2 * k).factorial * PowerSeries.coeff (2 * k) ψ)))

/-- The moments of another quadratic exponential. -/
theorem moment_weightSeries {a : ℝ} {s : K} (hs : s ≠ 0) (d : ℝ) (k : ℕ) :
    moment a s (weightSeries (algebraMap ℂ K (d * Complex.I) * (s ^ 2)⁻¹)) k =
      algebraMap ℂ K (gaussianIntegral ![0] !![a] 1 *
        ((k.centralBinom * (-(d / a) / 4) ^ k : ℝ) : ℂ)) * s := by
  have := charZero K
  have h1 : 2 * k / 2 = k := by omega
  have h2 : (Complex.I / 2) ^ k / (k.factorial : ℂ) * ((a⁻¹ : ℝ) ^ k * ((2 * k).factorial *
      ((d * Complex.I / 2) ^ k / (k.factorial : ℂ)))) =
        ((k.centralBinom * (-(d / a) / 4) ^ k : ℝ) : ℂ) := by
    have h3 : (k.centralBinom : ℂ) = (2 * k).factorial / (k.factorial * k.factorial) := by
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.cast_add_choose]
    have h4 : (Complex.I / 2) ^ k * (((a⁻¹ : ℝ) : ℂ) ^ k * (d * Complex.I / 2) ^ k) =
        (-((d : ℂ) / a) / 4) ^ k := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      push_cast
      linear_combination (d / a / 4 : ℂ) * Complex.I_sq
    push_cast at h4 ⊢
    rw [← h4, h3]
    ring
  rw [moment, weightSeries, PowerSeries.coeff_mk, if_pos ⟨k, by ring⟩, h1, ← h2]
  have h5 : (algebraMap ℂ K (d * Complex.I) * (s ^ 2)⁻¹ / 2) ^ k =
      algebraMap ℂ K ((d * Complex.I / 2) ^ k) * (s ^ (2 * k))⁻¹ := by
    rw [mul_div_right_comm, mul_pow, map_pow, map_div₀, map_ofNat, inv_pow, ← pow_mul]
  rw [h5, show algebraMap ℝ K a⁻¹ = algebraMap ℂ K ((a⁻¹ : ℝ) : ℂ) from rfl, Algebra.smul_def,
    Algebra.smul_def, pow_succ]
  simp only [map_mul, map_div₀, map_natCast, map_pow]
  field_simp

/-- The moments of `exp (i x³ / 6ħ)` of the other orders vanish. -/
theorem moment_cubicSeries_of_not_dvd (a : ℝ) (s κ : K) {k : ℕ} (hk : ¬ 3 ∣ k) :
    moment a s (cubicSeries κ) k = 0 := by
  have h3 : ¬ 3 ∣ 2 * k := by omega
  rw [moment, cubicSeries, PowerSeries.coeff_mk, if_neg h3, mul_zero, mul_zero, smul_zero, mul_zero,
    smul_zero]

/-- The moments of `exp (i x³ / 6ħ)`. -/
theorem moment_cubicSeries {s : K} (hs : s ≠ 0) (n : ℕ) :
    moment 1 s (cubicSeries (algebraMap ℂ K ((1 : ℝ) * Complex.I) * (s ^ 2)⁻¹)) (3 * n) =
      algebraMap ℂ K (gaussianIntegral ![0] !![1] 1 * (Complex.I ^ n * ((6 * n).factorial /
        (288 ^ n * (3 * n).factorial * (2 * n).factorial)))) * s ^ (2 * n + 1) := by
  have := charZero K
  have h1 : 2 * (3 * n) / 3 = 2 * n := by omega
  have h2 : 2 * (3 * n) = 6 * n := by ring
  rw [moment, cubicSeries, PowerSeries.coeff_mk, if_pos ⟨2 * n, by ring⟩, h1, h2]
  have h3 : (Complex.I / 2) ^ (3 * n) / ((3 * n).factorial : ℂ) * ((6 * n).factorial *
      ((Complex.I / 6) ^ (2 * n) / ((2 * n).factorial : ℂ))) = Complex.I ^ n * ((6 * n).factorial /
        (288 ^ n * (3 * n).factorial * (2 * n).factorial)) := by
    have h4 : (Complex.I / 2) ^ (3 * n) * (Complex.I / 6) ^ (2 * n) = Complex.I ^ n / 288 ^ n := by
      rw [pow_mul, pow_mul, ← mul_pow, ← div_pow]
      congr 1
      linear_combination (Complex.I ^ 3 / 288 - Complex.I / 288) * Complex.I_sq
    rw [div_mul_eq_mul_div, mul_left_comm, mul_div_assoc', h4]
    ring
  have h5 : (algebraMap ℂ K ((1 : ℝ) * Complex.I) * (s ^ 2)⁻¹ / 6) ^ (2 * n) =
      algebraMap ℂ K ((Complex.I / 6) ^ (2 * n)) * (s ^ (4 * n))⁻¹ := by
    rw [Complex.ofReal_one, one_mul, mul_div_right_comm, mul_pow, map_pow, map_div₀, map_ofNat,
      inv_pow, ← pow_mul, ← mul_assoc]
    norm_num
  have h6 : s ^ (6 * n + 1) = s ^ (2 * n + 1) * s ^ (4 * n) := by
    rw [← pow_add]
    congr 1
    ring
  rw [← h3, h5, h6, inv_one, map_one, one_pow, one_mul, Algebra.smul_def, Algebra.smul_def]
  simp only [map_mul, map_div₀, map_natCast]
  field_simp

/-- **One frame of the line** gives the series of moments. -/
theorem integral_iff [TopologicalSpace K] {B : GradedSpace.{0}} {a : ℝ} (ha : a ≠ 0) {s : K}
    (hs : s ≠ 0) (ψ : PowerSeries K) {c : ℝ} (hc : c ≠ 0) {e : Fin 1 → Σ g, pair g}
    (he : ∀ r, e r = ⟨0, fun _ => c⟩) {v : GradedBasis pair} (hv : berezinian standard v = c ^ 2)
    (F : List ((GradedSpace.ofDegrees Zero).prod B).Point → K) :
    (∃ q : GL (Fin 1) ℝ, (∀ r t, q r t = weight a (e r).1 (e t).1 (e r).2 (e t).2) ∧
      ∃ g ∈ formalFunctions (((GradedSpace.ofDegrees Zero).prod B).prod
          (lineSpace fun r => (e r).1)) K,
        (fibreMap zeroMap e).comap
            (lineDensity (weightSeries (algebraMap ℂ K (a * Complex.I) * (s ^ 2)⁻¹) * ψ) v) =
          mul (exponential (fun l =>
            lineQuadratic (fun r => (e r).1) q Complex.I _ l • (s ^ 2)⁻¹) (zero_smul ℂ _)) g ∧
        ∀ l, HasSum (fun k : ℕ => gaussianIntegral (fun r => (e r).1) q 1 •
          (s ^ (2 * k + ∑ r, ((e r).1.negOnePow : ℤ)) *
            (expectationValue _ q _ g l).coeff k)) (F l)) ↔
      ∀ l, HasSum (fun k => if l = [] then moment a s ψ k else 0) (F l) := by
  obtain rfl : e = fun _ => ⟨0, fun _ => c⟩ := funext he
  set κ : K := algebraMap ℂ K (a * Complex.I) * (s ^ 2)⁻¹ with hκ
  set ψ' : PowerSeries K := PowerSeries.C (algebraMap ℝ K |c|) *
    PowerSeries.rescale (algebraMap ℝ K c) ψ with hψ'
  have hw : weight a 0 0 (fun _ => c) (fun _ => c) = a * c ^ 2 := by
    simp [weight, sq]
  have hfac : ∀ q : GL (Fin 1) ℝ, q 0 0 = a * c ^ 2 → ∀ h0,
      (fibreMap zeroMap fun _ : Fin 1 => ⟨0, fun _ => c⟩).comap
          (lineDensity (B := B) (weightSeries κ * ψ) v) =
        mul (exponential (fun l => lineQuadratic (fun _ => 0) q Complex.I _ l • (s ^ 2)⁻¹) h0)
          (ofCoordinate lineHeight ψ') := fun q hq h0 => by
    have h1 : algebraMap ℂ K (q 0 0 * Complex.I) * (s ^ 2)⁻¹ = algebraMap ℝ K c ^ 2 * κ := by
      rw [hκ, ← mul_assoc, ← map_pow, hq,
        show algebraMap ℝ K (c ^ 2) = algebraMap ℂ K ((c ^ 2 : ℝ) : ℂ) from rfl, ← map_mul]
      congr 2
      push_cast
      ring
    have h2 : |c ^ 2| ^ (1 / 2 : ℝ) = |c| := by
      rw [abs_pow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (abs_nonneg c)]
    rw [exponential_mul_ofCoordinate rfl, h1,
      comap_lineDensity (sumImage_fibreMap fun _ : Fin 1 => ⟨0, fun _ => c⟩), hv, h2, map_mul,
      rescale_weightSeries, mul_left_comm]
  have hmem : ofCoordinate lineHeight ψ' ∈ formalFunctions
      (((GradedSpace.ofDegrees Zero).prod B).prod (lineSpace fun _ : Fin 1 => 0)) K :=
    ofCoordinate_mem (degree_of_lineHeight_ne rfl) lineHeight_linear.1 lineHeight_linear.2 ψ'
  have hval : ∀ q : GL (Fin 1) ℝ, q 0 0 = a * c ^ 2 →
      ∀ (l : List ((GradedSpace.ofDegrees Zero).prod B).Point) (k : ℕ),
      gaussianIntegral (m := 1) (fun _ => 0) q 1 •
        (s ^ (2 * k + ∑ _ : Fin 1, ((0 : ℤ).negOnePow : ℤ)) *
          (expectationValue (fun _ => 0) q _ (ofCoordinate lineHeight ψ') l).coeff k) =
      if l = [] then moment a s ψ k else 0 := fun q hq l k => by
    have hq' : (q : Matrix (Fin 1) (Fin 1) ℝ) = !![a * c ^ 2] := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hq]
      rfl
    rw [coeff_expectationValue_line, hq', show (fun _ : Fin 1 => (0 : ℤ)) = ![0] from
      funext fun i => by fin_cases i; rfl, gaussianIntegral_scale ha hc]
    split_ifs with hl
    · have h1 : s ^ (2 * (k : ℤ) + ∑ _ : Fin 1, ((0 : ℤ).negOnePow : ℤ)) = s ^ (2 * k + 1) := by
        rw [Fin.sum_univ_one, Int.negOnePow_zero, ← zpow_natCast]
        push_cast
        rfl
      have hA : algebraMap ℝ K a ≠ 0 := (map_ne_zero _).2 ha
      have hC : algebraMap ℝ K c ≠ 0 := (map_ne_zero _).2 hc
      have hD : algebraMap ℝ K |c| ≠ 0 := (map_ne_zero _).2 (abs_ne_zero.2 hc)
      rw [moment, hψ', PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, h1, mul_smul,
        show ∀ z : K, (((|c|⁻¹ : ℝ) : ℂ)) • z = (algebraMap ℝ K |c|)⁻¹ * z from fun z => by
          rw [Algebra.smul_def, ← map_inv₀]; rfl,
        show (!![a * c ^ 2] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = a * c ^ 2 from rfl]
      simp only [Algebra.smul_def, map_inv₀, map_mul, map_pow, mul_inv, mul_pow, inv_pow, ← pow_mul]
      field_simp
    · rw [mul_zero, smul_zero]
  constructor
  · rintro ⟨q, hq, g, -, hgeq, hsum⟩ l
    have hq0 : q 0 0 = a * c ^ 2 := (hq 0 0).trans hw
    obtain rfl : g = ofCoordinate lineHeight ψ' :=
      eq_of_exponential_mul_eq rfl (hgeq.symm.trans (hfac q hq0 _))
    exact (funext (hval q hq0 l) : _ = _) ▸ hsum l
  · intro h
    have hdet : (!![a * c ^ 2] : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0 := by
      simp [ha, hc]
    set q := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
    have hq0 : q 0 0 = a * c ^ 2 := rfl
    refine ⟨q, fun r t => ?_, ofCoordinate lineHeight ψ', hmem, hfac q hq0 _, fun l => ?_⟩
    · rw [Subsingleton.elim r 0, Subsingleton.elim t 0]
      exact hq0.trans hw.symm
    · exact (funext (hval q hq0 l) : _ = _).symm ▸ h l

end Line

end BVBFV.BVPushforwardSanity
