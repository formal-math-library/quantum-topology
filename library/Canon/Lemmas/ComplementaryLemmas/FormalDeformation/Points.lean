import Canon.Lemmas.ComplementaryLemmas.FormalGroup.IdealCongruence
import Canon.Lemmas.ComplementaryLemmas.FormalGroupPoints.Inverse
import Canon.Lemmas.ComplementaryLemmas.FormalGroupPoints.SecondOrder
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Multiplication by `p` on the points of a formal group law

The points of a commutative formal group law `F` over `R` with values in a power series ring form an
abelian group. If `p` lies in an ideal `I` with `I ^ s = 0`, then `p ^ s` times a point depends only
on the point modulo `I`.
-/

noncomputable section

open MvPowerSeries ComplementaryLemmas.FunctionalEquation

namespace ComplementaryLemmas.FormalGroup

variable {R S : Type*} [CommRing R] [CommRing S] (F : FormalGroup R) {σ τ : Type*}

/-- Every formal group law is `F(X, Y) = X + Y + XY·H(X, Y)`. -/
theorem exists_eq_add_mul : ∃ H : MvPowerSeries (Fin 2) R,
    F.toPowerSeries = X 0 + X 1 + X 0 * X 1 * H := by
  classical
  have h0 (d : Fin 2 →₀ ℕ) (hd : d 0 = 0) : coeff d (F.toPowerSeries - (X 0 + X 1)) = 0 := by
    have e : d = Finsupp.single 1 (d 1) := by ext i; fin_cases i <;> simp [hd]
    by_cases h1 : d 1 = 1
    · rw [e, h1]
      simp [F.lin_coeff_Y, coeff_index_single_X]
    · rw [e, map_sub, coeff_single_one F h1, map_add, coeff_X, coeff_X, if_neg, if_neg]
      · simp
      · exact fun e ↦ h1 (by simpa using congrArg (· 1) e)
      · exact fun e ↦ by simpa using congrArg (· 0) e
  have h1 (d : Fin 2 →₀ ℕ) (hd : d 1 = 0) : coeff d (F.toPowerSeries - (X 0 + X 1)) = 0 := by
    have e : d = Finsupp.single 0 (d 0) := by ext i; fin_cases i <;> simp [hd]
    by_cases h1 : d 0 = 1
    · rw [e, h1]
      simp [F.lin_coeff_X, coeff_index_single_X]
    · rw [e, map_sub, coeff_single_zero F h1, map_add, coeff_X, coeff_X, if_neg, if_neg]
      · simp
      · exact fun e ↦ by simpa using congrArg (· 1) e
      · exact fun e ↦ h1 (by simpa using congrArg (· 0) e)
  obtain ⟨A, hA⟩ := X_dvd_iff.2 h0
  obtain ⟨H, hH⟩ : X 1 ∣ A := X_dvd_iff.2 fun d hd ↦ by
    have := h1 (d + Finsupp.single 0 1) (by simp [hd])
    rwa [hA, add_comm, X, coeff_add_monomial_mul, one_mul] at this
  exact ⟨H, by rw [← sub_eq_iff_eq_add', hA, hH, mul_assoc]⟩

/-- The values of two points may be substituted into a series in two variables. -/
theorem hasSubst_pair (x y : F.Point σ) : HasSubst ![x.val, y.val] :=
  hasSubst_of_constantCoeff_nilpotent fun i ↦ by
    fin_cases i
    · exact x.2
    · exact y.2

/-- `x +_F y = x + y + x y h` for some series `h`. -/
theorem exists_val_add (x y : F.Point σ) : ∃ h : MvPowerSeries σ R,
    (x + y).val = x.val + y.val + x.val * y.val * h := by
  obtain ⟨H, hH⟩ := exists_eq_add_mul F
  have hs := hasSubst_pair F x y
  refine ⟨H.subst ![x.val, y.val], ?_⟩
  rw [FormalGroup.add_apply, hH, subst_add hs, subst_add hs, subst_mul hs, subst_mul hs,
    subst_X hs, subst_X hs]
  rfl

/-- The points in one variable without constant term form a submonoid, on which the linear
coefficient is additive. -/
theorem coeff_add_of_constantCoeff {x y : F.Point Unit} (hx : constantCoeff x.val = 0)
    (hy : constantCoeff y.val = 0) : constantCoeff (x + y).val = 0 ∧
      PowerSeries.coeff 1 (x + y).val = PowerSeries.coeff 1 x.val + PowerSeries.coeff 1 y.val := by
  obtain ⟨h, hh⟩ := exists_val_add F x y
  have hx' : PowerSeries.constantCoeff x.val = 0 := hx
  have hy' : PowerSeries.constantCoeff y.val = 0 := hy
  refine ⟨by rw [hh, map_add, map_add, map_mul, map_mul, hx, hy]; ring, ?_⟩
  obtain ⟨a, ha⟩ := PowerSeries.X_dvd_iff.2 hx'
  obtain ⟨b, hb⟩ := PowerSeries.X_dvd_iff.2 hy'
  have h0 : PowerSeries.coeff 1 (x.val * y.val * h) = 0 := by
    have e : x.val * y.val * h = PowerSeries.X ^ 2 * (a * b * h) := by rw [ha, hb]; ring
    rw [e]
    exact PowerSeries.X_pow_dvd_iff.1 (dvd_mul_right _ _) 1 one_lt_two
  rw [hh, map_add, map_add, h0, _root_.add_zero]

/-- Constant and linear coefficient of a multiple of a point with constant coefficient `0`. -/
theorem coeff_nsmul_of_constantCoeff {x : F.Point Unit} (hx : constantCoeff x.val = 0) (n : ℕ) :
    constantCoeff (n • x).val = 0 ∧
      PowerSeries.coeff 1 (n • x).val = n * PowerSeries.coeff 1 x.val := by
  induction n with
  | zero =>
    rw [zero_nsmul, FormalGroup.zero_apply, Nat.cast_zero, zero_mul]
    exact ⟨map_zero _, map_zero _⟩
  | succ n ih =>
    obtain ⟨h0, h1⟩ := coeff_add_of_constantCoeff F ih.1 hx
    rw [succ_nsmul]
    exact ⟨h0, by rw [h1, ih.2]; push_cast; ring⟩

/-- For a point `x` with coefficients in `J`, the multiple `n x` is `n` times the series of `x`
modulo `J ^ 2`. -/
theorem val_nsmul_sub_mem {J : Ideal R} {x : F.Point σ} (hx : x.val ∈ coeffIdeal σ J) (n : ℕ) :
    (n • x).val - n • x.val ∈ coeffIdeal σ (J * J) := by
  induction n with
  | zero =>
    rw [zero_nsmul, zero_nsmul, FormalGroup.zero_apply, sub_zero]
    exact Ideal.zero_mem _
  | succ n ih =>
    obtain ⟨h, hh⟩ := exists_val_add F (n • x) x
    have hn : (n • x).val ∈ coeffIdeal σ J := by
      rw [← sub_add_cancel (n • x).val (n • x.val)]
      exact Ideal.add_mem _ (coeffIdeal_mono Ideal.mul_le_left ih)
        (Submodule.smul_of_tower_mem _ _ hx)
    rw [succ_nsmul, hh, succ_nsmul, show (n • x).val + x.val + (n • x).val * x.val * h -
      (n • x.val + x.val) = ((n • x).val - n • x.val) + (n • x).val * x.val * h by ring]
    exact Ideal.add_mem _ ih (Ideal.mul_mem_right _ _ (mul_mem_coeffIdeal hn hx))

variable {p : ℕ} {I : Ideal R}

/-- If `p` lies in `I`, then multiplication by `p` takes the points with coefficients in `J ≤ I` to
points with coefficients in `I J`. -/
theorem val_nsmul_mem_mul (hp : (p : R) ∈ I) {J : Ideal R} (hJ : J ≤ I) {x : F.Point σ}
    (hx : x.val ∈ coeffIdeal σ J) : (p • x).val ∈ coeffIdeal σ (I * J) := by
  rw [← sub_add_cancel (p • x).val (p • x.val)]
  refine Ideal.add_mem _ (coeffIdeal_mono (Ideal.mul_mono_left hJ) (val_nsmul_sub_mem F hx p))
    (mem_coeffIdeal.2 fun d ↦ ?_)
  rw [map_nsmul, nsmul_eq_mul]
  exact Ideal.mul_mem_mul hp (mem_coeffIdeal.1 hx d)

/-- If `p` lies in `I`, then `p ^ s` times a point with coefficients in `I` has its coefficients in
`I ^ (s + 1)`. -/
theorem val_pow_nsmul_mem (hp : (p : R) ∈ I) {x : F.Point σ} (hx : x.val ∈ coeffIdeal σ I)
    (s : ℕ) : (p ^ s • x).val ∈ coeffIdeal σ (I ^ (s + 1)) := by
  induction s with
  | zero => rwa [pow_zero, one_nsmul, _root_.zero_add, pow_one]
  | succ s ih =>
    rw [pow_succ' p, mul_nsmul', pow_succ' I]
    exact val_nsmul_mem_mul F hp (Ideal.pow_le_self s.succ_ne_zero) ih

/-- Points cancel. -/
theorem point_add_right_cancel {x y z : F.Point σ} (h : x + z = y + z) : x = y := by
  rw [← _root_.add_zero x, ← point_add_neg F z, ← add_assoc, h, add_assoc, point_add_neg,
    _root_.add_zero]

/-- The difference of two points `x` and `y` is `x - y` up to a unit of the power series ring. -/
theorem exists_eq_add (x y : F.Point σ) : ∃ (d : F.Point σ) (u : (MvPowerSeries σ R)ˣ),
    x = d + y ∧ d.val = (x.val - y.val) * u := by
  have e : x = x + -y + y := by rw [add_assoc, point_neg_add, _root_.add_zero]
  obtain ⟨g, hg⟩ := exists_val_add F (x + -y) y
  rw [← e] at hg
  have hu : IsUnit (1 + y.val * g) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_mul]
    exact (Commute.isNilpotent_mul_right (Commute.all _ _) y.2).isUnit_one_add
  obtain ⟨u, hu⟩ := hu
  refine ⟨x + -y, u⁻¹, e, ?_⟩
  rw [Units.eq_mul_inv_iff_mul_eq, hu, hg]
  ring

/-- If `p` lies in `I` and `I ^ (s + 1) = 0`, then `p ^ s` times a point depends only on the point
modulo `I`. -/
theorem pow_nsmul_eq_of_sub_mem [F.IsComm] (hp : (p : R) ∈ I) {s : ℕ} (hI : I ^ (s + 1) = ⊥)
    {x y : F.Point σ} (h : x.val - y.val ∈ coeffIdeal σ I) : p ^ s • x = p ^ s • y := by
  obtain ⟨d, u, rfl, hd⟩ := exists_eq_add F x y
  have h0 : p ^ s • d = 0 := Subtype.ext (MvPowerSeries.ext fun n ↦ by
    have := mem_coeffIdeal.1 (val_pow_nsmul_mem F hp (hd ▸ Ideal.mul_mem_right _ _ h) s) n
    rw [hI] at this
    rw [this]
    rfl)
  rw [nsmul_add, h0, _root_.zero_add]

end ComplementaryLemmas.FormalGroup
