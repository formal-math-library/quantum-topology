import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.MinimalResolution
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The minimal free resolution over `𝔽₂[x]/(xᴺ)`

The trivial module `𝔽₂` over `R = 𝔽₂[x]/(xᴺ)`, `|x| = 1`, `N ≥ 2`, has the periodic minimal free
resolution `⋯ → R → R → R` whose boundaries are alternately multiplication by `x` and by `xᴺ⁻¹`.
-/

open Finsupp Polynomial

namespace ComplementaryLemmas.TruncatedPolynomial

/-- The algebra `R = 𝔽₂[x]/(x^{m+2})`. -/
abbrev TruncatedRing (m : ℕ) : Type := (ZMod 2)[X] ⧸ Ideal.span {(X : (ZMod 2)[X]) ^ (m + 2)}

/-- The class `x` of the variable. -/
noncomputable def x (m : ℕ) : TruncatedRing m := Ideal.Quotient.mk _ X

/-- The augmentation `R → 𝔽₂`, `x ↦ 0`. -/
noncomputable def aug (m : ℕ) : TruncatedRing m →ₐ[ZMod 2] ZMod 2 :=
  Ideal.Quotient.liftₐ _ (Polynomial.aeval (0 : ZMod 2)) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp

variable {m : ℕ}

theorem aug_mk (p : (ZMod 2)[X]) : aug m (Ideal.Quotient.mk _ p) = p.coeff 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact Polynomial.coe_aeval_eq_eval (0 : ZMod 2) ▸ rfl

theorem aug_x : aug m (x m) = 0 := by
  rw [x, aug_mk, coeff_X_zero]

theorem mk_eq_zero_iff (p : (ZMod 2)[X]) :
    (Ideal.Quotient.mk _ p : TruncatedRing m) = 0 ↔ (X : (ZMod 2)[X]) ^ (m + 2) ∣ p := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- `x^{m+2} = 0`. -/
theorem x_pow : x m ^ (m + 2) = 0 := by
  rw [x, ← map_pow, mk_eq_zero_iff]

/-- For `i + j = m + 2`, `xⁱ r = 0` exactly when `r` is a multiple of `xʲ`. -/
theorem pow_mul_eq_zero_iff {i j : ℕ} (h : i + j = m + 2) (r : TruncatedRing m) :
    x m ^ i * r = 0 ↔ ∃ a, x m ^ j * a = r := by
  constructor
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    intro hr
    rw [x, ← map_pow, ← map_mul, mk_eq_zero_iff, ← h, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero i X_ne_zero)] at hr
    obtain ⟨q, rfl⟩ := hr
    exact ⟨Ideal.Quotient.mk _ q, by rw [x, ← map_pow, ← map_mul]⟩
  · rintro ⟨a, rfl⟩
    rw [← mul_assoc, ← pow_add, h, x_pow, zero_mul]

/-- The augmentation ideal of `R` is `x R`. -/
theorem aug_eq_zero_iff (r : TruncatedRing m) : aug m r = 0 ↔ ∃ a, x m ^ 1 * a = r := by
  constructor
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    intro hr
    rw [aug_mk, ← X_dvd_iff] at hr
    obtain ⟨q, rfl⟩ := hr
    exact ⟨Ideal.Quotient.mk _ q, by rw [pow_one, x, ← map_mul]⟩
  · rintro ⟨a, rfl⟩
    rw [pow_one, map_mul, aug_x, zero_mul]

/-- If `x r` is a multiple of `x²`, then `r` lies in the augmentation ideal. -/
theorem aug_eq_zero_of_mul_eq {i : ℕ} {r t : TruncatedRing m}
    (h : x m ^ 1 * r = x m ^ (i + 2) * t) : aug m r = 0 := by
  have e : x m ^ (i + 2) = x m ^ 1 * x m ^ (i + 1) := by rw [← pow_add]; congr 1; omega
  rw [e, mul_assoc, ← sub_eq_zero, ← mul_sub, pow_mul_eq_zero_iff (j := m + 1) (by omega)] at h
  obtain ⟨b, hb⟩ := h
  rw [← sub_add_cancel r (x m ^ (i + 1) * t), ← hb, map_add, map_mul, map_mul, map_pow, map_pow,
    aug_x, zero_pow (by omega), zero_pow (by omega), zero_mul, zero_mul, add_zero]

/-- The trivial module `𝔽₂ = R ⧸ R·ker ε`. -/
abbrev F2 (m : ℕ) : Type :=
  Subalgebra.HopfQuotient (⊤ : Subalgebra (ZMod 2) (TruncatedRing m)) (aug m)

theorem mem_hopfQuotientIdeal_iff (r : TruncatedRing m) :
    r ∈ (⊤ : Subalgebra (ZMod 2) (TruncatedRing m)).hopfQuotientIdeal (aug m) ↔ aug m r = 0 := by
  constructor
  · intro hr
    induction hr using Submodule.span_induction with
    | mem x hx => exact hx.2
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  · exact fun h => Submodule.subset_span ⟨Algebra.mem_top, h⟩

/-- Elements of the augmentation ideal act by zero on `𝔽₂`. -/
theorem smul_eq_zero {r : TruncatedRing m} (hr : aug m r = 0) (q : F2 m) : r • q = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_hopfQuotientIdeal_iff,
    smul_eq_mul, map_mul, hr, zero_mul]

/-- The free module `C_s` on one generator. -/
abbrev Free (m : ℕ) : Type := {g : ℕ // (g : ℕ∞) < 1} →₀ TruncatedRing m

/-- The one generator of `C_s`. -/
def gen : {g : ℕ // (g : ℕ∞) < 1} := ⟨0, by simp⟩

theorem eq_gen (g : {g : ℕ // (g : ℕ∞) < 1}) : g = gen :=
  Subtype.ext (by simpa [gen] using g.2)

/-- The exponent of the boundary `C_{s+1} → C_s`: `1` for even `s` and `m + 1` for odd `s`. -/
def exponent (m s : ℕ) : ℕ := 1 + m * (s % 2)

theorem exponent_add (m s : ℕ) : exponent m s + exponent m (s + 1) = m + 2 := by
  unfold exponent
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · rw [h, show (s + 1) % 2 = 1 by omega]
    omega
  · rw [h, show (s + 1) % 2 = 0 by omega]
    omega

theorem mem_range_iff {i : ℕ} (f : Free m) :
    f ∈ LinearMap.range (x m ^ i • (LinearMap.id : Free m →ₗ[TruncatedRing m] Free m)) ↔
      ∃ a, x m ^ i * a = f gen := by
  have hf : f = single gen (f gen) := Finsupp.ext fun g => by rw [eq_gen g, single_eq_same]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h gen, rfl⟩
  · rintro ⟨a, ha⟩
    refine ⟨single gen a, ?_⟩
    rw [hf, ← ha]
    simp

theorem mem_ker_iff {i : ℕ} (f : Free m) :
    f ∈ LinearMap.ker (x m ^ i • (LinearMap.id : Free m →ₗ[TruncatedRing m] Free m)) ↔
      x m ^ i * f gen = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact DFunLike.congr_fun h gen
  · intro h
    refine Finsupp.ext fun g => ?_
    rw [eq_gen g]
    exact h

/-- The grading of `R` with `|x| = 1`. -/
noncomputable def grading (m n : ℕ) : Submodule (ZMod 2) (TruncatedRing m) :=
  Submodule.span (ZMod 2) {x m ^ n}

/-- The minimal free resolution `⋯ → R → R → R` of `𝔽₂` over `R = 𝔽₂[x]/(xᴺ)`, `N = m + 2`, with
boundaries alternately `x` and `xᴺ⁻¹`; the generators have internal degrees `0, 1, N, N + 1, …`. -/
noncomputable def res (m : ℕ) :
    MinimalFreeResolution (ZMod 2) (TruncatedRing m) (aug m) (grading m) where
  rank _ := 1
  deg s _ := (m + 2) * (s / 2) + s % 2
  deg_mono _ _ _ _ := le_rfl
  d s := x m ^ exponent m s • LinearMap.id
  aug := Submodule.mkQ _ ∘ₗ Finsupp.lapply gen
  aug_surjective q := by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨single gen r, by simp⟩
  ker_aug := by
    ext f
    refine Iff.trans ?_ (mem_range_iff f).symm
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lapply_apply,
      Submodule.Quotient.mk_eq_zero, mem_hopfQuotientIdeal_iff]
    exact aug_eq_zero_iff _
  exact s := by
    ext f
    exact (mem_ker_iff f).trans
      ((pow_mul_eq_zero_iff (exponent_add m s) _).trans (mem_range_iff f).symm)
  homogeneous s a b := by
    have e : (m + 2) * ((s + 1) / 2) + (s + 1) % 2 =
        (m + 2) * (s / 2) + s % 2 + exponent m s := by
      unfold exponent
      rcases Nat.mod_two_eq_zero_or_one s with h | h
      · rw [h, show (s + 1) % 2 = 1 by omega, show (s + 1) / 2 = s / 2 by omega]
        omega
      · rw [h, show (s + 1) % 2 = 0 by omega, show (s + 1) / 2 = s / 2 + 1 by omega]
        rw [mul_add]
        omega
    refine Or.inr ⟨e ▸ Nat.le_add_right _ _, ?_⟩
    rw [eq_gen a, eq_gen b, e, Nat.add_sub_cancel_left]
    have h : (x m ^ exponent m s • LinearMap.id : Free m →ₗ[TruncatedRing m] Free m)
        (single gen 1) gen = x m ^ exponent m s := by
      simp
    rw [h]
    exact Submodule.mem_span_singleton_self _
  aug_homogeneous _ := Or.inr rfl
  minimal s φ := by
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      LinearMap.zero_apply]
    exact smul_eq_zero (by rw [exponent, map_pow, aug_x, zero_pow (by omega)]) _

/-- The class dual to the generator of `C_s` on an element of `C_s`. -/
theorem dualCocycle_apply (s : ℕ) (f : Free m) :
    (res m).dualCocycle s 0 f = Submodule.Quotient.mk (f gen) := by
  have h : ((0 : ℕ) : ℕ∞) < (res m).rank s := by
    change ((0 : ℕ) : ℕ∞) < 1
    simp
  rw [MinimalFreeResolution.dualCocycle, dif_pos h]
  rfl

/-- The class dual to the generator of `C_s` is not zero. -/
theorem dualCocycle_ne_zero (m s : ℕ) : (res m).dualCocycle s 0 ≠ 0 := by
  intro h
  have h1 := (dualCocycle_apply s (single gen (1 : TruncatedRing m))).symm.trans
    (LinearMap.congr_fun h (single gen (1 : TruncatedRing m)))
  rw [single_eq_same, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero,
    mem_hopfQuotientIdeal_iff, map_one] at h1
  exact one_ne_zero h1

/-- Every class is zero on the multiples of `x`. -/
theorem apply_smul_eq_zero {i : ℕ} (hi : i ≠ 0)
    (φ : Free m →ₗ[TruncatedRing m] F2 m) (f : Free m) : φ (x m ^ i • f) = 0 := by
  rw [map_smul]
  exact smul_eq_zero (by rw [map_pow, aug_x, zero_pow hi]) _

/-- Composites of multiplications by powers of `x` with equal sums of exponents are equal. -/
theorem smul_comp_smul (m i j i' j' : ℕ) (h : i + j = i' + j') :
    (x m ^ i • LinearMap.id : Free m →ₗ[TruncatedRing m] Free m) ∘ₗ
      (x m ^ j • LinearMap.id) = (x m ^ i' • LinearMap.id) ∘ₗ (x m ^ j' • LinearMap.id) := by
  refine LinearMap.ext fun f => Finsupp.ext fun g => ?_
  change x m ^ i * (x m ^ j * f g) = x m ^ i' * (x m ^ j' * f g)
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, h]

/-- The chain map that lifts the generator `h` of `Ext¹`: alternately `1` and `xᴺ⁻²`. -/
noncomputable def generatorLift (m : ℕ) : (res m).CocycleLift 1 ((res m).dualCocycle 1 0) where
  f n := x m ^ (m * (n % 2)) • LinearMap.id
  aug_comp := by
    refine LinearMap.ext fun f => Eq.trans ?_ (dualCocycle_apply 1 f).symm
    change (Submodule.Quotient.mk ((x m ^ (m * 0) • f) gen) : F2 m) = _
    rw [mul_zero, pow_zero, one_smul]
    rfl
  comm n := by
    have e : exponent m n + m * ((n + 1) % 2) = m * (n % 2) + exponent m (1 + n) := by
      unfold exponent
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rw [h, show (n + 1) % 2 = 1 by omega, show (1 + n) % 2 = 1 by omega]
        omega
      · rw [h, show (n + 1) % 2 = 0 by omega, show (1 + n) % 2 = 0 by omega]
        omega
    exact smul_comp_smul m _ _ _ _ e

end ComplementaryLemmas.TruncatedPolynomial
