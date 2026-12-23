import Mathlib.Algebra.CharZero.Infinite
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.LaurentSeries

/-!
# Laurent series with twisted coefficients

For fields `R`, `S`, a ring map `σ : R → S` and `a ∈ S^×`, the ring map
`Σ r_n t^n ↦ Σ σ(r_n) aⁿ t^n` from `R((t))` to `S((t))`, and the substitution `s ↦ (s + c) / a` of
`F(s)`. The example of period rings of `p`-adic Hodge theory in the library
(`SemistablePeriodRingSanity.toyData`) is built from these maps.
-/

open Polynomial

noncomputable section

namespace ComplementaryLemmas.LaurentTwist

section Twist

variable {R S T : Type*} [Field R] [Field S] [Field T]

/-- The ring map `Σ r_n t^n ↦ Σ σ(r_n) aⁿ t^n`: `σ` on the coefficients, `t ↦ a t`. -/
def twist (σ : R →+* S) (a : Sˣ) : LaurentSeries R →+* LaurentSeries S where
  toFun x :=
    { coeff := fun n ↦ σ (x.coeff n) * ((a ^ n : Sˣ) : S)
      isPWO_support' := x.isPWO_support.mono fun n hn h0 ↦ hn (by simp [h0]) }
  map_one' := by
    ext n
    by_cases hn : n = 0
    · simp [hn]
    · simp [HahnSeries.coeff_one, hn]
  map_zero' := by
    ext n
    simp
  map_add' x y := by
    ext n
    simp [add_mul]
  map_mul' x y := by
    ext n
    simp only [HahnSeries.coeff_mul, map_sum, map_mul, Finset.sum_mul]
    refine Finset.sum_congr (Finset.ext fun ij ↦ ?_) fun ij hij ↦ ?_
    · simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq, mul_eq_zero,
        map_eq_zero, Units.ne_zero, or_false]
    · rw [← (Finset.mem_antidiagonal.1 hij).2.2, zpow_add, Units.val_mul]
      ring

@[simp]
theorem coeff_twist (σ : R →+* S) (a : Sˣ) (x : LaurentSeries R) (n : ℤ) :
    (twist σ a x).coeff n = σ (x.coeff n) * ((a ^ n : Sˣ) : S) :=
  rfl

theorem twist_id : twist (RingHom.id R) 1 = RingHom.id (LaurentSeries R) := by
  ext x n
  simp

theorem twist_comp (σ : S →+* T) (a : Tˣ) (τ : R →+* S) (b : Sˣ) :
    (twist σ a).comp (twist τ b) = twist (σ.comp τ) (Units.map σ b * a) := by
  ext x n
  simp only [RingHom.comp_apply, coeff_twist, map_mul, mul_zpow, Units.val_mul, mul_assoc,
    ← map_zpow, Units.coe_map, MonoidHom.coe_coe]

theorem twist_single (σ : R →+* S) (a : Sˣ) (n : ℤ) (r : R) :
    twist σ a (HahnSeries.single n r) = HahnSeries.single n (σ r * ((a ^ n : Sˣ) : S)) := by
  ext m
  by_cases hm : m = n
  · simp [hm]
  · simp [HahnSeries.coeff_single_of_ne hm]

theorem twist_C (σ : R →+* S) (a : Sˣ) (r : R) : twist σ a (HahnSeries.C r) = HahnSeries.C (σ r) := by
  rw [HahnSeries.C_apply, HahnSeries.C_apply, twist_single, zpow_zero, Units.val_one, mul_one]

/-- A series fixed by `t ↦ a t`, `a` not a root of unity, is constant. -/
theorem eq_C_of_twist {a : Rˣ} (ha : ∀ n : ℤ, a ^ n = 1 → n = 0) {x : LaurentSeries R}
    (hx : twist (RingHom.id R) a x = x) : x = HahnSeries.C (x.coeff 0) := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn]
    have h : x.coeff n * ((a ^ n : Rˣ) : R) = x.coeff n :=
      congrArg (fun y : LaurentSeries R ↦ y.coeff n) hx
    by_contra h0
    exact hn (ha n (Units.ext ((mul_eq_left₀ h0).1 h)))

/-- `n ≤ v(x)` for the `t`-adic valuation `v` says that the coefficients below `n` vanish. -/
theorem le_addVal_iff {n : ℤ} {x : LaurentSeries R} :
    (n : WithTop ℤ) ≤ HahnSeries.addVal ℤ R x ↔ ∀ m < n, x.coeff m = 0 := by
  rw [HahnSeries.addVal_apply]
  refine ⟨fun h m hm ↦ HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.2 hm).trans_le h), fun h ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hx : x ≠ 0 := fun h0 ↦ by simp [h0] at hlt
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, WithTop.coe_lt_coe] at hlt
  exact hx (HahnSeries.coeff_order_eq_zero.1 (h _ hlt))

theorem addVal_twist (σ : R →+* S) (a : Sˣ) (x : LaurentSeries R) :
    HahnSeries.addVal ℤ S (twist σ a x) = HahnSeries.addVal ℤ R x := by
  refine WithTop.eq_of_forall_coe_le_iff fun n ↦ ?_
  simp only [le_addVal_iff, coeff_twist, mul_eq_zero, map_eq_zero, Units.ne_zero, or_false]

/-- `R((t))` is complete for the `t`-adic valuation. -/
theorem exists_sum (a : ℕ → LaurentSeries R)
    (ha : ∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤ HahnSeries.addVal ℤ R (a n)) :
    ∃ x, ∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤
      HahnSeries.addVal ℤ R (x - ∑ i ∈ Finset.range n, a i) := by
  simp only [le_addVal_iff] at ha ⊢
  have hb : BddBelow (Function.support
      fun m : ℤ ↦ ∑ i ∈ Finset.range (m.toNat + 1), (a i).coeff m) := by
    refine ⟨0, fun m hm ↦ not_lt.1 fun hlt ↦ ?_⟩
    rw [Function.mem_support] at hm
    exact hm (Finset.sum_eq_zero fun i _ ↦ ha i m (by omega))
  refine ⟨HahnSeries.ofSuppBddBelow _ hb, fun n m hm ↦ ?_⟩
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_ofSuppBddBelow, sub_eq_zero]
  rcases lt_or_ge m 0 with h0 | h0
  · rw [Finset.sum_eq_zero fun i _ ↦ ha i m (by omega),
      Finset.sum_eq_zero fun i _ ↦ ha i m (by omega)]
  · refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi ↦ ha i m ?_
    rw [Finset.mem_range, not_lt] at hi
    omega

end Twist

section Affine

variable {F : Type*} [Field F]

/-- The substitution `s ↦ (s + c) / a` of `F[s]`. -/
def polynomialAffine (a : Fˣ) (c : F) : F[X] →ₐ[F] F[X] :=
  aeval (C ((a⁻¹ : Fˣ) : F) * (X + C c))

theorem polynomialAffine_comp (a b : Fˣ) (c d : F) :
    (polynomialAffine a c).comp (polynomialAffine b d) = polynomialAffine (a * b) (c + a * d) := by
  refine Polynomial.algHom_ext ?_
  simp only [polynomialAffine, AlgHom.comp_apply, aeval_X, map_mul, map_add, aeval_C,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_inv_rev,
    Units.val_mul]
  have h : C ((a⁻¹ : Fˣ) : F) * C (a : F) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
  linear_combination (-C ((b⁻¹ : Fˣ) : F) * C d) * h

theorem polynomialAffine_one_zero : polynomialAffine (1 : Fˣ) 0 = AlgHom.id F F[X] :=
  Polynomial.algHom_ext (by simp [polynomialAffine])

theorem polynomialAffine_injective (a : Fˣ) (c : F) :
    Function.Injective (polynomialAffine a c) := by
  refine Function.LeftInverse.injective (g := polynomialAffine a⁻¹ (-((a⁻¹ : Fˣ) : F) * c))
    fun f ↦ ?_
  rw [← AlgHom.comp_apply, polynomialAffine_comp, inv_mul_cancel, neg_mul, neg_add_cancel,
    polynomialAffine_one_zero, AlgHom.id_apply]

/-- The substitution `s ↦ (s + c) / a` of `F(s)`. -/
def affine (a : Fˣ) (c : F) : RatFunc F →ₐ[F] RatFunc F :=
  RatFunc.mapAlgHom (polynomialAffine a c)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (polynomialAffine_injective a c))

theorem affine_algebraMap (a : Fˣ) (c : F) (f : F[X]) :
    affine a c (algebraMap F[X] (RatFunc F) f) =
      algebraMap F[X] (RatFunc F) (polynomialAffine a c f) := by
  have h := RatFunc.map_apply_div (polynomialAffine a c)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (polynomialAffine_injective a c)) f 1
  rw [map_one, map_one, div_one, map_one, div_one] at h
  exact h

theorem algHom_ext {A : Type*} [Field A] [Algebra F A] {f g : RatFunc F →ₐ[F] A}
    (h : ∀ x : F[X], f (algebraMap F[X] (RatFunc F) x) = g (algebraMap F[X] (RatFunc F) x)) :
    f = g := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := F[X]) x
  rw [map_div₀, map_div₀, h, h]

theorem affine_comp (a b : Fˣ) (c d : F) :
    (affine a c).comp (affine b d) = affine (a * b) (c + a * d) :=
  algHom_ext fun x ↦ by
    rw [AlgHom.comp_apply, affine_algebraMap, affine_algebraMap, affine_algebraMap,
      ← polynomialAffine_comp, AlgHom.comp_apply]

theorem affine_one_zero : affine (1 : Fˣ) 0 = AlgHom.id F (RatFunc F) :=
  algHom_ext fun x ↦ by
    rw [affine_algebraMap, polynomialAffine_one_zero, AlgHom.id_apply, AlgHom.id_apply]

theorem affine_X (a : Fˣ) (c : F) :
    affine a c RatFunc.X * algebraMap F (RatFunc F) a = RatFunc.X + algebraMap F (RatFunc F) c := by
  have h : polynomialAffine a c X * C (a : F) = X + C c := by
    have h1 : C ((a⁻¹ : Fˣ) : F) * C (a : F) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
    rw [polynomialAffine, aeval_X]
    linear_combination (X + C c) * h1
  have h' := congrArg (algebraMap F[X] (RatFunc F)) h
  rwa [map_mul, map_add, ← affine_algebraMap, RatFunc.algebraMap_X, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h'

/-- `s t ∈ F(s)((t))` is transcendental over `F((t))`. -/
theorem eq_zero_of_sum_mul_single (b : ℕ → LaurentSeries F) (N : ℕ)
    (h : ∑ i ∈ Finset.range N, twist (algebraMap F (RatFunc F)) 1 (b i) *
      (HahnSeries.single (1 : ℤ) RatFunc.X : LaurentSeries (RatFunc F)) ^ i = 0) {i : ℕ}
    (hi : i < N) : b i = 0 := by
  refine HahnSeries.ext (funext fun m ↦ ?_)
  have hm := congrArg (fun y : LaurentSeries (RatFunc F) ↦ y.coeff (m + i)) h
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hm
  have hterm : ∀ j : ℕ, (twist (algebraMap F (RatFunc F)) 1 (b j) *
      (HahnSeries.single (1 : ℤ) RatFunc.X : LaurentSeries (RatFunc F)) ^ j).coeff (m + i) =
      algebraMap F[X] (RatFunc F) (monomial j ((b j).coeff (m + i - j))) := fun j ↦ by
    rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one]
    have h1 := HahnSeries.coeff_mul_single_add (r := RatFunc.X ^ j)
      (x := twist (algebraMap F (RatFunc F)) 1 (b j)) (a := m + i - j) (b := (j : ℤ))
    rw [sub_add_cancel] at h1
    rw [h1, coeff_twist, one_zpow, Units.val_one, mul_one, ← C_mul_X_pow_eq_monomial, map_mul,
      map_pow, RatFunc.algebraMap_X, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  simp only [hterm, ← map_sum] at hm
  have h2 := congrArg (Polynomial.coeff · i)
    (IsFractionRing.injective F[X] (RatFunc F) (hm.trans (map_zero _).symm))
  simpa [finsetSum_coeff, coeff_monomial, hi] using h2

/-- A rational function in characteristic `0` that is invariant under `s ↦ s + n` for all
`n ∈ ℕ` is constant. -/
theorem exists_eq_algebraMap_of_affine [CharZero F] (f : RatFunc F)
    (hf : ∀ n : ℕ, affine 1 (n : F) f = f) : ∃ c : F, f = algebraMap F (RatFunc F) c := by
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := F[X]) f
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have hne : ∀ {q : F[X]}, q ≠ 0 → algebraMap F[X] (RatFunc F) q ≠ 0 := fun hq ↦
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).2 hq
  obtain ⟨s, hs⟩ : ∃ s : F, Q.eval s ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ0 (Polynomial.funext fun x ↦ by rw [h x, eval_zero])
  have key : ∀ n : ℕ, P.eval (s + n) * Q.eval s = P.eval s * Q.eval (s + n) := fun n ↦ by
    have h := hf n
    rw [map_div₀, affine_algebraMap, affine_algebraMap, div_eq_div_iff
      (hne ((map_ne_zero_iff _ (polynomialAffine_injective 1 (n : F))).2 hQ0)) (hne hQ0),
      ← map_mul, ← map_mul] at h
    have h' := congrArg (Polynomial.eval s) (IsFractionRing.injective F[X] (RatFunc F) h)
    simpa [polynomialAffine, ← comp_eq_aeval, eval_comp] using h'
  have hPQ : C (Q.eval s) * P = C (P.eval s) * Q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_
      (Set.infinite_range_of_injective (f := fun n : ℕ ↦ s + (n : F))
        fun m n h ↦ Nat.cast_injective (add_left_cancel h)))
    rintro _ ⟨n, rfl⟩
    change eval (s + (n : F)) (C (eval s Q) * P) = eval (s + (n : F)) (C (eval s P) * Q)
    rw [eval_mul, eval_mul, eval_C, eval_C, mul_comm, key n]
  refine ⟨P.eval s / Q.eval s, ?_⟩
  rw [div_eq_iff (hne hQ0), map_div₀]
  have hPQ' := congrArg (algebraMap F[X] (RatFunc F)) hPQ
  rw [map_mul, map_mul, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply] at hPQ'
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero _).2 hs), mul_comm, hPQ']

/-- A series over `F(s)` fixed by the `s ↦ s + n`, `n ∈ ℕ`, and by `s ↦ s / a`, `t ↦ a t`, for an
`a ∈ F` that is not a root of unity, is a constant of `F`. -/
theorem exists_eq_C_of_affine [CharZero F] {a : Fˣ} (ha : ∀ n : ℤ, a ^ n = 1 → n = 0)
    {x : LaurentSeries (RatFunc F)}
    (h₁ : ∀ n : ℕ, twist (affine 1 (n : F) : RatFunc F →+* RatFunc F) 1 x = x)
    (h₂ : twist (affine a 0 : RatFunc F →+* RatFunc F)
      (Units.map (algebraMap F (RatFunc F)).toMonoidHom a) x = x) :
    ∃ c : F, x = HahnSeries.C (algebraMap F (RatFunc F) c) := by
  have key : ∀ m : ℤ, ∃ c : F, x.coeff m = algebraMap F (RatFunc F) c := fun m ↦
    exists_eq_algebraMap_of_affine _ fun n ↦ by
      have h := congrArg (fun y : LaurentSeries (RatFunc F) ↦ y.coeff m) (h₁ n)
      simpa using h
  choose c hc using key
  refine ⟨c 0, HahnSeries.ext (funext fun m ↦ ?_)⟩
  by_cases hm : m = 0
  · simp [hm, hc]
  · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hm, hc]
    have h : algebraMap F (RatFunc F) (c m * ((a ^ m : Fˣ) : F)) =
        algebraMap F (RatFunc F) (c m) := by
      have h : affine a 0 (x.coeff m) * (((Units.map (algebraMap F (RatFunc F)).toMonoidHom a) ^ m :
          (RatFunc F)ˣ) : RatFunc F) = x.coeff m :=
        congrArg (fun y : LaurentSeries (RatFunc F) ↦ y.coeff m) h₂
      rwa [hc, AlgHom.commutes, ← map_zpow, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_coe, ← map_mul] at h
    by_contra h0
    refine hm (ha m (Units.ext ((mul_eq_left₀ fun h1 ↦ h0 (by rw [h1, map_zero])).1
      ((algebraMap F (RatFunc F)).injective h))))

end Affine

end ComplementaryLemmas.LaurentTwist
