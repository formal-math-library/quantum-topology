/-
The crystal lattice `L(∞)` and the crystal basis `B(∞)`: monomials, weights, coefficients.
-/
import Canon.Crystal.Lattice
import Canon.Crystal.KashiwaraOperator
import Canon.Lemmas.Crystal.MonomialSpan
import Canon.Lemmas.Crystal.KashiwaraOperator
import Canon.Lemmas.QuantumGroup.LusztigSerre

/-!
# Working rules for `L(∞)` and `B(∞)`

The lattice `L(∞)` is `Crystal.monomialSpan (kashiwaraF C) 1` and the set `B(∞)` is
`Crystal.monomialResidues (kashiwaraF C) 1`; the lemmas are stated in this form.  The lattice
contains the monomials `f̃_{i₁} ⋯ f̃_{iᵣ} 1`, which are homogeneous, and is stable under the
operators `f̃_i`.  The functionals `x ↦ (1, x)` and `x ↦ (1, ẽ_i^n x)` take the values `0` and
`1` on the monomials, so they map `L(∞)` into `A₀`; they show that `q⁻¹` is not in `L(∞)` and
that the divided powers `θ_i^(n)` are not in `q L(∞)`, so that their classes belong to `B(∞)`.
In type `A₂` the monomials `f̃_0 f̃_1 f̃_0 1` and `f̃_1 f̃_0 f̃_0 1` differ by
`q (1 - q) f̃_0 f̃_0 f̃_1 1`, so they have the same class modulo `q L(∞)`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I)

/-- The monomial `f̃_{i₁} ⋯ f̃_{iᵣ} 1` is homogeneous of weight `i₁ + ⋯ + iᵣ`. -/
theorem kashiwaraF_monomial_mem_weightSpace (l : List I) :
    (l.map (kashiwaraF C)).prod 1 ∈ weightSpace C (LusztigFree.weight l) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, Module.End.one_apply, LusztigFree.weight_nil]
    exact one_mem_weightSpace C
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, LusztigFree.weight_cons, add_comm]
    exact kashiwaraF_mem_weightSpace C i ih

/-- The divided power `θ_i^(n)` is the monomial `f̃_i^n 1`. -/
theorem kashiwaraF_monomial_replicate (i : I) (n : ℕ) :
    ((List.replicate n i).map (kashiwaraF C)).prod 1 =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n := by
  rw [List.map_replicate, List.prod_replicate, kashiwaraF_pow_one]

/-- The divided powers `θ_i^(n)` lie in `L(∞)`. -/
theorem dividedPower_theta_mem_monomialSpan (i : I) (n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n ∈
      Crystal.monomialSpan (kashiwaraF C) 1 := by
  rw [← kashiwaraF_monomial_replicate]
  exact Crystal.monomial_mem_monomialSpan (kashiwaraF C) 1 _

/-- On the monomials the functional `x ↦ (1, x)` is `1` on the empty monomial `1` and `0` on the
others. -/
theorem form_one_kashiwaraF_monomial (l : List I) [Decidable (l = [])] :
    form C 1 ((l.map (kashiwaraF C)).prod 1) = if l = [] then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [List.map_nil, List.prod_nil, Module.End.one_apply, form_one_one]
  · refine form_one_eq_zero_of_mem_weightSpace C ?_ (kashiwaraF_monomial_mem_weightSpace C l)
    intro h0
    cases l with
    | nil => exact h rfl
    | cons j w =>
      rw [LusztigFree.weight_cons] at h0
      have h1 := DFunLike.congr_fun h0 j
      simp at h1

/-- The functional `x ↦ (1, x)` maps `L(∞)` into `A₀`. -/
theorem form_one_mem_regularAtZero {x : LusztigAlgebraB C}
    (hx : x ∈ Crystal.monomialSpan (kashiwaraF C) 1) : form C 1 x ∈ Crystal.regularAtZero := by
  classical
  refine Submodule.span_induction (p := fun x _ => form C 1 x ∈ Crystal.regularAtZero)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l, rfl⟩
    rw [form_one_kashiwaraF_monomial]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [LinearMap.map_smul_of_tower, Subalgebra.smul_def, smul_eq_mul]
    exact mul_mem a.2 hb

/-- On the monomials the functional `x ↦ (1, ẽ_i^n x)` is `1` on `f̃_i^n 1 = θ_i^(n)` and `0` on
the others. -/
theorem form_one_kashiwaraE_pow_kashiwaraF_monomial (i : I) (n : ℕ) (l : List I)
    [Decidable (l = List.replicate n i)] :
    form C 1 ((kashiwaraE C i ^ n) ((l.map (kashiwaraF C)).prod 1)) =
      if l = List.replicate n i then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [List.map_replicate, List.prod_replicate, kashiwaraE_pow_kashiwaraF_pow_apply,
      form_one_one]
  · exact form_one_kashiwaraE_pow_eq_zero C i n
      (fun h0 => h (LusztigFree.eq_replicate_of_weight_eq_single h0))
      (kashiwaraF_monomial_mem_weightSpace C l)

/-- The functional `x ↦ (1, ẽ_i^n x)` maps `L(∞)` into `A₀`. -/
theorem form_one_kashiwaraE_pow_mem_regularAtZero (i : I) (n : ℕ) {x : LusztigAlgebraB C}
    (hx : x ∈ Crystal.monomialSpan (kashiwaraF C) 1) :
    form C 1 ((kashiwaraE C i ^ n) x) ∈ Crystal.regularAtZero := by
  classical
  refine Submodule.span_induction
    (p := fun x _ => form C 1 ((kashiwaraE C i ^ n) x) ∈ Crystal.regularAtZero) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l, rfl⟩
    rw [form_one_kashiwaraE_pow_kashiwaraF_monomial]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [map_zero, map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add, map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Subalgebra.smul_def,
      smul_eq_mul]
    exact mul_mem a.2 hb

/-- The functional `x ↦ (1, ẽ_i^n x)` takes the value `1` on `θ_i^(n)`. -/
theorem form_one_kashiwaraE_pow_dividedPower (i : I) (n : ℕ) :
    form C 1 ((kashiwaraE C i ^ n)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n)) =
      1 := by
  rw [← kashiwaraF_pow_one, kashiwaraE_pow_kashiwaraF_pow_apply, form_one_one]

/-- `q⁻¹ · 1` does not lie in `L(∞)`. -/
theorem inv_X_smul_one_not_mem_monomialSpan :
    (RatFunc.X : RatFunc ℚ)⁻¹ • (1 : LusztigAlgebraB C) ∉ Crystal.monomialSpan (kashiwaraF C) 1 := by
  intro h
  have h1 := form_one_mem_regularAtZero C h
  rw [map_smul, form_one_one, smul_eq_mul, mul_one] at h1
  exact Crystal.inv_X_not_mem_regularAtZero h1

/-- The square `θ_i²` does not lie in `L(∞)`: it is `[2]_(q_i) θ_i^(2)`, and
`[2]_(q_i) = q_i + q_i⁻¹` has a pole at `q = 0`. -/
theorem theta_sq_not_mem_monomialSpan (i : I) :
    theta C i ^ 2 ∉ Crystal.monomialSpan (kashiwaraF C) 1 := by
  intro h
  have h1 := form_one_kashiwaraE_pow_mem_regularAtZero C i 2 h
  rw [theta_pow_eq_smul_dividedPower, map_smul, map_smul, form_one_kashiwaraE_pow_dividedPower,
    smul_eq_mul, mul_one, qFactorial_two, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    Units.val_mk0] at h1
  exact Crystal.X_pow_add_inv_not_mem_regularAtZero (C.d_pos i) h1

/-- If `x` lies in `q L(∞)`, then `(1, ẽ_i^n x)` is `q` times an element of `A₀`. -/
theorem form_one_kashiwaraE_pow_of_mem_smul (i : I) (n : ℕ) {x : LusztigAlgebraB C}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • Crystal.monomialSpan (kashiwaraF C) 1) :
    ∃ y ∈ Crystal.regularAtZero, form C 1 ((kashiwaraE C i ^ n) x) = RatFunc.X * y := by
  obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact ⟨_, form_one_kashiwaraE_pow_mem_regularAtZero C i n hz, by
    rw [map_smul, map_smul, smul_eq_mul]⟩

/-- If `x` lies in `q L(∞)`, then `(1, x)` is `q` times an element of `A₀`. -/
theorem form_one_of_mem_smul {x : LusztigAlgebraB C}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • Crystal.monomialSpan (kashiwaraF C) 1) :
    ∃ y ∈ Crystal.regularAtZero, form C 1 x = RatFunc.X * y := by
  obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact ⟨_, form_one_mem_regularAtZero C hz, by rw [map_smul, smul_eq_mul]⟩

/-- The divided powers `θ_i^(n)` do not lie in `q L(∞)`. -/
theorem dividedPower_theta_not_mem_smul_monomialSpan (i : I) (n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n ∉
      (RatFunc.X : RatFunc ℚ) • Crystal.monomialSpan (kashiwaraF C) 1 := by
  intro h
  obtain ⟨y, hy, hxy⟩ := form_one_kashiwaraE_pow_of_mem_smul C i n h
  rw [form_one_kashiwaraE_pow_dividedPower] at hxy
  have h1 : algebraMap ℚ (RatFunc ℚ) 1 = RatFunc.X * y := by rw [map_one, hxy]
  exact one_ne_zero (Crystal.rat_eq_zero_of_eq_X_mul hy h1)

/-- The class of the divided power `θ_i^(n)` belongs to `B(∞)`. -/
theorem mk_dividedPower_theta_mem_monomialResidues (i : I) (n : ℕ) :
    (Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n) :
      LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • Crystal.monomialSpan (kashiwaraF C) 1) ∈
      Crystal.monomialResidues (kashiwaraF C) 1 := by
  refine ⟨fun h0 => ?_, List.replicate n i, ?_⟩
  · exact dividedPower_theta_not_mem_smul_monomialSpan C i n
      ((Submodule.Quotient.mk_eq_zero _).mp h0)
  · exact congrArg _ (kashiwaraF_monomial_replicate C i n).symm

/-- `1` does not lie in `q L(∞)`. -/
theorem one_not_mem_smul_monomialSpan :
    (1 : LusztigAlgebraB C) ∉ (RatFunc.X : RatFunc ℚ) • Crystal.monomialSpan (kashiwaraF C) 1 := by
  intro h
  obtain ⟨y, hy, hxy⟩ := form_one_of_mem_smul C h
  rw [form_one_one] at hxy
  have h1 : algebraMap ℚ (RatFunc ℚ) 1 = RatFunc.X * y := by rw [map_one, hxy]
  exact one_ne_zero (Crystal.rat_eq_zero_of_eq_X_mul hy h1)

/-- The class of `1` belongs to `B(∞)`. -/
theorem mk_one_mem_monomialResidues :
    (Submodule.Quotient.mk (1 : LusztigAlgebraB C) :
      LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • Crystal.monomialSpan (kashiwaraF C) 1) ∈
      Crystal.monomialResidues (kashiwaraF C) 1 :=
  ⟨fun h0 => one_not_mem_smul_monomialSpan C ((Submodule.Quotient.mk_eq_zero _).mp h0), [], rfl⟩

/-- The class of `2 · 1` does not belong to `B(∞)`: the set `B(∞)` is not closed under scalar
multiples. -/
theorem mk_two_smul_one_not_mem_monomialResidues :
    (Submodule.Quotient.mk ((2 : RatFunc ℚ) • (1 : LusztigAlgebraB C)) :
      LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • Crystal.monomialSpan (kashiwaraF C) 1) ∉
      Crystal.monomialResidues (kashiwaraF C) 1 := by
  classical
  rintro ⟨-, l, hl⟩
  have hl' : (2 : RatFunc ℚ) • (1 : LusztigAlgebraB C) - (l.map (kashiwaraF C)).prod 1 ∈
      (RatFunc.X : RatFunc ℚ) • Crystal.monomialSpan (kashiwaraF C) 1 :=
    (Submodule.Quotient.eq _).mp hl
  obtain ⟨y, hy, hxy⟩ := form_one_of_mem_smul C hl'
  rw [map_sub, map_smul, form_one_one, form_one_kashiwaraF_monomial, smul_eq_mul, mul_one] at hxy
  split_ifs at hxy with h
  · have h1 : algebraMap ℚ (RatFunc ℚ) 1 = RatFunc.X * y := by
      rw [map_one, ← hxy]
      norm_num
    exact one_ne_zero (Crystal.rat_eq_zero_of_eq_X_mul hy h1)
  · have h1 : algebraMap ℚ (RatFunc ℚ) 2 = RatFunc.X * y := by
      rw [← hxy, sub_zero, map_ofNat]
    exact two_ne_zero (Crystal.rat_eq_zero_of_eq_X_mul hy h1)

/-- The classes of the divided powers `θ_i^(m)` and `θ_i^(n)` in `B(∞)` differ for `m ≠ n`. -/
theorem mk_dividedPower_theta_ne (i : I) {m n : ℕ} (h : m ≠ n) :
    (Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) m) :
      LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • Crystal.monomialSpan (kashiwaraF C) 1) ≠
      Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          n) := by
  classical
  intro h0
  rw [Submodule.Quotient.eq] at h0
  obtain ⟨y, hy, hxy⟩ := form_one_kashiwaraE_pow_of_mem_smul C i m h0
  have h2 : form C 1 ((kashiwaraE C i ^ m)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n)) =
      0 := by
    rw [← kashiwaraF_monomial_replicate, form_one_kashiwaraE_pow_kashiwaraF_monomial, if_neg]
    intro h3
    exact h (by simpa using (congrArg List.length h3).symm)
  rw [map_sub, map_sub, form_one_kashiwaraE_pow_dividedPower, h2, sub_zero] at hxy
  have h1 : algebraMap ℚ (RatFunc ℚ) 1 = RatFunc.X * y := by rw [map_one, hxy]
  exact one_ne_zero (Crystal.rat_eq_zero_of_eq_X_mul hy h1)

/-- The quantum Serre relation of type `A₂` in divided powers:
`θ_0 θ_1 θ_0 = θ_0^(2) θ_1 + θ_1 θ_0^(2)`. -/
theorem typeA_two_theta_mul_theta_mul_theta :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 0) 2 * theta (CartanDatum.typeA 2) 1 +
        theta (CartanDatum.typeA 2) 1 *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (theta (CartanDatum.typeA 2) 0) 2 := by
  have h := qSerre_theta (CartanDatum.typeA 2) (i := 0) (j := 1) (by decide)
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  have hs : (CartanDatum.typeA 2).serreExp 0 1 = 2 := by decide
  rw [hd, pow_one, hs] at h
  unfold qSerre at h
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, qBinomial_zero_right,
    qBinomial_one_right, qBinomial_self] at h
  simp only [pow_zero, pow_one, one_mul, mul_one, Nat.sub_zero, Nat.sub_self,
    show (2 : ℕ) - 1 = 1 from rfl, neg_one_sq, neg_mul, one_smul, neg_smul] at h
  rw [Nat.cast_ofNat, qInt_two] at h
  have hc : ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) : RatFunc ℚ) +
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠
      0 := by
    have h1 := X_pow_add_inv_ne_zero 1
    rwa [pow_one] at h1
  have h' : (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) : RatFunc ℚ) +
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0) =
      theta (CartanDatum.typeA 2) 0 ^ 2 * theta (CartanDatum.typeA 2) 1 +
        theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 ^ 2 := by
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel
  rw [dividedPower_two, smul_mul_assoc, mul_smul_comm, ← smul_add, ← h', smul_smul,
    inv_mul_cancel₀ hc, one_smul]

/-- In type `A₂`: `f̃_0 f̃_1 f̃_0 1 - f̃_1 f̃_0 f̃_0 1 = (q - q²) f̃_0 f̃_0 f̃_1 1`. -/
theorem typeA_two_kashiwaraF_monomial_sub :
    kashiwaraF (CartanDatum.typeA 2) 0
          (kashiwaraF (CartanDatum.typeA 2) 1 (kashiwaraF (CartanDatum.typeA 2) 0 1)) -
        kashiwaraF (CartanDatum.typeA 2) 1
          (kashiwaraF (CartanDatum.typeA 2) 0 (kashiwaraF (CartanDatum.typeA 2) 0 1)) =
      ((RatFunc.X : RatFunc ℚ) - RatFunc.X ^ 2) •
        kashiwaraF (CartanDatum.typeA 2) 0
          (kashiwaraF (CartanDatum.typeA 2) 0 (kashiwaraF (CartanDatum.typeA 2) 1 1)) := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have h10 : (0 : Fin 2) ≠ 1 := by decide
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  have m3 : kashiwaraF (CartanDatum.typeA 2) 0
      (kashiwaraF (CartanDatum.typeA 2) 0 (kashiwaraF (CartanDatum.typeA 2) 1 1)) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (theta (CartanDatum.typeA 2) 0) 2 * theta (CartanDatum.typeA 2) 1 := by
    have h := kashiwaraF_dividedPower_mul (CartanDatum.typeA 2) 0 1
      (der_theta_of_ne (CartanDatum.typeA 2) h01)
    rw [hd, pow_one, dividedPower_one] at h
    rw [kashiwaraF_kashiwaraF_one_of_ne (CartanDatum.typeA 2) h01, h]
  have m2 : kashiwaraF (CartanDatum.typeA 2) 1
      (kashiwaraF (CartanDatum.typeA 2) 0 (kashiwaraF (CartanDatum.typeA 2) 0 1)) =
      theta (CartanDatum.typeA 2) 1 *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 0) 2 := by
    have h := kashiwaraF_pow_one (CartanDatum.typeA 2) 0 2
    rw [hd, pow_one, pow_two, Module.End.mul_apply] at h
    rw [h]
    exact kashiwaraF_apply_of_der_eq_zero (CartanDatum.typeA 2) 1
      (der_eq_zero_of_mem_weightSpace (CartanDatum.typeA 2) 1
        (dividedPower_theta_mem_weightSpace (CartanDatum.typeA 2) _ 0 2)
        (by rw [Finsupp.single_apply, if_neg h10]))
  have m1 := kashiwaraF_theta_mul_theta_of_ne' (CartanDatum.typeA 2) h01
  rw [typeA_two_pairing_zero_one, neg_neg, zpow_one, hd, pow_one] at m1
  have hsq : theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 0 =
      ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 0) 2 := by
    have hc := X_pow_add_inv_ne_zero 1
    rw [pow_one] at hc
    rw [dividedPower_two, Units.val_inv_eq_inv_val, Units.val_mk0, smul_smul, mul_inv_cancel₀ hc,
      one_smul, sq]
  have hX : (RatFunc.X : RatFunc ℚ) * (RatFunc.X + RatFunc.X⁻¹) = RatFunc.X ^ 2 + 1 := by
    rw [mul_add, mul_inv_cancel₀ RatFunc.X_ne_zero, sq]
  rw [kashiwaraF_kashiwaraF_one_of_ne (CartanDatum.typeA 2) h10, m1, m2, m3, mul_sub,
    mul_smul_comm, ← mul_assoc, ← mul_assoc, typeA_two_theta_mul_theta_mul_theta, hsq,
    smul_mul_assoc, smul_smul, hX, sub_smul, add_smul, one_smul]
  abel

/-- In type `A₂` the monomials `f̃_0 f̃_1 f̃_0 1` and `f̃_1 f̃_0 f̃_0 1` are different elements
of `f`. -/
theorem typeA_two_kashiwaraF_monomial_ne :
    kashiwaraF (CartanDatum.typeA 2) 0
        (kashiwaraF (CartanDatum.typeA 2) 1 (kashiwaraF (CartanDatum.typeA 2) 0 1)) ≠
      kashiwaraF (CartanDatum.typeA 2) 1
        (kashiwaraF (CartanDatum.typeA 2) 0 (kashiwaraF (CartanDatum.typeA 2) 0 1)) := by
  intro h
  have h1 := typeA_two_kashiwaraF_monomial_sub
  rw [h, sub_self] at h1
  rcases smul_eq_zero.mp h1.symm with h2 | h2
  · have h3 : (RatFunc.X : RatFunc ℚ) * (1 - RatFunc.X) = 0 := by rw [← h2]; ring
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact RatFunc.X_ne_zero h4
    · exact X_zpow_ne_one (n := 1) one_ne_zero (by rw [zpow_one]; exact (sub_eq_zero.mp h4).symm)
  · have h3 := kashiwaraF_injective (CartanDatum.typeA 2) 0 (h2.trans (map_zero _).symm)
    have h4 := kashiwaraF_injective (CartanDatum.typeA 2) 0 (h3.trans (map_zero _).symm)
    have h5 := kashiwaraF_injective (CartanDatum.typeA 2) 1 (h4.trans (map_zero _).symm)
    exact one_ne_zero h5

/-- In type `A₂` the monomials `f̃_0 f̃_1 f̃_0 1` and `f̃_1 f̃_0 f̃_0 1` have the same class
modulo `q L(∞)`: their difference is `q (1 - q) f̃_0 f̃_0 f̃_1 1`. -/
theorem typeA_two_mk_kashiwaraF_monomial_eq :
    (Submodule.Quotient.mk (kashiwaraF (CartanDatum.typeA 2) 0
        (kashiwaraF (CartanDatum.typeA 2) 1 (kashiwaraF (CartanDatum.typeA 2) 0 1))) :
      LusztigAlgebraB (CartanDatum.typeA 2) ⧸ (RatFunc.X : RatFunc ℚ) •
        Crystal.monomialSpan (kashiwaraF (CartanDatum.typeA 2)) 1) =
      Submodule.Quotient.mk (kashiwaraF (CartanDatum.typeA 2) 1
        (kashiwaraF (CartanDatum.typeA 2) 0 (kashiwaraF (CartanDatum.typeA 2) 0 1))) := by
  rw [Submodule.Quotient.eq, typeA_two_kashiwaraF_monomial_sub]
  have h1 : (1 : RatFunc ℚ) - RatFunc.X ∈ Crystal.regularAtZero :=
    sub_mem (one_mem _) Crystal.X_mem_regularAtZero
  have h2 := Crystal.monomial_mem_monomialSpan (kashiwaraF (CartanDatum.typeA 2)) 1 [0, 0, 1]
  have h3 := Submodule.smul_mem _ (⟨_, h1⟩ : Crystal.regularAtZero) h2
  have h4 : ((RatFunc.X : RatFunc ℚ) - RatFunc.X ^ 2) •
      kashiwaraF (CartanDatum.typeA 2) 0
        (kashiwaraF (CartanDatum.typeA 2) 0 (kashiwaraF (CartanDatum.typeA 2) 1 1)) =
      (RatFunc.X : RatFunc ℚ) • ((⟨_, h1⟩ : Crystal.regularAtZero) •
        ([0, 0, 1].map (kashiwaraF (CartanDatum.typeA 2))).prod 1) := by
    rw [Subalgebra.smul_def, smul_smul, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply,
      Module.End.mul_apply]
    congr 1
    ring
  rw [h4]
  exact Submodule.smul_mem_pointwise_smul _ _ _ h3

end LusztigAlgebraB

end QuantumGroup
