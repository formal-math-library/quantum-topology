/-
The crystal lattice `L(λ)` and the crystal basis `B(λ)`: monomials, weights, coefficients.
-/
import Canon.Lemmas.Crystal.RootFormCrystal
import Canon.Lemmas.Crystal.BasisCrystal
import Canon.Lemmas.Crystal.KashiwaraModule
import Canon.Lemmas.Crystal.MonomialSpan
import Canon.Lemmas.QuantumGroup.WeightGrading
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# Working rules for `L(λ)` and `B(λ)`

Let `V(λ) = IntegrableModule.RootForm C n` with `⟨h_i, λ⟩ = n i`. The lattice
`L(λ) = IntegrableModule.RootForm.crystalLattice C n` contains the monomials `f̃_{i₁} ⋯ f̃_{iᵣ} v_λ`, which
are weight vectors, and is stable under the operators `f̃_i`. The coefficient of `v_λ` and the
functionals `x ↦ coefficient of v_λ in ẽ_i^k x` take the values `0` and `1` on the monomials, so
they map `L(λ)` into `A₀`; they show that `q⁻¹ v_λ` is not in `L(λ)` and that the vectors
`θ_i^(k) v_λ`, `k ≤ n i`, are not in `q L(λ)`, so that their classes belong to `B(λ)`. The
monomial `f̃_i^(n i + 1) v_λ` vanishes: the classes of the monomials do take the value `0`.

If `(L(λ), B(λ))` is a crystal basis, then `B(λ)` is a normal highest weight crystal: the upper
normal crystal of `Crystal.IsCrystalBasis.exists_abstractCrystal` is lower normal, because every
element of `B(λ)` killed by `ẽ_i` is the class of a vector of `L(λ)` killed by `E_i`, whose
`i`-string has length `⟨h_i, wt⟩`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The monomials `f̃_{i₁} ⋯ f̃_{iᵣ} v_λ` lie in `L(λ)`. -/
theorem monomial_mem_crystalLattice (l : List I) :
    (l.map (kashiwaraF C n)).prod (vector C n) ∈ crystalLattice C n :=
  Submodule.subset_span ⟨l, rfl⟩

/-- The highest weight vector lies in `L(λ)`. -/
theorem vector_mem_crystalLattice : vector C n ∈ crystalLattice C n := by
  have h := monomial_mem_crystalLattice C n []
  rwa [List.map_nil, List.prod_nil, Module.End.one_apply] at h

/-- `L(λ)` is stable under the operators `f̃_i`. -/
theorem kashiwaraF_mem_crystalLattice (i : I) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ crystalLattice C n) : kashiwaraF C n i x ∈ crystalLattice C n := by
  refine Submodule.span_induction (p := fun x _ => kashiwaraF C n i x ∈ crystalLattice C n)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l, rfl⟩
    have h := monomial_mem_crystalLattice C n (i :: l)
    rwa [List.map_cons, List.prod_cons, Module.End.mul_apply] at h
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hb

/-- `L(λ)` is stable under the powers of the operators `f̃_i`. -/
theorem kashiwaraF_pow_mem_crystalLattice (i : I) (k : ℕ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ crystalLattice C n) : (kashiwaraF C n i ^ k) x ∈ crystalLattice C n := by
  induction k with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact kashiwaraF_mem_crystalLattice C n i ih

/-- The monomial `f̃_{i₁} ⋯ f̃_{iᵣ} v_λ` has weight `λ - (α_{i₁} + ⋯ + α_{iᵣ})`. -/
theorem monomial_mem_weightSpace (l : List I) :
    (l.map (kashiwaraF C n)).prod (vector C n) ∈ weightSpace C n (LusztigFree.weight l) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, Module.End.one_apply, LusztigFree.weight_nil]
    exact vector_mem_weightSpace C n
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, LusztigFree.weight_cons, add_comm]
    exact kashiwaraF_mem_weightSpace C n i ih

/-- The vector `θ_i^(k) v_λ` is the monomial `f̃_i^k v_λ`. -/
theorem monomial_replicate (i : I) (k : ℕ) :
    ((List.replicate k i).map (kashiwaraF C n)).prod (vector C n) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) k • vector C n := by
  rw [List.map_replicate, List.prod_replicate, kashiwaraF_pow_vector]

/-- The vectors `θ_i^(k) v_λ` lie in `L(λ)`. -/
theorem dividedPower_theta_smul_vector_mem_crystalLattice (i : I) (k : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) k • vector C n ∈ crystalLattice C n := by
  rw [← monomial_replicate]
  exact monomial_mem_crystalLattice C n _

/-- On the monomials the coefficient of `v_λ` is `1` on the empty monomial `v_λ` and `0` on the
others. -/
theorem counit_monomial (l : List I) [Decidable (l = [])] :
    counit C n ((l.map (kashiwaraF C n)).prod (vector C n)) = if l = [] then 1 else 0 := by
  cases l with
  | nil => rw [if_pos rfl, List.map_nil, List.prod_nil, Module.End.one_apply, counit_vector]
  | cons i l =>
    rw [if_neg (List.cons_ne_nil i l), List.map_cons, List.prod_cons, Module.End.mul_apply,
      counit_kashiwaraF]

/-- The coefficient of `v_λ` maps `L(λ)` into `A₀`. -/
theorem counit_mem_regularAtZero {x : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n) :
    counit C n x ∈ Crystal.regularAtZero := by
  classical
  refine Submodule.span_induction (p := fun x _ => counit C n x ∈ Crystal.regularAtZero)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l, rfl⟩
    rw [counit_monomial]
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

/-- The scalar `a` is the coefficient of `v_λ` in `a • v_λ`. -/
theorem counit_ratFunc_smul_vector (a : RatFunc ℚ) : counit C n (a • vector C n) = a := by
  rw [map_smul, counit_vector, smul_eq_mul, mul_one]

/-- `a • v_λ` lies in `L(λ)` if and only if `a` is regular at `q = 0`. -/
theorem ratFunc_smul_vector_mem_crystalLattice_iff (a : RatFunc ℚ) :
    a • vector C n ∈ crystalLattice C n ↔ a ∈ Crystal.regularAtZero := by
  constructor
  · intro h
    have h1 := counit_mem_regularAtZero C n h
    rwa [counit_ratFunc_smul_vector] at h1
  · intro h
    exact (crystalLattice C n).smul_mem (⟨a, h⟩ : Crystal.regularAtZero)
      (vector_mem_crystalLattice C n)

/-- `ẽ_i^k` undoes `f̃_i^k` on the highest weight vector, for `k ≤ n i`. -/
theorem kashiwaraE_pow_kashiwaraF_pow_vector (i : I) {k : ℕ} (hk : k ≤ n i) :
    (kashiwaraE C n i ^ k) ((kashiwaraF C n i ^ k) (vector C n)) = vector C n := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, kashiwaraE_kashiwaraF_pow_vector C n i (by omega)]
    exact ih (by omega)

/-- The functional `x ↦ coefficient of v_λ in ẽ_i^k x` kills the vectors of weight `λ - μ` with
`μ ≠ k α_i`. -/
theorem counit_kashiwaraE_pow_eq_zero (i : I) (k : ℕ) {μ : I →₀ ℕ}
    (hμ : μ ≠ Finsupp.single i k) {x : IntegrableModule.RootForm C n} (hx : x ∈ weightSpace C n μ) :
    counit C n ((kashiwaraE C n i ^ k) x) = 0 := by
  induction k generalizing μ x with
  | zero =>
    rw [pow_zero, Module.End.one_apply]
    exact counit_eq_zero_of_mem_weightSpace C n (by simpa using hμ) hx
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    by_cases h0 : μ i = 0
    · rw [kashiwaraE_eq_zero_of_mem_weightSpace C n i hx h0, map_zero, map_zero]
    · have hμ' := Finsupp.sub_add_single_one_cancel h0
      rw [← hμ'] at hx
      refine ih ?_ (kashiwaraE_mem_weightSpace C n i hx)
      intro h
      apply hμ
      rw [← hμ', h, ← Finsupp.single_add]

/-- On the monomials the functional `x ↦ coefficient of v_λ in ẽ_i^k x`, `k ≤ n i`, is `1` on
`f̃_i^k v_λ` and `0` on the others. -/
theorem counit_kashiwaraE_pow_monomial (i : I) {k : ℕ} (hk : k ≤ n i) (l : List I)
    [Decidable (l = List.replicate k i)] :
    counit C n ((kashiwaraE C n i ^ k) ((l.map (kashiwaraF C n)).prod (vector C n))) =
      if l = List.replicate k i then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [List.map_replicate, List.prod_replicate, kashiwaraE_pow_kashiwaraF_pow_vector C n i hk,
      counit_vector]
  · exact counit_kashiwaraE_pow_eq_zero C n i k
      (fun h0 => h (LusztigFree.eq_replicate_of_weight_eq_single h0))
      (monomial_mem_weightSpace C n l)

/-- The functional `x ↦ coefficient of v_λ in ẽ_i^k x` maps `L(λ)` into `A₀`. -/
theorem counit_kashiwaraE_pow_mem_regularAtZero (i : I) (k : ℕ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ crystalLattice C n) :
    counit C n ((kashiwaraE C n i ^ k) x) ∈ Crystal.regularAtZero := by
  classical
  refine Submodule.span_induction
    (p := fun x _ => counit C n ((kashiwaraE C n i ^ k) x) ∈ Crystal.regularAtZero)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l, rfl⟩
    beta_reduce
    by_cases hk : k ≤ n i
    · rw [counit_kashiwaraE_pow_monomial C n i hk]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · by_cases hl : l = List.replicate k i
      · rw [hl, monomial_replicate,
          dividedPower_theta_smul_vector_eq_zero C n i (Nat.lt_of_not_ge hk), map_zero, map_zero]
        exact zero_mem _
      · rw [counit_kashiwaraE_pow_eq_zero C n i k
          (fun h0 => hl (LusztigFree.eq_replicate_of_weight_eq_single h0))
          (monomial_mem_weightSpace C n l)]
        exact zero_mem _
  · rw [map_zero, map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add, map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Subalgebra.smul_def,
      smul_eq_mul]
    exact mul_mem a.2 hb

/-- `q⁻¹ v_λ` does not lie in `L(λ)`. -/
theorem inv_X_smul_vector_not_mem_crystalLattice :
    (RatFunc.X : RatFunc ℚ)⁻¹ • vector C n ∉ crystalLattice C n := by
  intro h
  have h1 := counit_mem_regularAtZero C n h
  rw [map_smul, counit_vector, smul_eq_mul, mul_one] at h1
  exact Crystal.inv_X_not_mem_regularAtZero h1

/-- If `x` lies in `q L(λ)`, then the coefficient of `v_λ` in `ẽ_i^k x` is `q` times an element
of `A₀`. -/
theorem counit_kashiwaraE_pow_of_mem_smul (i : I) (k : ℕ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    ∃ y ∈ Crystal.regularAtZero, counit C n ((kashiwaraE C n i ^ k) x) = RatFunc.X * y := by
  obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact ⟨_, counit_kashiwaraE_pow_mem_regularAtZero C n i k hz, by
    rw [map_smul, map_smul, smul_eq_mul]⟩

/-- If `x` lies in `q L(λ)`, then the coefficient of `v_λ` in `x` is `q` times an element of
`A₀`. -/
theorem counit_of_mem_smul {x : IntegrableModule.RootForm C n}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    ∃ y ∈ Crystal.regularAtZero, counit C n x = RatFunc.X * y := by
  obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact ⟨_, counit_mem_regularAtZero C n hz, by rw [map_smul, smul_eq_mul]⟩

/-- The highest weight vector does not lie in `q L(λ)`. -/
theorem vector_not_mem_smul_crystalLattice :
    vector C n ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  intro h
  obtain ⟨y, hy, hxy⟩ := counit_of_mem_smul C n h
  rw [counit_vector] at hxy
  have h1 : algebraMap ℚ (RatFunc ℚ) 1 = RatFunc.X * y := by rw [map_one, hxy]
  exact one_ne_zero (Crystal.rat_eq_zero_of_eq_X_mul hy h1)

/-- The class of the highest weight vector belongs to `B(λ)`. -/
theorem mk_vector_mem_crystalImage :
    (Submodule.Quotient.mk (vector C n) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n :=
  ⟨fun h0 => vector_not_mem_smul_crystalLattice C n ((Submodule.Quotient.mk_eq_zero _).mp h0),
    [], rfl⟩

/-- The zero class does not belong to `B(λ)`. -/
theorem zero_not_mem_crystalImage :
    (0 : IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∉
      crystalImage C n :=
  fun h => h.1 rfl

/-- The class of `2 v_λ` does not belong to `B(λ)`: the set `B(λ)` is not closed under scalar
multiples. -/
theorem mk_two_smul_vector_not_mem_crystalImage :
    (Submodule.Quotient.mk ((2 : RatFunc ℚ) • vector C n) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∉
      crystalImage C n := by
  classical
  rintro ⟨-, l, hl⟩
  have hl' : (2 : RatFunc ℚ) • vector C n - (l.map (kashiwaraF C n)).prod (vector C n) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := (Submodule.Quotient.eq _).mp hl
  obtain ⟨y, hy, hxy⟩ := counit_of_mem_smul C n hl'
  rw [map_sub, map_smul, counit_vector, counit_monomial, smul_eq_mul, mul_one] at hxy
  split_ifs at hxy with h
  · have h1 : algebraMap ℚ (RatFunc ℚ) 1 = RatFunc.X * y := by
      rw [map_one, ← hxy]
      norm_num
    exact one_ne_zero (Crystal.rat_eq_zero_of_eq_X_mul hy h1)
  · have h1 : algebraMap ℚ (RatFunc ℚ) 2 = RatFunc.X * y := by
      rw [← hxy, sub_zero, map_ofNat]
    exact two_ne_zero (Crystal.rat_eq_zero_of_eq_X_mul hy h1)

/-- The vectors `θ_i^(k) v_λ`, `k ≤ n i`, do not lie in `q L(λ)`. -/
theorem dividedPower_theta_smul_vector_not_mem_smul_crystalLattice (i : I) {k : ℕ}
    (hk : k ≤ n i) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) k • vector C n ∉
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  intro h
  obtain ⟨y, hy, hxy⟩ := counit_kashiwaraE_pow_of_mem_smul C n i k h
  rw [← kashiwaraF_pow_vector, kashiwaraE_pow_kashiwaraF_pow_vector C n i hk,
    counit_vector] at hxy
  have h1 : algebraMap ℚ (RatFunc ℚ) 1 = RatFunc.X * y := by rw [map_one, hxy]
  exact one_ne_zero (Crystal.rat_eq_zero_of_eq_X_mul hy h1)

/-- The class of `θ_i^(k) v_λ` belongs to `B(λ)` for `k ≤ n i`. -/
theorem mk_dividedPower_theta_smul_vector_mem_crystalImage (i : I) {k : ℕ} (hk : k ≤ n i) :
    (Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) k • vector C n) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
      crystalImage C n := by
  refine ⟨fun h0 => ?_, List.replicate k i, ?_⟩
  · exact dividedPower_theta_smul_vector_not_mem_smul_crystalLattice C n i hk
      ((Submodule.Quotient.mk_eq_zero _).mp h0)
  · exact congrArg _ (monomial_replicate C n i k).symm

/-- The classes of `θ_i^(k) v_λ` and `θ_i^(m) v_λ` in `B(λ)` differ for `k ≠ m`, `k ≤ n i`. -/
theorem mk_dividedPower_theta_smul_vector_ne (i : I) {k m : ℕ} (hk : k ≤ n i) (h : k ≠ m) :
    (Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) k • vector C n) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ≠
      Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) m • vector C n) := by
  intro h0
  rw [Submodule.Quotient.eq] at h0
  obtain ⟨y, hy, hxy⟩ := counit_kashiwaraE_pow_of_mem_smul C n i k h0
  have h2 : counit C n ((kashiwaraE C n i ^ k)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) m • vector C n)) = 0 := by
    refine counit_kashiwaraE_pow_eq_zero C n i k (μ := Finsupp.single i m) ?_ ?_
    · intro h3
      have h4 := DFunLike.congr_fun h3 i
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same] at h4
      exact h h4.symm
    · have h5 := dividedPower_theta_smul_mem_weightSpace C n i m (vector_mem_weightSpace C n)
      rwa [zero_add] at h5
  rw [map_sub, map_sub, h2, sub_zero, ← kashiwaraF_pow_vector,
    kashiwaraE_pow_kashiwaraF_pow_vector C n i hk, counit_vector] at hxy
  have h1 : algebraMap ℚ (RatFunc ℚ) 1 = RatFunc.X * y := by rw [map_one, hxy]
  exact one_ne_zero (Crystal.rat_eq_zero_of_eq_X_mul hy h1)

/-- The class of the monomial `f̃_i^(n i + 1) v_λ` is zero: the monomials do take the class
`0`, which `B(λ)` leaves out. -/
theorem mk_kashiwaraF_pow_vector_eq_zero (i : I) :
    (Submodule.Quotient.mk ((kashiwaraF C n i ^ (n i + 1)) (vector C n)) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0 := by
  rw [kashiwaraF_pow_vector_eq_zero, Submodule.Quotient.mk_zero]

/-- Every member of `B(λ)` is the class of an element of `L(λ)` that is a weight vector. -/
theorem exists_mem_weightSpace_of_mem_crystalImage
    {b : IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n}
    (hb : b ∈ crystalImage C n) :
    ∃ ν, ∃ x ∈ crystalLattice C n, x ∈ weightSpace C n ν ∧ Submodule.Quotient.mk x = b := by
  obtain ⟨-, l, rfl⟩ := hb
  exact ⟨_, _, monomial_mem_crystalLattice C n l, monomial_mem_weightSpace C n l, rfl⟩

/-- The members of `B(λ)` span `L(λ) / q L(λ)` over `ℚ`. -/
theorem mk_mem_span_crystalImage {x : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n) :
    (Submodule.Quotient.mk x :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
      Submodule.span ℚ (crystalImage C n) :=
  Crystal.mk_mem_span_monomialResidues (kashiwaraF C n) (vector C n) hx

/-- The square `θ_i ^ 2 v_λ` does not lie in `L(λ)` when `n i ≥ 2`: it is `q_i + q_i⁻¹` times
`θ_i^(2) v_λ`. -/
theorem theta_sq_smul_vector_not_mem_crystalLattice (i : I) (hn : 2 ≤ n i) :
    LusztigAlgebraB.theta C i ^ 2 • vector C n ∉ crystalLattice C n := by
  intro h
  have h1 := counit_kashiwaraE_pow_mem_regularAtZero C n i 2 h
  rw [LusztigAlgebraB.theta_pow_eq_smul_dividedPower, smul_assoc, map_smul, map_smul,
    ← kashiwaraF_pow_vector, kashiwaraE_pow_kashiwaraF_pow_vector C n i hn, counit_vector,
    smul_eq_mul, mul_one, qFactorial_two, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, Units.val_mk0] at h1
  have h2 : (RatFunc.X : RatFunc ℚ) ^ C.d i ∈ Crystal.regularAtZero :=
    pow_mem Crystal.X_mem_regularAtZero _
  have h3 : ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ ∈ Crystal.regularAtZero := by
    have := sub_mem h1 h2
    rwa [add_sub_cancel_left] at this
  have h4 : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ Crystal.regularAtZero := by
    have := mul_mem h3 (pow_mem Crystal.X_mem_regularAtZero (C.d i - 1))
    have e : ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ * RatFunc.X ^ (C.d i - 1) = RatFunc.X⁻¹ := by
      have hd := C.d_pos i
      obtain ⟨r, hr⟩ : ∃ r, C.d i = r + 1 := ⟨C.d i - 1, by omega⟩
      rw [hr, Nat.add_sub_cancel, pow_succ, mul_inv, mul_comm _ (RatFunc.X : RatFunc ℚ)⁻¹,
        mul_assoc, inv_mul_cancel₀ (pow_ne_zero r RatFunc.X_ne_zero), mul_one]
    rwa [e] at this
  exact Crystal.inv_X_not_mem_regularAtZero h4

/-- For `λ = 0` the lattice `L(λ)` is the `A₀`-line through `v_λ`. -/
theorem crystalLattice_eq_of_eq_zero (hn : ∀ i, n i = 0) :
    crystalLattice C n = Submodule.span Crystal.regularAtZero {vector C n} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    beta_reduce
    cases l with
    | nil =>
      rw [List.map_nil, List.prod_nil, Module.End.one_apply]
      exact Submodule.mem_span_singleton_self _
    | cons i l =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
        eq_counit_smul_vector_of_eq_zero C n hn ((l.map (kashiwaraF C n)).prod (vector C n)),
        map_smul, kashiwaraF_vector]
      have h0 : LusztigAlgebraB.theta C i • vector C n = 0 := by
        have h := theta_pow_smul_vector C n i
        rwa [hn i, zero_add, pow_one] at h
      rw [h0, smul_zero]
      exact zero_mem _
  · exact Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (vector_mem_crystalLattice C n))

/-- For `λ = 0` the set `B(λ)` has one member, the class of `v_λ`. -/
theorem crystalImage_eq_of_eq_zero (hn : ∀ i, n i = 0) :
    crystalImage C n = {Submodule.Quotient.mk (vector C n)} := by
  ext b
  constructor
  · rintro ⟨hb, l, rfl⟩
    cases l with
    | nil => rfl
    | cons i l =>
      exfalso
      apply hb
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
        eq_counit_smul_vector_of_eq_zero C n hn ((l.map (kashiwaraF C n)).prod (vector C n)),
        map_smul, kashiwaraF_vector]
      have h0 : LusztigAlgebraB.theta C i • vector C n = 0 := by
        have h := theta_pow_smul_vector C n i
        rwa [hn i, zero_add, pow_one] at h
      rw [h0, smul_zero, Submodule.Quotient.mk_zero]
  · rintro rfl
    exact mk_vector_mem_crystalImage C n

/-- `L(λ)` is the sum of its parts in the weight spaces. -/
theorem crystalLattice_eq_iSup :
    crystalLattice C n = ⨆ ν, crystalLattice C n ⊓
      (weightSpace C n ν).restrictScalars Crystal.regularAtZero := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact Submodule.mem_iSup_of_mem (LusztigFree.weight l)
      ⟨monomial_mem_crystalLattice C n l, monomial_mem_weightSpace C n l⟩
  · exact iSup_le fun ν => inf_le_left

/-- `q L(λ)` is the sum of its parts in the weight spaces. -/
theorem smul_crystalLattice_le_iSup :
    (RatFunc.X : RatFunc ℚ) • crystalLattice C n ≤
      ⨆ ν, (weightSpace C n ν).restrictScalars Crystal.regularAtZero ⊓
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  refine Submodule.span_induction (p := fun z _ => (RatFunc.X : RatFunc ℚ) • z ∈
    ⨆ ν, (weightSpace C n ν).restrictScalars Crystal.regularAtZero ⊓
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨l, rfl⟩
    exact Submodule.mem_iSup_of_mem (LusztigFree.weight l)
      ⟨Submodule.smul_mem _ _ (monomial_mem_weightSpace C n l),
        Submodule.smul_mem_pointwise_smul _ _ _ (monomial_mem_crystalLattice C n l)⟩
  · rw [smul_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [smul_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [smul_comm]
    exact Submodule.smul_mem _ a hb

/-- The weight spaces of `V(λ)` are independent as modules over `A₀`. -/
theorem iSupIndep_weightSpace_restrictScalars :
    iSupIndep fun ν => (weightSpace C n ν).restrictScalars Crystal.regularAtZero := by
  intro μ
  have h := iSupIndep_weightSpace C n μ
  rw [← Submodule.disjoint_restrictScalars_iff (S := Crystal.regularAtZero)] at h
  simpa only [Submodule.restrictScalars_iSup] using h

/-- If two weight vectors of different weights are congruent modulo `q L(λ)`, then both lie in
`q L(λ)`. -/
theorem mem_smul_crystalLattice_of_sub_mem {μ ν : I →₀ ℕ} (h : μ ≠ ν) {x y : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n μ) (hy : y ∈ weightSpace C n ν)
    (hxy : x - y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
  (iSupIndep_weightSpace_restrictScalars C n).mem_of_sub_mem_iSup_inf
    ((RatFunc.X : RatFunc ℚ) • crystalLattice C n) (μ := μ) hx
    (Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem (Ne.symm h) hy))
    (smul_crystalLattice_le_iSup C n hxy)

/-- The weight of a nonzero class modulo `q L(λ)` is well defined: two weight vectors with the
same nonzero class have the same weight. -/
theorem eq_of_mk_eq_of_mem_weightSpace {μ ν : I →₀ ℕ} {x y : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n μ) (hy : y ∈ weightSpace C n ν)
    (hxy : (Submodule.Quotient.mk x :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) =
        Submodule.Quotient.mk y)
    (h0 : (Submodule.Quotient.mk x :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ≠ 0) : μ = ν := by
  by_contra h
  exact h0 ((Submodule.Quotient.mk_eq_zero _).mpr
    (mem_smul_crystalLattice_of_sub_mem C n h hx hy ((Submodule.Quotient.eq _).mp hxy)))

/-- For a Cartan datum on a one-element index set, `L(λ)` is the `A₀`-span of the vectors
`θ^(k) v_λ`. -/
theorem crystalLattice_eq_of_unique [Unique I] :
    crystalLattice C n = Submodule.span Crystal.regularAtZero (Set.range fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k • vector C n) := by
  have hl : ∀ l : List I, l = List.replicate l.length default := fun l =>
    List.eq_replicate_iff.2 ⟨rfl, fun _ _ => Subsingleton.elim _ _⟩
  change Submodule.span Crystal.regularAtZero _ = _
  congr 1
  ext x
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨l.length, ?_⟩
    beta_reduce
    rw [← monomial_replicate, ← hl l]
  · rintro ⟨k, rfl⟩
    exact ⟨List.replicate k default, monomial_replicate C n default k⟩

/-- For a Cartan datum on a one-element index set, `B(λ)` is the set of the classes of the
vectors `θ^(k) v_λ` with `k ≤ ⟨h, λ⟩`. -/
theorem crystalImage_eq_of_unique [Unique I] :
    crystalImage C n = (fun k : ℕ => (Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (LusztigAlgebraB.theta C default) k • vector C n) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)) ''
      {k | k ≤ n default} := by
  have hl : ∀ l : List I, l = List.replicate l.length default := fun l =>
    List.eq_replicate_iff.2 ⟨rfl, fun _ _ => Subsingleton.elim _ _⟩
  ext b
  constructor
  · rintro ⟨hb, l, rfl⟩
    rw [hl l, monomial_replicate] at hb ⊢
    rcases Nat.lt_or_ge (n default) l.length with hk | hk
    · exfalso
      apply hb
      rw [dividedPower_theta_smul_vector_eq_zero C n default hk, Submodule.Quotient.mk_zero]
    · exact ⟨l.length, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact mk_dividedPower_theta_smul_vector_mem_crystalImage C n default hk

/-! ### The crystal `B(λ)` -/

/-- For a weight vector `x` the vector `x - f̃_i ẽ_i x` is killed by `E_i`: it is the head of the
`i`-string decomposition of `x`. -/
theorem opE_sub_kashiwaraF_kashiwaraE (i : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) :
    opE C n i (x - kashiwaraF C n i (kashiwaraE C n i x)) = 0 := by
  refine Submodule.span_induction
    (p := fun x _ => opE C n i (x - kashiwaraF C n i (kashiwaraE C n i x)) = 0) ?_ ?_ ?_ ?_
    (weightSpace_le_span_weightStrings C n i ν hx)
  · rintro _ ⟨m, μ, u, -, hu, hE, rfl⟩
    by_cases h0 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) m • u = 0
    · rw [h0, map_zero, map_zero, sub_zero, map_zero]
    · obtain ⟨l, hml, hK⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i hu hE h0
      rcases m with _ | m
      · rw [dividedPower_zero, one_smul, kashiwaraE_apply_of_opE_eq_zero C n i hE hK, map_zero,
          sub_zero, hE]
      · rw [kashiwaraE_dividedPower_succ_smul C n i hml hE hK,
          kashiwaraF_dividedPower_smul C n i (by omega) hE hK, sub_self, map_zero]
  · rw [map_zero, map_zero, sub_zero, map_zero]
  · intro a b _ _ ha hb
    rw [map_add, map_add, add_sub_add_comm, map_add, ha, hb, add_zero]
  · intro c a _ ha
    rw [map_smul, map_smul, ← smul_sub, map_smul, ha, smul_zero]

/-- A weight vector `x` of `L(λ)` with `ẽ_i x` in `q L(λ)` is congruent modulo `q L(λ)` to a
vector of `L(λ)` of the same weight that is killed by `E_i`, when `L(λ)` is stable under
`ẽ_i`. -/
theorem exists_opE_eq_zero_of_kashiwaraE_mem_smul (i : I)
    (he : ∀ x ∈ crystalLattice C n, kashiwaraE C n i x ∈ crystalLattice C n) {ν : I →₀ ℕ}
    {x : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n) (hxν : x ∈ weightSpace C n ν)
    (hex : kashiwaraE C n i x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    ∃ u ∈ crystalLattice C n, u ∈ weightSpace C n ν ∧ opE C n i u = 0 ∧
      x - u ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  refine ⟨x - kashiwaraF C n i (kashiwaraE C n i x),
    sub_mem hx (kashiwaraF_mem_crystalLattice C n i (he x hx)), sub_mem hxν ?_,
    opE_sub_kashiwaraF_kashiwaraE C n i hxν, ?_⟩
  · by_cases h0 : ν i = 0
    · rw [kashiwaraE_eq_zero_of_mem_weightSpace C n i hxν h0, map_zero]
      exact zero_mem _
    · have hsub := Finsupp.sub_add_single_one_cancel h0
      have h1 : kashiwaraE C n i x ∈ weightSpace C n (ν - Finsupp.single i 1) := by
        apply kashiwaraE_mem_weightSpace
        rwa [hsub]
      have h2 := kashiwaraF_mem_weightSpace C n i h1
      rwa [hsub] at h2
  · rw [sub_sub_cancel]
    exact Crystal.apply_mem_X_smul (kashiwaraF C n i)
      (fun z hz => kashiwaraF_mem_crystalLattice C n i hz) hex

/-- The `i`-string through a weight vector `u` of `L(λ)` killed by `E_i` and not in `q L(λ)`: for
`l = ⟨h_i, wt u⟩`, a natural number, the vectors `f̃_i^k u`, `k ≤ l`, are not in `q L(λ)`, and
`f̃_i^(l+1) u = 0`. -/
theorem exists_string_of_opE_eq_zero (i : I)
    (he : ∀ x ∈ crystalLattice C n, kashiwaraE C n i x ∈ crystalLattice C n) {ν : I →₀ ℕ}
    {u : IntegrableModule.RootForm C n} (hu : u ∈ weightSpace C n ν) (hE : opE C n i u = 0)
    (hu0 : u ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    ∃ l : ℕ, (l : ℤ) = (n i : ℤ) - ν.sum (fun j k => (k : ℤ) * C.cartan i j) ∧
      (∀ k ≤ l, (kashiwaraF C n i ^ k) u ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∧
      (kashiwaraF C n i ^ (l + 1)) u = 0 := by
  have hune : u ≠ 0 := by
    rintro rfl
    exact hu0 (zero_mem _)
  have hK' := opK_eq_val_zpow_of_mem_weightSpace C n i hu
  have hlz : ∀ l₁ : ℕ, opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l₁)) • u →
      (l₁ : ℤ) = (n i : ℤ) - ν.sum (fun j k => (k : ℤ) * C.cartan i j) := by
    intro l₁ hK
    rw [hK, X_pow_mul_eq_val_zpow] at hK'
    have h2 := Units.val_injective (smul_left_injective (RatFunc ℚ) hune hK')
    by_contra hne
    exact LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i _ (sub_ne_zero.mpr hne)
      (by rw [zpow_sub, h2, mul_inv_cancel])
  have h1 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) 0 • u ≠ 0 := by
    rwa [dividedPower_zero, one_smul]
  obtain ⟨l, -, hK⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i hu hE h1
  have hpow : ∀ k ≤ l + 1, (kashiwaraF C n i ^ k) u =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) k • u := by
    intro k hk
    induction k with
    | zero => rw [pow_zero, Module.End.one_apply, dividedPower_zero, one_smul]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih (by omega),
        kashiwaraF_dividedPower_smul C n i (by omega : k ≤ l) hE hK]
  have hzero : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) (l + 1) • u = 0 := by
    by_contra hne
    obtain ⟨l', hl', hK2⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i hu hE hne
    have e1 := hlz l hK
    have e2 := hlz l' hK2
    omega
  have hback : ∀ k ≤ l, (kashiwaraE C n i ^ k)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) k • u) = u := by
    intro k hk
    induction k with
    | zero => rw [pow_zero, Module.End.one_apply, dividedPower_zero, one_smul]
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply,
        kashiwaraE_dividedPower_succ_smul C n i (by omega : k + 1 ≤ l) hE hK, ih (by omega)]
  have hestab : ∀ (k : ℕ), ∀ x ∈ crystalLattice C n,
      (kashiwaraE C n i ^ k) x ∈ crystalLattice C n := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rwa [pow_zero, Module.End.one_apply]
    | succ k ih =>
      intro x hx
      rw [pow_succ', Module.End.mul_apply]
      exact he _ (ih x hx)
  refine ⟨l, hlz l hK, fun k hk hmem => hu0 ?_, by rw [hpow _ le_rfl, hzero]⟩
  rw [hpow k (by omega)] at hmem
  have h3 := Crystal.apply_mem_X_smul (kashiwaraE C n i ^ k) (hestab k) hmem
  rwa [hback k hk] at h3

section AbstractCrystal

variable {P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ}

/-- The crystal `B(λ)`. If `(L(λ), B(λ))` is a crystal basis of `V(λ)`, then `B(λ)` is an upper
normal crystal, for any weight lattice with `⟨h_i, α_i⟩ = 2` and any weight `lam`: the operators
are induced by Kashiwara's operators, the classes of the vectors of weight `λ - ν` have weight
`lam - ∑ ν_i α_i`, and it is a highest weight crystal of highest weight `lam` whose highest
weight element is the class of `v_λ`. -/
theorem exists_abstractCrystal (hα : ∀ i, h i (α i) = 2) (lam : P)
    (hB : Crystal.IsCrystalBasis (weightSpace C n) (kashiwaraE C n) (kashiwaraF C n)
      (crystalLattice C n) (crystalImage C n)) :
    ∃ K : AbstractCrystal α h (crystalImage C n), K.IsUpperNormal ∧
      (∀ b : crystalImage C n, ∀ x ∈ crystalLattice C n, Submodule.Quotient.mk x = b.1 →
        (∀ ν, x ∈ weightSpace C n ν → K.wt b = lam - ν.sum fun i k => k • α i) ∧
          ∀ i, (K.e i b).elim 0 Subtype.val = Submodule.Quotient.mk (kashiwaraE C n i x) ∧
            (K.f i b).elim 0 Subtype.val = Submodule.Quotient.mk (kashiwaraF C n i x)) ∧
      ∃ u : crystalImage C n, u.1 = Submodule.Quotient.mk (vector C n) ∧
        K.IsHighestWeight lam u := by
  have key : ∃ K : AbstractCrystal α h (crystalImage C n), K.IsUpperNormal ∧
      ∀ b : crystalImage C n, ∀ x ∈ crystalLattice C n, Submodule.Quotient.mk x = b.1 →
        (∀ ν, x ∈ weightSpace C n ν → K.wt b = lam - ν.sum fun i k => k • α i) ∧
          ∀ i, (K.e i b).elim 0 Subtype.val = Submodule.Quotient.mk (kashiwaraE C n i x) ∧
            (K.f i b).elim 0 Subtype.val = Submodule.Quotient.mk (kashiwaraF C n i x) :=
    Crystal.IsCrystalBasis.exists_abstractCrystal (α := α) (h := h)
      (f := kashiwaraF C n) (v₀ := vector C n) hB hα lam (iSupIndep_weightSpace C n)
      (vector_mem_weightSpace C n)
      (fun i ν x hx => kashiwaraF_mem_weightSpace C n i hx)
      (fun i ν x hx => kashiwaraE_mem_weightSpace C n i hx)
      (fun i ν x hx hν => kashiwaraE_eq_zero_of_mem_weightSpace C n i hx hν)
  obtain ⟨K, hK1, hK2⟩ := key
  have hu := hK2 ⟨_, mk_vector_mem_crystalImage C n⟩ (vector C n)
    (vector_mem_crystalLattice C n) rfl
  refine ⟨K, hK1, hK2, ⟨_, mk_vector_mem_crystalImage C n⟩, rfl, ?_, fun i => ?_, ?_⟩
  · rw [hu.1 0 (vector_mem_weightSpace C n), Finsupp.sum_zero_index, sub_zero]
  · have h1 := (hu.2 i).1
    rw [kashiwaraE_vector, Submodule.Quotient.mk_zero] at h1
    cases hc : K.e i ⟨_, mk_vector_mem_crystalImage C n⟩ with
    | none => rfl
    | some c =>
      rw [hc] at h1
      exact absurd h1 c.2.1
  · exact Crystal.generatedBy_eq_univ_of_forall K
      (fun b x hx hxb i => ((hK2 b x hx hxb).2 i).2) _ rfl

/-- The crystal `B(λ)` is lower normal. Let `lam` be a weight with `⟨h_i, lam⟩ = n i`, for a
weight lattice with `⟨h_i, α_j⟩ = a_ij`, and let `L(λ)` be stable under the operators `ẽ_i`. An
upper normal crystal on `B(λ)` whose operators are induced by Kashiwara's operators, in which the
classes of the vectors of weight `λ - ν` have weight `lam - ∑ ν_i α_i`, is lower normal: `φ_i(b)`
is the number of times that `f̃_i` can be applied to `b`. -/
theorem isLowerNormal_of_forall (lam : P) (hn : ∀ i, h i lam = n i)
    (hC : ∀ i j, h i (α j) = C.cartan i j)
    (he : ∀ i, ∀ x ∈ crystalLattice C n, kashiwaraE C n i x ∈ crystalLattice C n)
    (K : AbstractCrystal α h (crystalImage C n)) (hKup : K.IsUpperNormal)
    (hK : ∀ b : crystalImage C n, ∀ x ∈ crystalLattice C n, Submodule.Quotient.mk x = b.1 →
      (∀ ν, x ∈ weightSpace C n ν → K.wt b = lam - ν.sum fun i k => k • α i) ∧
        ∀ i, (K.e i b).elim 0 Subtype.val = Submodule.Quotient.mk (kashiwaraE C n i x) ∧
          (K.f i b).elim 0 Subtype.val = Submodule.Quotient.mk (kashiwaraF C n i x)) :
    K.IsLowerNormal := by
  refine AbstractCrystal.isLowerNormal_of_exists_nat K fun i b => ?_
  obtain ⟨N, hε, hN, hN'⟩ := hKup.exists_nat i b
  obtain ⟨b₀, hb₀⟩ := Option.ne_none_iff_exists'.1 hN
  have he₀ : K.e i b₀ = none := by
    rw [K.eIter_succ, hb₀, Option.bind_some] at hN'
    exact hN'
  have hf₀ : K.fIter i N b₀ = some b := K.eIter_eq_some_iff.1 hb₀
  obtain ⟨ν, x, hxL, hxν, hxb⟩ := exists_mem_weightSpace_of_mem_crystalImage C n b₀.2
  have hex : kashiwaraE C n i x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    have h1 := ((hK b₀ x hxL hxb).2 i).1
    rw [he₀] at h1
    exact (Submodule.Quotient.mk_eq_zero _).mp h1.symm
  obtain ⟨u, huL, huν, huE, hxu⟩ :=
    exists_opE_eq_zero_of_kashiwaraE_mem_smul C n i (he i) hxL hxν hex
  have hub : (Submodule.Quotient.mk u :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = b₀.1 := by
    rw [← hxb]
    exact ((Submodule.Quotient.eq _).mpr hxu).symm
  have hu0 : u ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    intro hmem
    apply b₀.2.1
    rw [← hub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hmem
  obtain ⟨l, hl, hne, hzero⟩ := exists_string_of_opE_eq_zero C n i (he i) huν huE hu0
  have hiter : ∀ k, (K.fIter i k b₀).elim 0 Subtype.val =
      Submodule.Quotient.mk ((kashiwaraF C n i ^ k) u) := fun k =>
    (Crystal.iterate_bind_elim (f := kashiwaraF C n) (v₀ := vector C n)
      (fun z hz => kashiwaraF_mem_crystalLattice C n i hz)
      (fun c z hz hzc => ((hK c z hz hzc).2 i).2) k b₀ huL hub).1
  have hsome : ∀ k ≤ l, K.fIter i k b₀ ≠ none := by
    intro k hk hnone
    have h1 := hiter k
    rw [hnone] at h1
    exact hne k hk ((Submodule.Quotient.mk_eq_zero _).mp h1.symm)
  have hnone : K.fIter i (l + 1) b₀ = none := by
    have h1 := hiter (l + 1)
    rw [hzero, Submodule.Quotient.mk_zero] at h1
    cases hc : K.fIter i (l + 1) b₀ with
    | none => rfl
    | some c =>
      rw [hc] at h1
      exact absurd h1 c.2.1
  have hNl : N ≤ l := by
    by_contra hlt
    have h1 := K.fIter_eq_none_of_le (by omega : l + 1 ≤ N) hnone
    rw [hf₀] at h1
    exact absurd h1 (by simp)
  have hadd : ∀ k, K.fIter i k b = K.fIter i (N + k) b₀ := by
    intro k
    induction k with
    | zero => rw [K.fIter_zero, add_zero, hf₀]
    | succ k ih => rw [K.fIter_succ, ih, ← add_assoc, K.fIter_succ]
  refine ⟨l - N, ?_, ?_, ?_⟩
  · rw [K.φ_eq_ε_add, hε, K.wt_of_fIter hf₀, (hK b₀ u huL hub).1 ν huν, ← WithBot.coe_add,
      WithBot.coe_inj, map_sub, map_sub, hn, map_nsmul, hC i i, C.cartan_diag, map_finsuppSum]
    have hsum : (ν.sum fun j k => h i (k • α j)) = ν.sum fun j k => (k : ℤ) * C.cartan i j :=
      Finsupp.sum_congr fun j _ => by rw [map_nsmul, hC, nsmul_eq_mul]
    rw [hsum, ← hl]
    push_cast [hNl]
    simp only [nsmul_eq_mul]
    ring
  · rw [hadd]
    exact hsome _ (by omega)
  · rw [hadd, show N + (l - N + 1) = l + 1 by omega]
    exact hnone

end AbstractCrystal

end IntegrableModule.RootForm

end QuantumGroup
