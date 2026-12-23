import Canon.AlgebraicTopology.ComplexOriented.Cobordism
import Mathlib.Tactic.NormNum.NatLog

open CategoryTheory OnePoint

namespace PeriodicThomSpectrum

/-- The fibre of the tautological bundle over the zero subspace is a point: a finite point
`(P, x)` of `MUP(ℂ¹)` with `P = 0` has `x = 0`. -/
theorem vec_eq_zero_of_proj_eq_zero :
    ∀ z : level ℂ 1, ∀ q, z = OnePoint.some q → q.1.1 = 0 → q.1.2 = 0 := by
  intro z q _ h
  have := q.2.2
  rw [h, Matrix.zero_mulVec] at this
  exact this.symm

/-- The full Grassmannian contains the whole space `ℂ¹ ⊕ ℂ¹` (dimension `2 = 1 + 1`): the point
`(1, 0)` lies in the degree-`1` summand of `MUP(ℂ¹)`. -/
theorem top_mem_summand_one :
    (OnePoint.some ⟨(1, 0), IsStarProjection.one _, by simp⟩ : level ℂ 1) ∈ summand 1 1 := by
  intro q hq
  obtain rfl := OnePoint.coe_injective hq
  simp [Matrix.rank_one]

/-- The full Grassmannian contains the zero subspace (dimension `0 = 1 + (-1)`): the point `(0, 0)`
lies in the degree-`(-1)` summand of `MUP(ℂ¹)`. -/
theorem zero_mem_summand_neg_one :
    (OnePoint.some ⟨(0, 0), IsStarProjection.zero _, by simp⟩ : level ℂ 1) ∈ summand 1 (-1) := by
  intro q hq
  obtain rfl := OnePoint.coe_injective hq
  simp [Matrix.rank_zero]

/-- The point `(1, 0)` of `MUP(ℂ¹)` (a `2`-dimensional subspace) is not in the degree-`0`
summand. -/
theorem top_not_mem_summand_zero :
    (OnePoint.some ⟨(1, 0), IsStarProjection.one _, by simp⟩ : level ℂ 1) ∉ summand 1 0 := by
  intro h
  have := h _ rfl
  simp [Matrix.rank_one] at this

/-- `-1 ∈ U(1)` acts on `MUP(ℂ¹)` by `x ↦ -x` on both copies of `ℂ¹`. -/
theorem act_neg_one :
    ∀ z : level ℂ 1, ∀ q, z = OnePoint.some q →
      ∃ q', act (-1) z = OnePoint.some q' ∧ ∀ a, q'.1.2 (0, a) = -q.1.2 (0, a) := by
  intro z q hz
  subst hz
  refine ⟨_, rfl, fun a => ?_⟩
  fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Unitary.coe_neg,
    Matrix.blockDiagonal_apply, Matrix.one_apply, Matrix.neg_apply]

/-- The product `MUP(ℂ¹) ∧ MUP(ℂ¹) → MUP(ℂ²)` puts `(x, x')` as `((x₀, x'₀), (x₁, x'₁))`: the
first copy of `ℂ²` is `(first copy of x, first copy of x')`, and so on. -/
theorem mul_vec :
    ∀ z z' : level ℂ 1, ∀ q q', z = OnePoint.some q → z' = OnePoint.some q' →
      ∃ r, mul 1 1 2 rfl z z' = OnePoint.some r ∧ r.1.2 (0, 1) = q.1.2 (0, 1) ∧
        r.1.2 (1, 0) = q'.1.2 (0, 0) := by
  intro z z' q q' hz hz'
  subst hz hz'
  exact ⟨_, rfl, rfl, rfl⟩

end PeriodicThomSpectrum

/-- The unit of `MUP` sends `v ∈ ℂ¹` to the vector `(v, v)` of `ℂ¹ ⊕ ℂ¹`. -/
theorem PeriodicComplexCobordism.unit_vec (v : Fin 1 → ℂ) :
    ∃ q, PeriodicComplexCobordism.unit 1 (OnePoint.some v) = OnePoint.some q ∧
      q.1.2 (0, 0) = v 0 ∧ q.1.2 (0, 1) = v 0 :=
  ⟨_, rfl, rfl, rfl⟩

/-- The unit of `MUP` lands over the diagonal `Δ(ℂ¹)`: its projection has off-diagonal block
entry `1/2`. -/
theorem PeriodicComplexCobordism.unit_proj (v : Fin 1 → ℂ) :
    ∃ q, PeriodicComplexCobordism.unit 1 (OnePoint.some v) = OnePoint.some q ∧
      q.1.1 (0, 0) (0, 1) = 2⁻¹ :=
  ⟨_, rfl, by simp [Matrix.kroneckerMap_apply]⟩

/-- The unit of `MOP` sends `v ∈ ℝ¹` to `(v, 0)`. -/
theorem PeriodicUnorientedCobordism.unit_vec (v : Fin 1 → ℝ) :
    ∃ q, PeriodicUnorientedCobordism.unit 1 (OnePoint.some v) = OnePoint.some q ∧
      q.1.2 (0, 0) = v 0 ∧ q.1.2 (0, 1) = 0 :=
  ⟨_, rfl, by simp, by simp⟩

/-- The unit of `MOP` lands in the degree-zero summand `MOP[0]`. -/
theorem PeriodicUnorientedCobordism.unit_mem_summand_zero (v : Fin 1 → ℝ) :
    PeriodicUnorientedCobordism.unit 1 (OnePoint.some v) ∈ PeriodicThomSpectrum.summand 1 0 := by
  intro q hq
  obtain rfl := OnePoint.coe_injective hq
  show ((Matrix.diagonal fun i : Fin 1 × Fin 2 => if i.2 = 0 then (1 : ℝ) else 0).rank : ℤ) =
    ((1 : ℕ) : ℤ) + 0
  rw [Matrix.rank_diagonal, add_zero, Nat.cast_inj]
  refine Fintype.card_eq_one_iff.mpr ⟨⟨(0, 0), by simp⟩, fun ⟨⟨i, a⟩, hy⟩ => Subtype.ext ?_⟩
  refine Prod.ext (Subsingleton.elim _ _) ?_
  by_contra h
  exact hy (by simp [h])

/-- Degenerate case: `MUP(ℂ⁰) = S⁰` has exactly two points (`∞` and the unit `ι`). -/
theorem PeriodicComplexCobordism.card_level_zero :
    Nat.card (PeriodicThomSpectrum.level ℂ 0) = 2 := by
  letI : Unique (PeriodicThomSpectrum.Aux.Fib ℂ 0) :=
    ⟨⟨PeriodicThomSpectrum.Aux.zeroFib 0⟩, fun _ =>
      Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
  rw [show PeriodicThomSpectrum.level ℂ 0 = Option (PeriodicThomSpectrum.Aux.Fib ℂ 0) from rfl,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_unique]

/-- Degenerate case: `MOP(ℝ⁰) = S⁰` has exactly two points. -/
theorem PeriodicUnorientedCobordism.card_level_zero :
    Nat.card (PeriodicThomSpectrum.level ℝ 0) = 2 := by
  letI : Unique (PeriodicThomSpectrum.Aux.Fib ℝ 0) :=
    ⟨⟨PeriodicThomSpectrum.Aux.zeroFib 0⟩, fun _ =>
      Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
  rw [show PeriodicThomSpectrum.level ℝ 0 = Option (PeriodicThomSpectrum.Aux.Fib ℝ 0) from rfl,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_unique]

/-- Test (MOP[0] half, every level): the unit `S^m → MOP(ℝᵐ)` lands in the degree-zero summand
`MOP[0](ℝᵐ)` (subspaces of dimension `m`). -/
theorem PeriodicUnorientedCobordism.unit_mem_summand_zero_all (m : ℕ) (v : Fin m → ℝ) :
    PeriodicUnorientedCobordism.unit m (OnePoint.some v) ∈ PeriodicThomSpectrum.summand m 0 := by
  intro q hq
  obtain rfl := OnePoint.coe_injective hq
  show ((Matrix.diagonal fun i : Fin m × Fin 2 => if i.2 = 0 then (1 : ℝ) else 0).rank : ℤ) =
    (m : ℤ) + 0
  rw [Matrix.rank_diagonal, add_zero, Nat.cast_inj]
  refine (Fintype.card_congr ⟨fun i => i.1.1, fun j => ⟨(j, 0), by simp⟩, fun ⟨⟨j, a⟩, h⟩ => ?_,
    fun _ => rfl⟩).trans (Fintype.card_fin m)
  have ha : a = 0 := by by_contra ha; exact h (by simp [ha])
  subst ha; rfl

/-- The unit of the bundled `MUP` is the finite point of `MUP(ℂ⁰)`, and `MUP`'s structure map is
`σ(x, v) = μ(x, unit v)`. -/
theorem PeriodicComplexCobordism.ringSpectrum_σ (n m k : ℕ) (h : n + m = k)
    (x : PeriodicThomSpectrum.level ℂ n) (v : OnePoint (Fin m → ℂ)) :
    PeriodicComplexCobordism.ringSpectrum.σ n m k h x v =
      PeriodicThomSpectrum.mul n m k h x (PeriodicComplexCobordism.unit m v) := rfl

/-- The logarithm `log(1 + x) = Σ (-1)^{k+1} x^k / k` of the multiplicative formal group
law over `ℚ`. -/
noncomputable def logOnePlus : PowerSeries ℚ := PowerSeries.mk fun k => (-1) ^ (k + 1) / k

/-- `v₀ = p` for a logarithm with leading coefficient `1`. -/
theorem hazewinkelGenerator_zero (p : ℕ) (log : PowerSeries ℚ) (h : PowerSeries.coeff 1 log = 1) :
    hazewinkelGenerator p log 0 = p := by
  rw [hazewinkelGenerator]; simp [h]

/-- At `p = 2`: `v₁ = 2 m₁` and `v₂ = 2 m₂ - m₁ v₁²` (`m_j` the coefficient of `x^{2^j}`). -/
theorem hazewinkelGenerator_two (log : PowerSeries ℚ) :
    hazewinkelGenerator 2 log 1 = 2 * PowerSeries.coeff 2 log ∧
      hazewinkelGenerator 2 log 2 =
        2 * PowerSeries.coeff 4 log -
          PowerSeries.coeff 2 log * (2 * PowerSeries.coeff 2 log) ^ 2 := by
  have h1 : hazewinkelGenerator 2 log 1 = 2 * PowerSeries.coeff 2 log := by
    rw [hazewinkelGenerator]; simp
  refine ⟨h1, ?_⟩
  rw [hazewinkelGenerator]; simp [h1]

/-- For the multiplicative formal group law at `p = 2`, `v₁ = -1` (a unit) and `v₂ = 0`. -/
theorem hazewinkelGenerator_logOnePlus :
    hazewinkelGenerator 2 logOnePlus 1 = -1 ∧ hazewinkelGenerator 2 logOnePlus 2 = 0 := by
  obtain ⟨h1, h2⟩ := hazewinkelGenerator_two logOnePlus
  rw [h1, h2]
  norm_num [logOnePlus]

namespace UnitarySpectrum

variable (S : SymmetricSpectrum.HomotopySetting.{0} UnitarySpectrum.{0})
  (MU : UnitaryRingSpectrum.{0})
  (eMU : ∀ k : ℤ, (S.trueHomotopy k).obj MU.toMatrixGroupSpectrum ≃+
    MvPolynomial.weightedHomogeneousSubmodule ℤ (fun i : ℕ => 2 * ((i : ℤ) + 1)) k)

/-- `x_{i+1} = X i` in degree `2(i + 1)` of `π_* MU`. -/
noncomputable def xMU (i : ℕ) :
    MvPolynomial.weightedHomogeneousSubmodule ℤ (fun i : ℕ => 2 * ((i : ℤ) + 1))
      (2 * ((i : ℤ) + 1)) :=
  ⟨MvPolynomial.X i, MvPolynomial.isWeightedHomogeneous_X ℤ _ i⟩

/-- In `BP` at `p = 2`, `x₁ ↦ v₁`. -/
theorem BrownPeterson.two_x_one (B : BrownPeterson S MU eMU 2) :
    (B.coeff _ (((S.trueHomotopy _).map B.unit).hom ((eMU _).symm (xMU 0)))).1 =
      MvPolynomial.X 0 := by
  rw [MUQuotient.coeff_unit B]
  have h : Nat.log 2 2 = 1 := by norm_num
  simp [xMU, h]

/-- In `BP` at `p = 2`, `x₂` is killed. -/
theorem BrownPeterson.two_x_two (B : BrownPeterson S MU eMU 2) :
    (B.coeff _ (((S.trueHomotopy _).map B.unit).hom ((eMU _).symm (xMU 1)))).1 = 0 := by
  rw [MUQuotient.coeff_unit B]
  have h : Nat.log 2 3 = 1 := by norm_num
  simp [xMU, h]

/-- In `BP` at `p = 3`, `x₂ ↦ v₁`. -/
theorem BrownPeterson.three_x_two (B : BrownPeterson S MU eMU 3) :
    (B.coeff _ (((S.trueHomotopy _).map B.unit).hom ((eMU _).symm (xMU 1)))).1 =
      MvPolynomial.X 0 := by
  rw [MUQuotient.coeff_unit B]
  have h : Nat.log 3 3 = 1 := by norm_num
  simp [xMU, h]

/-- In `BP` at `p = 2`, `v₁` sits in `π₂ BP` (`|v₁| = 2·2 - 2 = 2`). -/
theorem BrownPeterson.two_v_one_degree (B : BrownPeterson S MU eMU 2) :
    ∃ y : (S.trueHomotopy 2).obj B.spectrum,
      (B.coeff 2 y).1 = MvPolynomial.X 0 := by
  have hX := MvPolynomial.isWeightedHomogeneous_X
    (Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)}))
    (fun i : ℕ => 2 * (((2 : ℕ) : ℤ) ^ (i + 1) - 1)) 0
  norm_num at hX
  exact ⟨(B.coeff 2).symm ⟨MvPolynomial.X 0, hX⟩, by simp⟩

/-- `π_* BP` is torsion-free. -/
theorem BrownPeterson.torsionFree (p : ℕ) [hp : Fact p.Prime] (B : BrownPeterson S MU eMU p)
    (k : ℤ) (y : (S.trueHomotopy k).obj B.spectrum) (z : ℤ) (hz : z ≠ 0) (hy : z • y = 0) :
    y = 0 := by
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp.out)
  have : CharZero (Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
    charZero_of_injective_algebraMap
      (IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(p : ℤ)})))
  have h := congrArg (fun y => (B.coeff k y).1) hy
  simp only [map_zsmul, map_zero, AddSubgroup.coe_zsmul, ZeroMemClass.coe_zero,
    zsmul_eq_mul, mul_eq_zero] at h
  rcases h with h | h
  · exact absurd (Int.cast_eq_zero.mp h) hz
  · exact (B.coeff k).injective (Subtype.ext (by simpa using h))

/-- In `BP⟨1⟩` at `p = 2`, `x₁ ↦ v₁`. -/
theorem TruncatedBrownPeterson.two_one_x_one (B : TruncatedBrownPeterson S MU eMU 2 1) :
    (B.coeff _ (((S.trueHomotopy _).map B.unit).hom ((eMU _).symm (xMU 0)))).1 =
      MvPolynomial.X 0 := by
  rw [MUQuotient.coeff_unit B]
  have h : Nat.log 2 2 = 1 := by norm_num
  simp [xMU, h]

/-- In `BP⟨1⟩` at `p = 2`, `x₃` (`= v₂`) is killed. -/
theorem TruncatedBrownPeterson.two_one_x_three (B : TruncatedBrownPeterson S MU eMU 2 1) :
    (B.coeff _ (((S.trueHomotopy _).map B.unit).hom ((eMU _).symm (xMU 2)))).1 = 0 := by
  rw [MUQuotient.coeff_unit B]
  have h : Nat.log 2 4 = 2 := by norm_num
  simp [xMU, h]

/-- `BP⟨0⟩`: every coefficient is a constant of `ℤ_(p)`. -/
theorem TruncatedBrownPeterson.zero_const (p : ℕ) [Fact p.Prime]
    (B : TruncatedBrownPeterson S MU eMU p 0) (k : ℤ) (y : (S.trueHomotopy k).obj B.spectrum) :
    ∃ c, (B.coeff k y).1 = MvPolynomial.C c :=
  ⟨_, MvPolynomial.eq_C_of_isEmpty _⟩

/-- In `k(1)` at `p = 2`, `x₁ ↦ v₁`. -/
theorem ConnectiveMoravaK.two_one_x_one (B : ConnectiveMoravaK S MU eMU 2 1) :
    (B.coeff _ (((S.trueHomotopy _).map B.unit).hom ((eMU _).symm (xMU 0)))).1 = Polynomial.X := by
  rw [MUQuotient.coeff_unit B]
  simp [xMU]

/-- In `k(1)` at `p = 2`, `x₃` (`= v₂`) is killed. -/
theorem ConnectiveMoravaK.two_one_x_three (B : ConnectiveMoravaK S MU eMU 2 1) :
    (B.coeff _ (((S.trueHomotopy _).map B.unit).hom ((eMU _).symm (xMU 2)))).1 = 0 := by
  rw [MUQuotient.coeff_unit B]
  simp [xMU]

/-- Degenerate case: `π_k k(n) = 0` in negative degrees (`|v_n| = 2pⁿ - 2 > 0`). -/
theorem ConnectiveMoravaK.trueHomotopy_neg (p n : ℕ) [Fact p.Prime] [NeZero n]
    (B : ConnectiveMoravaK S MU eMU p n) (k : ℤ) (hk : k < 0)
    (y : (S.trueHomotopy k).obj B.spectrum) : y = 0 := by
  have hp : 1 ≤ (p : ℤ) ^ n := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hempty : {j : ℕ | 2 * ((p : ℤ) ^ n - 1) * j = k} = ∅ := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have : 0 ≤ 2 * ((p : ℤ) ^ n - 1) * j := by positivity
    omega
  apply (B.coeff k).injective
  rw [map_zero]
  ext1
  have h := (B.coeff k y).2
  simp only [hempty, Set.image_empty, Submodule.span_empty, Submodule.bot_toAddSubgroup,
    AddSubgroup.mem_bot] at h
  exact h

end UnitarySpectrum
