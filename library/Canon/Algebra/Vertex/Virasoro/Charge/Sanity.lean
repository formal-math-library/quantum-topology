/-
Tests for the conformal charges of a pair of Virasoro fields.
-/
import Canon.Algebra.Vertex.Virasoro.Charge
import Canon.Algebra.Vertex.Virasoro.Field.Sanity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Tests for conformal charges

The Laurent coefficients of a monomial and their independence of the radius are computed.  The
charge of a monomial vector field `a z^k` is everywhere defined and equals
`a L_{k-1} + conj(a) L̄_{k-1}`; in particular `z^{n+1}` gives `L_n + L̄_n`, the dilation `z` gives
the energy `L_0 + L̄_0`, and the rotation `i z` gives `i (L_0 - L̄_0)`.  For a vector field with a
pole of finite order at the origin every vector is in the domain and the two series are finite
sums.  When the two fields commute, the charges of monomials represent the Lie algebra of vector
fields up to a central term.  The values are computed for the free boson with both chiralities.
-/

noncomputable section

namespace VirasoroChargeSanity

open VertexOperator VirasoroField MvPolynomial Virasoro.Oscillator TensorProduct VirasoroFieldSanity
open scoped ComplexConjugate

/-! ### Laurent coefficients -/

/-- The monomial `a z^n` is analytic on every circle around the origin. -/
theorem analyticOnNhd_monomial {r : ℝ} (hr : 0 < r) (n : ℤ) (a : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => a * z ^ n) (Metric.sphere 0 r) := fun z hz =>
  analyticAt_const.mul (analyticAt_id.zpow (ne_zero_of_mem_sphere hr.ne' ⟨z, hz⟩))

/-- Value. The coefficient of `z^k` in the monomial `a z^n` is `a` for `k = n` and `0` otherwise,
on every circle. -/
theorem laurentCoeff_monomial {r : ℝ} (hr : 0 < r) (n k : ℤ) (a : ℂ) :
    charge.laurentCoeff (fun z : ℂ => a * z ^ n) r k = if k = n then a else 0 := by
  have h : (∮ z in C((0 : ℂ), r), z ^ (-k - 1) * (a * z ^ n)) =
      a * ∮ z in C((0 : ℂ), r), (z - 0) ^ (n - k - 1) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hr.le fun z hz => ?_
    have hz0 : z ≠ 0 := ne_zero_of_mem_sphere hr.ne' ⟨z, hz⟩
    simp only [sub_zero]
    rw [show n - k - 1 = (-k - 1) + n by ring, zpow_add₀ hz0]
    ring
  rw [charge.laurentCoeff, h]
  by_cases hk : k = n
  · subst hk
    simp only [sub_self, zero_sub, zpow_neg_one]
    rw [circleIntegral.integral_sub_center_inv 0 hr.ne', if_true]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  · rw [if_neg hk, circleIntegral.integral_sub_zpow_of_ne (by omega), mul_zero, mul_zero]

/-- Value. The coefficient of `z^k` in a Laurent polynomial with two terms is the sum of those
of the terms. -/
theorem laurentCoeff_add {ξ η : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hξ : AnalyticOnNhd ℂ ξ (Metric.sphere 0 r)) (hη : AnalyticOnNhd ℂ η (Metric.sphere 0 r))
    (k : ℤ) :
    charge.laurentCoeff (fun z => ξ z + η z) r k =
      charge.laurentCoeff ξ r k + charge.laurentCoeff η r k := by
  have hint : ∀ {g : ℂ → ℂ}, AnalyticOnNhd ℂ g (Metric.sphere 0 r) →
      CircleIntegrable (fun z => z ^ (-k - 1) * g z) 0 r := fun {g} hg =>
    ContinuousOn.circleIntegrable hr.le
      ((continuousOn_id.zpow₀ _ fun z hz =>
        .inl (show z ≠ 0 from ne_zero_of_mem_sphere hr.ne' ⟨z, hz⟩)).mul
        hg.continuousOn)
  simp only [charge.laurentCoeff, mul_add]
  rw [circleIntegral.integral_add (hint hξ) (hint hη), mul_add]

/-- Property. The Laurent coefficients, hence the charge, do not depend on the circle inside an
annulus on which the function is holomorphic. -/
theorem laurentCoeff_eq_of_differentiableOn_annulus {ξ : ℂ → ℂ} {r R : ℝ} (hr : 0 < r)
    (hle : r ≤ R) (hξ : ∀ z ∈ Metric.closedBall (0 : ℂ) R \ Metric.ball 0 r,
      DifferentiableAt ℂ ξ z) (k : ℤ) :
    charge.laurentCoeff ξ R k = charge.laurentCoeff ξ r k := by
  have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) R \ Metric.ball 0 r, z ≠ 0 := by
    rintro z hz rfl
    exact hz.2 (Metric.mem_ball_self hr)
  have hd : ∀ z ∈ Metric.closedBall (0 : ℂ) R \ Metric.ball 0 r,
      DifferentiableAt ℂ (fun z => z ^ (-k - 1) * ξ z) z := fun z hz =>
    (differentiableAt_id.zpow (.inl (hne z hz))).mul (hξ z hz)
  simp only [charge.laurentCoeff]
  rw [Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hle
    Set.countable_empty (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    fun z hz => hd z ⟨Metric.ball_subset_closedBall hz.1.1,
      fun h => hz.1.2 (Metric.ball_subset_closedBall h)⟩]

/-- Property. A function holomorphic on the whole disc has no coefficient of negative index. -/
theorem laurentCoeff_eq_zero_of_neg {ξ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hξ : ∀ z ∈ Metric.closedBall (0 : ℂ) r, DifferentiableAt ℂ ξ z) {k : ℤ} (hk : k < 0) :
    charge.laurentCoeff ξ r k = 0 := by
  have hd : ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      DifferentiableAt ℂ (fun z => z ^ (-k - 1) * ξ z) z := fun z hz =>
    (differentiableAt_id.zpow (.inr (by omega))).mul (hξ z hz)
  rw [charge.laurentCoeff, Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
    Set.countable_empty (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Metric.ball_subset_closedBall hz.1)), mul_zero]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Property. On each vector all modes of large index vanish. -/
theorem exists_mode_eq_zero (T : VirasoroField V) (v : V) :
    ∃ N : ℤ, ∀ n, N ≤ n → T.mode n v = 0 := by
  set S := ((HahnModule.of ℂ).symm (T.toVertexOperator v)).support
  have hS : S.IsPWO := ((HahnModule.of ℂ).symm (T.toVertexOperator v)).isPWO_support
  by_cases hne : S.Nonempty
  · refine ⟨-hS.isWF.min hne, fun n hn => ?_⟩
    rw [VirasoroField.mode, ncoeff_apply, HVertexOperator.coeff_apply_apply]
    by_contra h
    have := hS.isWF.min_le hne (show -(n + 1) - 1 ∈ S from h)
    omega
  · refine ⟨0, fun n _ => ?_⟩
    rw [VirasoroField.mode, ncoeff_apply, HVertexOperator.coeff_apply_apply]
    by_contra h
    exact hne ⟨-(n + 1) - 1, h⟩

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul ℂ V]

/-- Property. If the coefficients vanish below some index, as for a function with a pole of
finite order at the origin, every vector is in the domain. -/
theorem domain_eq_top_of_bddBelow (T Tbar : VirasoroField V) (a : ℤ → ℂ) {M : ℤ}
    (ha : ∀ k < M, a k = 0) : charge.domain T Tbar a = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨N, hN⟩ := exists_mode_eq_zero T v
  obtain ⟨N', hN'⟩ := exists_mode_eq_zero Tbar v
  constructor
  · refine summable_of_ne_finset_zero (s := Finset.Icc M N) fun k hk => ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hk | hk
    · rw [ha k hk, zero_smul]
    · rw [hN (k - 1) (by omega), smul_zero]
  · refine summable_of_ne_finset_zero (s := Finset.Icc M N') fun k hk => ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hk | hk
    · rw [ha k hk, map_zero, zero_smul]
    · rw [hN' (k - 1) (by omega), smul_zero]

variable [T2Space V]

/-- Property. On a vector `v` the charge is the finite sum of the vectors
`ξ_k L_{k-1} v + conj(ξ_k) L̄_{k-1} v` over any finite set of indices outside which `ξ_k`
vanishes or both `L_{k-1} v` and `L̄_{k-1} v` vanish, and `v` is then in the domain. -/
theorem charge_apply_eq_sum (T Tbar : VirasoroField V) {ξ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hξ : AnalyticOnNhd ℂ ξ (Metric.sphere 0 r)) (v : V) (s : Finset ℤ)
    (hs : ∀ k ∉ s, charge.laurentCoeff ξ r k = 0 ∨
      (T.mode (k - 1) v = 0 ∧ Tbar.mode (k - 1) v = 0)) :
    ∃ h : v ∈ (charge T Tbar hr hξ).domain, charge T Tbar hr hξ ⟨v, h⟩ =
      ∑ k ∈ s, (charge.laurentCoeff ξ r k • T.mode (k - 1) v +
        conj (charge.laurentCoeff ξ r k) • Tbar.mode (k - 1) v) := by
  have h1 : ∀ k ∉ s, charge.laurentCoeff ξ r k • T.mode (k - 1) v = 0 := fun k hk =>
    (hs k hk).elim (fun h => by rw [h, zero_smul]) fun h => by rw [h.1, smul_zero]
  have h2 : ∀ k ∉ s, conj (charge.laurentCoeff ξ r k) • Tbar.mode (k - 1) v = 0 := fun k hk =>
    (hs k hk).elim (fun h => by rw [h, map_zero, zero_smul]) fun h => by rw [h.2, smul_zero]
  refine ⟨⟨summable_of_ne_finset_zero h1, summable_of_ne_finset_zero h2⟩, ?_⟩
  rw [Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (tsum_eq_sum h1) (tsum_eq_sum h2)

/-! ### The charge of a monomial -/

/-- Value. The charge of the vector field `a z^n` is defined on every vector `v`, where it is
`a L_{n-1} v + conj(a) L̄_{n-1} v`. -/
theorem charge_monomial (T Tbar : VirasoroField V) {r : ℝ} (hr : 0 < r) (n : ℤ) (a : ℂ) (v : V) :
    ∃ h : v ∈ (charge T Tbar hr (analyticOnNhd_monomial hr n a)).domain,
      charge T Tbar hr (analyticOnNhd_monomial hr n a) ⟨v, h⟩ =
        a • T.mode (n - 1) v + conj a • Tbar.mode (n - 1) v := by
  obtain ⟨h, e⟩ := charge_apply_eq_sum T Tbar hr (analyticOnNhd_monomial hr n a) v {n}
    fun k hk => .inl (by
      rw [laurentCoeff_monomial hr, if_neg (Finset.notMem_singleton.1 hk)])
  refine ⟨h, ?_⟩
  rw [e, Finset.sum_singleton, laurentCoeff_monomial hr, if_pos rfl]

/-- The charge of the monomial `a z^n` on the unit circle, as an operator on the whole space. -/
def monomialCharge (T Tbar : VirasoroField V) (n : ℤ) (a : ℂ) : Module.End ℂ V :=
  (charge T Tbar one_pos (analyticOnNhd_monomial one_pos n a)).toFun ∘ₗ
    LinearMap.id.codRestrict _ fun v => (charge_monomial T Tbar one_pos n a v).1

/-- Value. The charge of the vector field `a z^k` is `a L_{k-1} + conj(a) L̄_{k-1}`. -/
theorem monomialCharge_eq (T Tbar : VirasoroField V) (k : ℤ) (a : ℂ) :
    monomialCharge T Tbar k a = a • T.mode (k - 1) + conj a • Tbar.mode (k - 1) :=
  LinearMap.ext fun v => (charge_monomial T Tbar one_pos k a v).2

/-- Value. The vector field `z^{n+1}` has charge `L_n + L̄_n`: the holomorphic part of the charge
is the mode `L_n`. -/
theorem monomialCharge_one (T Tbar : VirasoroField V) (n : ℤ) :
    monomialCharge T Tbar (n + 1) 1 = T.mode n + Tbar.mode n := by
  rw [monomialCharge_eq, map_one, one_smul, one_smul, add_sub_cancel_right]

/-- Value. The vector field `i z^{n+1}` has charge `i (L_n - L̄_n)`. -/
theorem monomialCharge_I (T Tbar : VirasoroField V) (n : ℤ) :
    monomialCharge T Tbar (n + 1) Complex.I = Complex.I • (T.mode n - Tbar.mode n) := by
  rw [monomialCharge_eq, Complex.conj_I, add_sub_cancel_right, neg_smul, smul_sub, sub_eq_add_neg]

/-! ### The algebra of charges -/

/-- Property. When every mode of `T` commutes with every mode of `T̄`, the charges of the vector
fields `ξ = a z^{m+1}` and `η = b z^{n+1}` satisfy `Q_ξ Q_η - Q_η Q_ξ = Q_{ξ'η - ξη'} + central`:
here `ξ'η - ξη' = (m - n) a b z^{m+n+1}`, and the central term is
`(m³ - m) / 12 · (a b c + conj(a b) c̄)` for `m + n = 0`, with `c` and `c̄` the central charges of
`T` and `T̄`. -/
theorem monomialCharge_mul_monomialCharge_sub (T Tbar : VirasoroField V)
    (hcomm : ∀ m n, T.mode m * Tbar.mode n = Tbar.mode n * T.mode m) (m n : ℤ) (a b : ℂ) :
    monomialCharge T Tbar (m + 1) a * monomialCharge T Tbar (n + 1) b -
        monomialCharge T Tbar (n + 1) b * monomialCharge T Tbar (m + 1) a =
      monomialCharge T Tbar (m + n + 1) (((m - n : ℤ) : ℂ) * (a * b)) +
        (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 *
          (a * b * T.centralCharge + conj (a * b) * Tbar.centralCharge) else 0) •
          (1 : Module.End ℂ V) := by
  simp only [monomialCharge_eq, add_sub_cancel_right]
  have h1 := mode_mul_sub T m n
  have h2 := mode_mul_sub Tbar m n
  have h3 := hcomm m n
  have h4 := hcomm n m
  have key : (a • T.mode m + conj a • Tbar.mode m) * (b • T.mode n + conj b • Tbar.mode n) -
      (b • T.mode n + conj b • Tbar.mode n) * (a • T.mode m + conj a • Tbar.mode m) =
      (a * b) • (T.mode m * T.mode n - T.mode n * T.mode m) +
        (conj a * conj b) • (Tbar.mode m * Tbar.mode n - Tbar.mode n * Tbar.mode m) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h3, ← h4]
    module
  rw [key, h1, h2]
  by_cases hmn : m + n = 0
  · simp only [if_pos hmn, map_mul, map_intCast]
    module
  · simp only [if_neg hmn, map_mul, map_intCast]
    module

/-! ### The free boson with both chiralities -/

/-- Property. Multiples of the vacuum `1 ⊗ 1` of the free boson with both chiralities are equal
only for equal factors. -/
theorem smul_one_tmul_one_injective :
    Function.Injective fun c : ℂ => c • ((1 : Fock) ⊗ₜ[ℂ] (1 : Fock)) := by
  intro c c' h
  obtain ⟨ε, hε⟩ : ∃ ε : Fock →ₗ[ℂ] ℂ, ε 1 = 1 :=
    ⟨(MvPolynomial.aeval fun _ : ℕ => (0 : ℂ)).toLinearMap,
      map_one (MvPolynomial.aeval fun _ : ℕ => (0 : ℂ))⟩
  have h' := congrArg (fun t => TensorProduct.lid ℂ ℂ (TensorProduct.map ε ε t)) h
  simpa [hε] using h'

section FreeBoson

/-- The states of the free boson with both chiralities, with the discrete topology, in which a
series converges when almost all of its terms vanish. -/
local instance instTopologicalSpaceStates : TopologicalSpace (Fock ⊗[ℂ] Fock) := ⊥

local instance instDiscreteTopologyStates : DiscreteTopology (Fock ⊗[ℂ] Fock) := ⟨rfl⟩

local instance instIsTopologicalAddGroupStates : IsTopologicalAddGroup (Fock ⊗[ℂ] Fock) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

local instance instContinuousConstSMulStates : ContinuousConstSMul ℂ (Fock ⊗[ℂ] Fock) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

/-- Value. The dilation `ξ = z` has charge `L_0 + L̄_0`, the energy: on the vacuum of the free
boson with momenta `(μ, ν)` it is `(μ² + ν²) / 2`. -/
theorem freeBoson_charge_dilation_apply (μ ν : ℂ) :
    monomialCharge (freeBosonLeft μ) (freeBosonRight ν) 1 1 ((1 : Fock) ⊗ₜ[ℂ] (1 : Fock)) =
      ((μ ^ 2 + ν ^ 2) / 2) • ((1 : Fock) ⊗ₜ[ℂ] (1 : Fock)) := by
  have h := monomialCharge_one (freeBosonLeft μ) (freeBosonRight ν) 0
  rw [zero_add] at h
  rw [h]
  exact (freeBoson_mode_zero_add_sub_apply_one_tmul_one μ ν).1

/-- Value. The rotation `ξ = i z` has charge `i (L_0 - L̄_0)`, which is `i` times the spin: on
the vacuum of the free boson with momenta `(μ, ν)` it is `i (μ² - ν²) / 2`. -/
theorem freeBoson_charge_rotation_apply (μ ν : ℂ) :
    monomialCharge (freeBosonLeft μ) (freeBosonRight ν) 1 Complex.I
        ((1 : Fock) ⊗ₜ[ℂ] (1 : Fock)) =
      (Complex.I * ((μ ^ 2 - ν ^ 2) / 2)) • ((1 : Fock) ⊗ₜ[ℂ] (1 : Fock)) := by
  have h := monomialCharge_I (freeBosonLeft μ) (freeBosonRight ν) 0
  rw [zero_add] at h
  rw [h, LinearMap.smul_apply, (freeBoson_mode_zero_add_sub_apply_one_tmul_one μ ν).2, smul_smul]

/-- Value. The translation `ξ = 1` has charge `L_{-1} + L̄_{-1}`: it sends the vacuum of the free
boson with momenta `(μ, ν)` to `μ x₁ ⊗ 1 + ν 1 ⊗ x₁`. -/
theorem freeBoson_charge_translation_apply (μ ν : ℂ) :
    monomialCharge (freeBosonLeft μ) (freeBosonRight ν) 0 1 ((1 : Fock) ⊗ₜ[ℂ] (1 : Fock)) =
      μ • ((X 0 : Fock) ⊗ₜ[ℂ] (1 : Fock)) + ν • ((1 : Fock) ⊗ₜ[ℂ] (X 0 : Fock)) := by
  have h := monomialCharge_one (freeBosonLeft μ) (freeBosonRight ν) (-1)
  rw [neg_add_cancel] at h
  rw [h, LinearMap.add_apply, freeBosonLeft_mode_tmul, freeBosonRight_mode_tmul,
    L_neg_one_apply_one, L_neg_one_apply_one, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- Non-example. The charge is not complex-linear in the vector field: for the free boson with
momenta `(0, 1)` the charge of `i z` is not `i` times the charge of `z`. -/
theorem charge_I_smul_ne :
    monomialCharge (freeBosonLeft 0) (freeBosonRight 1) 1 Complex.I ≠
      Complex.I • monomialCharge (freeBosonLeft 0) (freeBosonRight 1) 1 1 := by
  intro h
  have h' := congrArg (fun A : Module.End ℂ (Fock ⊗[ℂ] Fock) => A ((1 : Fock) ⊗ₜ[ℂ] (1 : Fock))) h
  simp only [LinearMap.smul_apply, freeBoson_charge_rotation_apply,
    freeBoson_charge_dilation_apply, smul_smul] at h'
  have h2 := smul_one_tmul_one_injective h'
  norm_num at h2
  have h3 : (2 : ℂ) * Complex.I = 0 := by linear_combination (-2 : ℂ) * h2
  simp at h3

/-- Value. A vector field with infinitely many powers, holomorphic on the disc: its charge sends
the vacuum of the free boson to `ξ_0 L_{-1} + ξ_1 L_0` and the conjugate terms, since the modes of
positive index kill the vacuum and the coefficients of negative index vanish. -/
theorem freeBoson_charge_disc_apply (μ ν : ℂ) {ξ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hξ : AnalyticOnNhd ℂ ξ (Metric.closedBall 0 r)) :
    ∃ h, charge (freeBosonLeft μ) (freeBosonRight ν) hr
        (hξ.mono Metric.sphere_subset_closedBall) ⟨(1 : Fock) ⊗ₜ[ℂ] (1 : Fock), h⟩ =
      ∑ k ∈ ({0, 1} : Finset ℤ), (charge.laurentCoeff ξ r k •
          (freeBosonLeft μ).mode (k - 1) ((1 : Fock) ⊗ₜ[ℂ] (1 : Fock)) +
        conj (charge.laurentCoeff ξ r k) •
          (freeBosonRight ν).mode (k - 1) ((1 : Fock) ⊗ₜ[ℂ] (1 : Fock))) := by
  refine charge_apply_eq_sum _ _ hr _ _ _ fun k hk => ?_
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rcases lt_or_ge k 0 with hk0 | hk0
  · exact .inl (laurentCoeff_eq_zero_of_neg hr (fun z hz => (hξ z hz).differentiableAt) hk0)
  · have hpos : 0 < k - 1 := by omega
    right
    rw [freeBosonLeft_mode_tmul, freeBosonRight_mode_tmul, L_apply_one_of_pos μ hpos,
      L_apply_one_of_pos ν hpos, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    exact ⟨rfl, rfl⟩

end FreeBoson

/-! ### Unitary theories -/

/-- Property. On a space with an inner product for which `L_n` and `L_{-n}` are adjoint to each
other, and likewise `L̄_n` and `L̄_{-n}`, the adjoint of the charge of `a z^k` is the charge of
`conj(a) z^{2-k}`.  So the charge of the dilation `z` is self-adjoint, and that of the rotation
`i z` is anti-self-adjoint. -/
theorem inner_monomialCharge_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T Tbar : VirasoroField H)
    (hT : ∀ (n : ℤ) (v w : H), inner ℂ (T.mode n v) w = inner ℂ v (T.mode (-n) w))
    (hTbar : ∀ (n : ℤ) (v w : H), inner ℂ (Tbar.mode n v) w = inner ℂ v (Tbar.mode (-n) w))
    (k : ℤ) (a : ℂ) (v w : H) :
    inner ℂ (monomialCharge T Tbar k a v) w =
      inner ℂ v (monomialCharge T Tbar (2 - k) (conj a) w) := by
  have e : 2 - k - 1 = -(k - 1) := by ring
  rw [monomialCharge_eq, monomialCharge_eq, e]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, hT, hTbar, Complex.conj_conj]

end VirasoroChargeSanity

end
