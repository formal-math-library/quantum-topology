import Canon.AlgebraicTopology.ComplexOriented.ComplexCobordism
import Canon.RingTheory.FormalGroup.Logarithm.Sanity

section

noncomputable section

open CategoryTheory Limits Opposite TopPair SequentialPrespectrum

/-- An idempotent `P` has rank `tr P`. -/
theorem rank_eq_trace_of_mul_self {k : ℕ} (P : Matrix (Fin k) (Fin k) ℂ) (h : P * P = P) :
    (P.rank : ℂ) = P.trace := by
  have he : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = _
    rw [← Matrix.toLin'_mul, h]
  rw [Matrix.rank, ← Matrix.trace_toLin'_eq,
    (LinearMap.IsIdempotentElem.isProj_range _ he).trace]
  rfl

/-- `tr (P ⊕ c) = tr P + c`. -/
theorem trace_blockExtend {k : ℕ} (P : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) :
    (blockExtend P c).trace = P.trace + c := by
  simp [Matrix.trace, blockExtend, Fin.sum_univ_castSucc]

/-- `(P ⊕ c)(Q ⊕ d) = PQ ⊕ cd`. -/
theorem blockExtend_mul {k : ℕ} (P Q : Matrix (Fin k) (Fin k) ℂ) (c d : ℂ) :
    blockExtend P c * blockExtend Q d = blockExtend (P * Q) (c * d) := by
  rw [blockExtend, blockExtend, blockExtend, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]
  congr 2 <;> simp
  ext i j
  simp [Matrix.mul_apply]

/-- `ℂPᴺ ⊂ ℂPᴺ⁺¹`, `P ↦ P ⊕ 0` (`blockExtend · 0`). -/
def projectiveIncl (N : ℕ) : C(grassmannian ℂ 1 (N + 1), grassmannian ℂ 1 (N + 1 + 1)) where
  toFun P := ⟨blockExtend P.1 0,
    Matrix.IsHermitian.submatrix (Matrix.IsHermitian.fromBlocks P.2.1 (by simp)
      (by ext i j; simp)) _,
    by rw [blockExtend_mul, P.2.2.1, mul_zero],
    Nat.cast_injective (R := ℂ) (by
      rw [rank_eq_trace_of_mul_self _ (by rw [blockExtend_mul, P.2.2.1, mul_zero]),
        trace_blockExtend, add_zero, ← rank_eq_trace_of_mul_self _ P.2.2.1, P.2.2.2])⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold blockExtend
    fun_prop

namespace FormalGroup

/-- `αt⁻¹(X) = X + t₁X² + t₂X³ + ⋯` has no constant term and `t₀ = 1`. -/
theorem universalIsoSeriesInv_coeff_zero_one :
    PowerSeries.coeff 0 universalIsoSeriesInv = 0 ∧
      PowerSeries.coeff 1 universalIsoSeriesInv = 1 := by
  simp [universalIsoSeriesInv]

/-- The coefficient of `X³` in `αt⁻¹(X)` is `t₂` (not `t₃`). -/
theorem universalIsoSeriesInv_coeff_three :
    PowerSeries.coeff 3 universalIsoSeriesInv = MvPolynomial.X 2 := by
  rw [universalIsoSeriesInv, PowerSeries.coeff_mk, dif_pos (by norm_num)]
  all_goals rfl

/-- `αt` is strict, `αt(X) = X + ⋯`. -/
theorem coeff_one_universalIsoSeries : PowerSeries.coeff 1 universalIsoSeries = 1 := by
  have key : ∀ (a : MvPolynomial ℕ+ ℤ) (ha : IsUnit a), a = 1 →
      (↑ha.unit⁻¹ : MvPolynomial ℕ+ ℤ) = 1 := by
    rintro a ha rfl
    exact (one_mul _).symm.trans ha.mul_val_inv
  rw [universalIsoSeries, PowerSeries.coeff_one_substInvOfIsUnit]
  exact key _ _ (universalIsoSeriesInv_coeff_zero_one).2

/-- `αt(X) = X - t₁X² + ⋯`, the `X²`-coefficient is `-t₁` (the sign of `rt`). -/
theorem coeff_two_universalIsoSeries :
    PowerSeries.coeff 2 universalIsoSeries = -MvPolynomial.X 1 := by
  let _ := (show IsUnit (PowerSeries.coeff 1 universalIsoSeriesInv) from
    universalIsoSeriesInv_coeff_zero_one.2 ▸ isUnit_one).invertible
  have h1 : ⅟(PowerSeries.coeff 1 universalIsoSeriesInv) = 1 :=
    invOf_eq_right_inv (by rw [mul_one]; exact universalIsoSeriesInv_coeff_zero_one.2)
  rw [universalIsoSeries, PowerSeries.substInvOfIsUnit_eq_substInv]
  simp [PowerSeries.substInv, PowerSeries.substInvFun, Fin.sum_univ_two, h1]
  rw [universalIsoSeriesInv, PowerSeries.coeff_mk, dif_pos le_rfl]
  rfl

/-- `αt(X) = X - t₁X² + (2t₁² - t₂)X³ + ⋯`; the `t₁²`-coefficient of the `X³`-coefficient is
the Catalan number `C₂ = 2` (`αt(X)` has `t₁ᵐ X^{m+1}`-coefficient `(-1)ᵐ Cₘ`). -/
theorem coeff_single_one_two_coeff_three_universalIsoSeries :
    MvPolynomial.coeff (Finsupp.single 1 2) (PowerSeries.coeff 3 universalIsoSeries) = 2 := by
  let _ := (show IsUnit (PowerSeries.coeff 1 universalIsoSeriesInv) from
    universalIsoSeriesInv_coeff_zero_one.2 ▸ isUnit_one).invertible
  have h1 : ⅟(PowerSeries.coeff 1 universalIsoSeriesInv) = 1 :=
    invOf_eq_right_inv (by rw [mul_one]; exact universalIsoSeriesInv_coeff_zero_one.2)
  rw [universalIsoSeries, PowerSeries.substInvOfIsUnit_eq_substInv]
  simp [PowerSeries.substInv, PowerSeries.substInvFun, Fin.sum_univ_three, Fin.sum_univ_two, h1]
  have hQ : (PowerSeries.X + -(PowerSeries.C (PowerSeries.coeff 2 universalIsoSeriesInv) *
      PowerSeries.X ^ 2) : PowerSeries (MvPolynomial ℕ+ ℤ)) = PowerSeries.X *
        (1 - PowerSeries.C (PowerSeries.coeff 2 universalIsoSeriesInv) * PowerSeries.X) := by
    ring
  rw [hQ, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)),
    finsum_eq_sum_of_support_subset (s := Finset.range 4)]
  · simp [Finset.sum_range_succ, mul_pow, PowerSeries.coeff_X_pow_mul', sub_eq_add_neg,
      add_pow_two, PowerSeries.coeff_one]
    have hc2 : PowerSeries.coeff 2 universalIsoSeriesInv = MvPolynomial.X 1 := by
      rw [universalIsoSeriesInv, PowerSeries.coeff_mk, dif_pos le_rfl]
      rfl
    simp [two_mul, ← map_pow, hc2,
      universalIsoSeriesInv_coeff_three, MvPolynomial.coeff_X]
    rw [if_neg (by rw [Finsupp.single_eq_single_iff]; decide),
      show (MvPolynomial.X 1 * (-MvPolynomial.X 1 + -MvPolynomial.X 1) : MvPolynomial ℕ+ ℤ) =
        MvPolynomial.C (-2) * MvPolynomial.X 1 ^ 2 by simp only [map_neg, map_ofNat]; ring,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, if_pos rfl]
    norm_num
  · intro d hd
    by_contra h
    refine hd ?_
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h
    simp only [mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (show ¬d ≤ 3 by omega), smul_zero]

/-- Characterisation: `αt` is the compositional inverse of `αt⁻¹`, `αt⁻¹(αt(X)) = X` (so `αt(X) =
X - t₁X² + ⋯`, not `αt⁻¹` itself). -/
theorem universalIsoSeriesInv_subst_universalIsoSeries :
    universalIsoSeriesInv.subst universalIsoSeries = PowerSeries.X :=
  PowerSeries.subst_substInvOfIsUnit_right _ (by simp [universalIsoSeriesInv]) _

/-- For the additive law (`f = X`) the modified logarithm is `αt⁻¹(X) = Σ t_{i-1} Xⁱ`. -/
theorem modifiedLog_X : modifiedLog (PowerSeries.X : PowerSeries ℤ) = universalIsoSeriesInv := by
  ext m : 1
  rw [modifiedLog, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [universalIsoSeriesInv]
  rw [Finset.sum_eq_single m]
  · simp [Nat.div_self hm, MvPolynomial.map_id]
  · intro d hd hdm
    have hd' := Nat.dvd_of_mem_divisors hd
    have : m / d ≠ 1 := fun h => hdm (Nat.eq_of_dvd_of_div_eq_one hd' h)
    simp [PowerSeries.coeff_X, this]
  · intro h
    exact absurd (Nat.mem_divisors_self m hm.ne') h

/-- `mog(X + X²)` has `X⁴`-coefficient `f₂T₂² + f₁T₄ = t₁² + t₃` (so `f(TᵢXⁱ)`, not
`Tᵢ f(Xⁱ)`). -/
theorem coeff_four_modifiedLog :
    PowerSeries.coeff 4 (modifiedLog (PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ)) =
      MvPolynomial.X 1 ^ 2 + MvPolynomial.X 3 := by
  rw [modifiedLog, PowerSeries.coeff_mk, show Nat.divisors 4 = {1, 2, 4} from by decide]
  simp [universalIsoSeriesInv, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, MvPolynomial.map_id]

/-- For `f = X`, `α_{U,T} = αt` (`mog = αt⁻¹`, so `mog⁻¹(X) = αt(X)`). -/
theorem universalIsoUT_X :
    universalIsoUT (PowerSeries.X : PowerSeries ℤ) PowerSeries.coeff_one_X =
      universalIsoSeries := by
  rw [universalIsoUT, universalIsoSeries, PowerSeries.map_X, PowerSeries.X_subst]
  congr 1
  exact modifiedLog_X

/-- Characterisation: `α_{U,T}` is strict, `α_{U,T}(X) = X + ⋯`, for every `f = X + ⋯`. -/
theorem coeff_one_universalIsoUT {B : Type} [CommRing B] (f : PowerSeries B)
    (h0 : PowerSeries.constantCoeff f = 0) (hf : PowerSeries.coeff 1 f = 1) :
    PowerSeries.coeff 1 (universalIsoUT f hf) = 1 := by
  have hc : PowerSeries.constantCoeff (PowerSeries.map (MvPolynomial.C (σ := ℕ+)) f) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]
  have key : ∀ (a : MvPolynomial ℕ+ B) (ha : IsUnit a), a = 1 →
      (↑ha.unit⁻¹ : MvPolynomial ℕ+ B) = 1 := by
    rintro a ha rfl
    exact (one_mul _).symm.trans ha.mul_val_inv
  rw [universalIsoUT, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hc),
    finsum_eq_single _ 1]
  · rw [pow_one, PowerSeries.coeff_one_substInvOfIsUnit, PowerSeries.coeff_map, hf, map_one,
      smul_eq_mul, mul_one]
    exact key _ _ (by simp [modifiedLog, hf, universalIsoSeriesInv])
  · intro d hd
    rcases Nat.lt_or_gt_of_ne hd with h | h
    · obtain rfl : d = 0 := by omega
      simp
    · rw [PowerSeries.coeff_of_lt_order (φ := PowerSeries.map MvPolynomial.C f ^ d) 1, smul_zero]
      exact lt_of_lt_of_le (by exact_mod_cast h)
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hc)

/-- For `f = X` (`mog = αt⁻¹`) the law `F_{U,T}(X, Y) = X + Y - 2t₁XY + ⋯`. -/
theorem coeff_XY_modifiedLaw_X :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) (modifiedLaw
      (PowerSeries.X : PowerSeries ℤ) PowerSeries.coeff_one_X).toFormalGroup.toPowerSeries =
        -2 * MvPolynomial.X 1 := by
  have hg : modifiedLog (PowerSeries.X : PowerSeries ℤ) = universalIsoSeriesInv := modifiedLog_X
  have h0 : (universalIsoSeriesInv).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact universalIsoSeriesInv_coeff_zero_one.1
  have h1 := universalIsoSeriesInv_coeff_zero_one.2
  have hu : IsUnit (PowerSeries.coeff 1 universalIsoSeriesInv) := h1 ▸ isUnit_one
  unfold modifiedLaw
  simp only [hg]
  rw [FormalGroup.Sanity.ofLogarithm_toPowerSeries _ h0 h1 hu]
  set g := universalIsoSeriesInv
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hne : ∀ i : Fin 2, e ≠ Finsupp.single i (e i) := by
    intro i h
    have := DFunLike.congr_fun h (1 - i)
    fin_cases i <;> simp [e] at this
  have hX : ∀ (i : Fin 2) (m : ℕ), MvPowerSeries.coeff e
      (g.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) (MvPolynomial ℕ+ ℤ)) ^ m) = 0 := by
    intro i m
    rw [← PowerSeries.subst_pow (PowerSeries.HasSubst.X i), PowerSeries.coeff_subst_single,
      if_neg (hne i)]
  have hc : ∀ i : Fin 2, MvPowerSeries.constantCoeff
      (g.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) (MvPolynomial ℕ+ ℤ))) = 0 :=
    fun i => PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) g h0
  set S := g.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (MvPolynomial ℕ+ ℤ)) +
    g.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (MvPolynomial ℕ+ ℤ))
  have hS : MvPowerSeries.constantCoeff S = 0 := by rw [map_add, hc, hc, _root_.add_zero]
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hS),
    finsum_eq_single _ 2]
  · have hmid := PowerSeries.coeff_subst_X_zero_subst_mul_X_one g e
    have h2 : S ^ 2 =
        g.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (MvPolynomial ℕ+ ℤ)) ^ 2 +
        2 * (g.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (MvPolynomial ℕ+ ℤ)) *
          g.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (MvPolynomial ℕ+ ℤ))) +
        g.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (MvPolynomial ℕ+ ℤ)) ^ 2 := by ring
    rw [h2, map_add, map_add, hX, hX, two_mul, map_add, hmid]
    show PowerSeries.coeff 2 universalIsoSeries • _ = _
    rw [coeff_two_universalIsoSeries]
    simp [e, h1]
    ring
  · intro d hd
    rcases Nat.lt_trichotomy d 2 with h | h | h
    · interval_cases d
      · simp [MvPowerSeries.coeff_one, e]
      · rw [pow_one, map_add, ← pow_one (g.subst _), hX, ← pow_one (g.subst _), hX,
          _root_.add_zero, smul_zero]
    · exact absurd h hd
    · rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
      refine lt_of_lt_of_le ?_ (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d hS)
      have : (e.degree : ℕ∞) = 2 := by simp [e]
      rw [this]
      exact_mod_cast h

end FormalGroup

namespace ComplexCobordismTheory

/-- `deg tᵢ = -2i`: the weight of `tᵢ` is `i` (not `1`). -/
theorem indexWeight_single (i : ℕ+) : indexWeight (Finsupp.single i 1) = i := by
  simp [Finsupp.weight_single]

/-- `|t₁t₂| = 1 + 2 = 3` (not the number of variables, `2`). -/
theorem indexWeight_single_one_add_single_two :
    indexWeight (Finsupp.single 1 1 + Finsupp.single 2 1) = 3 := by
  rw [map_add, indexWeight_single, indexWeight_single]
  rfl

end ComplexCobordismTheory

/-- The point `[eᵢ] ∈ ℂP¹`, the projection `diag(eᵢ)` onto the `i`-th axis. -/
def axisLine (i : Fin 2) : grassmannian ℂ 1 2 := by
  classical
  exact ⟨Matrix.diagonal (Pi.single i 1), Matrix.isHermitian_diagonal_iff.2 fun j => by
    rw [Pi.single_apply]; split_ifs <;> simp, by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext j; rw [Pi.single_apply]; split_ifs <;> simp,
    by rw [Matrix.rank_diagonal, Fintype.card_eq_one_iff]
       exact ⟨⟨i, by simp⟩, fun ⟨j, hj⟩ => Subtype.ext (by
         by_contra h; exact hj (by simp [h]))⟩⟩

/-- `([1 : 0], [0 : 1]) ∈ H_{1,1}` (`x₀y₀ + x₁y₁ = 0`). -/
theorem axisLine_mem_milnorHypersurface : (axisLine 0, axisLine 1) ∈ milnorHypersurface 1 1
    := by
  change _ = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisLine, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, Pi.single_apply]

/-- Non-instance: `([1 : 0], [1 : 0]) ∉ H_{1,1}` (`x₀y₀ = 1`). -/
theorem axisLine_not_mem_milnorHypersurface :
    (axisLine 0, axisLine 0) ∉ milnorHypersurface 1 1 := by
  intro h
  change _ = 0 at h
  have := congrFun (congrFun h 0) 0
  simp [axisLine, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, Pi.single_apply] at this

/-- The point `[1 : i] ∈ ℂP¹`, the projection `vv*/2`, `v = (1, i)`. -/
def lineOneI : grassmannian ℂ 1 2 :=
  have h : !![1 / 2, -Complex.I / 2; Complex.I / 2, 1 / 2] *
      !![1 / 2, -Complex.I / 2; Complex.I / 2, 1 / 2] =
        !![1 / 2, -Complex.I / 2; Complex.I / 2, (1 : ℂ) / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  ⟨_, by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply], h,
    by
      refine Nat.cast_injective (R := ℂ) ((rank_eq_trace_of_mul_self _ h).trans ?_)
      rw [Matrix.trace_fin_two]
      norm_num⟩

/-- `([1 : i], [1 : i]) ∈ H_{1,1}` (`1 · 1 + i · i = 0`); it fails for `Σx Σy`
(`(1 + i)² = 2i`) and for the Hermitian form `Σ x̄ᵢ yᵢ` (`1 + 1 = 2`). -/
theorem lineOneI_mem_milnorHypersurface : (lineOneI, lineOneI) ∈ milnorHypersurface 1 1 := by
  change _ = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lineOneI, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]

end
end
