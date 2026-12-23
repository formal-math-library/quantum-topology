import Canon.Bridge.Proofs.Cluster.ThetaScattering.Main
import Canon.Lemmas.Cluster.Scattering.NonnegLineSum

/-!
# Non-negativity of transported monomials

For a compatible pair with `Λ * B` the inclusion, let the wall functions of the quantum diagram of
the seed over the integral Laurent polynomials have non-negative coefficients at `v = 1`. Then the
monomials with non-negative exponents at the exchangeable indices, transported to any integer
point, have integral coefficients that are non-negative at `v = 1`: such a coefficient is a sum
over broken lines that end at a generic point with the same signs.

## Main statements

* `Cluster.IsScalarCompatible.exists_laurentHom_eq_coeff_transportFamily`.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open scoped LaurentPolynomial
open Canon.QuantumSeed (qUnit seriesPairing seriesOne seriesMul IsScatteringSeries IsThetaSeries
  leftFactor middleFactor rightFactor isFactorizationAt_factors seriesMul_apply_eq_zero
  seriesMul_zero_apply seriesMul_assoc isThetaSeries_one existsUnique_isScatteringSeries)

/-- The value of an integral Laurent polynomial at `1`. -/
abbrev evalOne : ℤ[T;T⁻¹] →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- A real point on no rational hyperplane with the signs of an integer point on the degrees up to
`ν`, positive where that point vanishes. -/
theorem exists_isGenericOn_zero_sign (x : ι → ℤ) (ν : ex →₀ ℕ) :
    ∃ z : ι → ℝ, IsGenericOn 0 z ∧ ∀ p ≤ ν, p ≠ 0 →
      (wallHeight p x < 0 → intPairing (wallNormal p) z < 0) ∧
      (0 ≤ wallHeight p x → 0 < intPairing (wallNormal p) z) := by
  classical
  set δ : ℝ := ((ν.degree : ℝ) + 1)⁻¹ with hδ
  set u : ι → ℤ := fun i => if i ∈ ex then 1 else 0 with hu
  set y : ι → ℝ := (fun i => (x i : ℝ)) + δ • fun i => (u i : ℝ) with hy
  have hpos : 0 < δ := inv_pos.2 (by positivity)
  have hval : ∀ p : ex →₀ ℕ,
      intPairing (wallNormal p) y = (wallHeight p x : ℝ) + δ * p.degree := by
    intro p
    rw [hy, intPairing_wallNormal_add_smul, intPairing_wallNormal_intCast]
    congr 2
    rw [show wallHeight p u = (p.degree : ℤ) from ?_]
    · norm_cast
    rw [wallHeight, dotProduct, Finsupp.degree_eq_sum, Nat.cast_sum,
      ← Finset.sum_subset (Finset.subset_univ ex) (fun i _ hi => by simp [hu, hi]),
      ← Finset.sum_coe_sort ex]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wallNormal_coe]
    simp [hu]
  let U : Set (ι → ℝ) := ⋂ p ∈ ((Finset.Iic ν).erase 0 : Finset (ex →₀ ℕ)),
    {z | 0 < (if wallHeight p x < 0 then -1 else 1 : ℝ) * intPairing (wallNormal p) z}
  have hUopen : IsOpen U := isOpen_biInter_finset fun p _ => by
    refine isOpen_lt continuous_const (Continuous.mul continuous_const ?_)
    show Continuous fun z : ι → ℝ => ∑ i, (wallNormal p i : ℝ) * z i
    fun_prop
  have hyU : y ∈ U := by
    refine Set.mem_iInter₂.2 fun p hp => ?_
    obtain ⟨hp0, hp⟩ := Finset.mem_erase.1 hp
    have hd1 : δ * p.degree < 1 := by
      rw [hδ, inv_mul_lt_one₀ (by positivity)]
      exact_mod_cast Nat.lt_succ_of_le (Finsupp.degree_mono (Finset.mem_Iic.1 hp))
    have hd0 : 0 < δ * p.degree := mul_pos hpos (Nat.cast_pos.2
      (Nat.pos_of_ne_zero fun h0 => hp0 ((Finsupp.degree_eq_zero_iff p).1 h0)))
    rw [Set.mem_ofPred_eq, hval]
    split_ifs with hs
    · have : (wallHeight p x : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hs
      linarith
    · have : (0 : ℝ) ≤ wallHeight p x := Int.cast_nonneg (not_lt.1 hs)
      linarith
  obtain ⟨z, hzU, hz⟩ :=
    exists_isGenericOn_nhds 0 (intPairing_zero_left y) (hUopen.mem_nhds hyU)
  refine ⟨z, hz, fun p hp hp0 => ?_⟩
  have h := Set.mem_iInter₂.1 hzU p (Finset.mem_erase.2 ⟨hp0, Finset.mem_Iic.2 hp⟩)
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · rw [Set.mem_ofPred_eq, if_pos hs] at h
    linarith
  · rw [Set.mem_ofPred_eq, if_neg hs.not_gt] at h
    linarith

variable [DecidableEq ι] {B : Matrix ι ex ℤ} {Λ : Matrix ι ι ℤ}

namespace IsScalarCompatible

/-- A monomial with non-negative exponents at the exchangeable indices, transported to an integer
point, has integral coefficients that are non-negative at `v = 1` when the wall functions of the
diagram of the seed are. -/
theorem exists_laurentHom_eq_coeff_transportFamily (h : IsScalarCompatible B Λ 1)
    {v : ℤ[T;T⁻¹]ˣ} (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    {𝔇 : ScatteringDiagram B ℤ[T;T⁻¹]} (h𝔇 : 𝔇.IsQuantumClusterDiagram v)
    (hpos : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → ∀ N j : ℕ, j * n.degree ≤ N →
        0 ≤ evalOne (PowerSeries.coeff j (𝔇.wallProductAt N y)))
    {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : IsScatteringSeries B Λ g) {m : ι → ℤ}
    (hm : ∀ j : ex, 0 ≤ m j) (x : ι → ℤ) (ν : ex →₀ ℕ) :
    ∃ P : ℤ[T;T⁻¹], 0 ≤ evalOne P ∧ laurentHom P =
      MvPowerSeries.coeff ν (transportFamily B Λ (leftFactor B Λ x g) seriesOne m) := by
  classical
  obtain ⟨z, hz, hsign⟩ := exists_isGenericOn_zero_sign x ν
  have hone : evalOne (v : ℤ[T;T⁻¹]) = 1 := by
    rw [hv, evalOne, LaurentPolynomial.eval₂_T]
    simp
  refine ⟨𝔇.lineSum v m z ν, 𝔇.map_lineSum_nonneg h.skew evalOne hone hpos m ν z
    (hz.isArrivalPoint _), ?_⟩
  have hq : Units.map laurentHom.toMonoidHom v = qUnit ^ (1 : ℤ) := by
    simpa using map_laurentHom_pow hv 1
  have hP : IsThetaSeries B Λ m seriesOne := isThetaSeries_one B Λ h.2.1 fun j => by
    rw [h.seriesPairing_eq, one_mul]
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : i ∈ ex
    · have := wallNormal_coe (Finsupp.single j 1) ⟨i, hi⟩
      simp only at this
      rw [this]
      rcases eq_or_ne j ⟨i, hi⟩ with rfl | hne
      · simpa using hm ⟨i, hi⟩
      · simp [Finsupp.single_eq_of_ne' hne]
    · simp [wallNormal_of_notMem _ hi]
  rw [h.map_lineSum_eq_transportedTheta hg hP hq
    (fun n hn y hy N j hj => h.map_coeff_wallProductAt hg hq h𝔇 hn hy hj)
    (hz.isArrivalPoint _) (hz.isBehind_self _ _)]
  have hf := isFactorizationAt_factors B Λ x hg.1
  refine h.transportedTheta_eq hg.1 hf.left_zero
    (c := seriesMul B Λ (middleFactor B Λ x g) (rightFactor B Λ x g))
    (by rw [seriesMul_zero_apply, hf.middle_zero, hf.right_zero, one_mul])
    (fun p hp h0 hne => (hsign p hp h0).1 ((h.seriesPairing_neg_iff _ _).1 (hf.left_neg p h0 hne)))
    (fun p hp h0 hne => (hsign p hp h0).2 ?_)
    (fun p _ => by rw [congrFun hf.eq_mul p, seriesMul_assoc]) le_rfl
  by_contra hcon
  refine hne (seriesMul_apply_eq_zero B Λ (s := fun i => 0 ≤ wallHeight i x)
    (fun i i' hi hi' => ?_) (fun i _ hi0 hne' => ?_) (fun i _ hi0 hne' => ?_) h0 hcon)
  · rw [← Int.cast_nonneg_iff (R := ℝ), ← intPairing_wallNormal_intCast,
      intPairing_wallNormal_degree_add, intPairing_wallNormal_intCast,
      intPairing_wallNormal_intCast]
    exact add_nonneg (Int.cast_nonneg hi) (Int.cast_nonneg hi')
  · exact ((h.seriesPairing_eq_zero_iff _ _).1 (hf.middle_eq i hi0 hne')).ge
  · exact ((h.seriesPairing_pos_iff _ _).1 (hf.right_pos i hi0 hne')).le

end IsScalarCompatible

end Cluster
