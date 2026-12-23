import Canon.Lemmas.ComplementaryLemmas.Screening.GaugeSeries
import Canon.Lemmas.Cluster.Scattering.ConsistentFamily
import Canon.Published3.Cluster.WallDerivation

/-!
# The group elements of walls

The wall of a scattering diagram carries an element of the group `exp (∑ j > 0, k z ^ p*(j n₀)
∂_(j n₀))` of automorphisms, and the library records this element by the wall function `f`, which
gives the automorphism `z ^ m ↦ z ^ m * f ^ ⟨n₀, m⟩`. Over the rational numbers these automorphisms
are the exponentials of the elements of the Lie algebra, each of exactly one.

## Main results

* `Cluster.IsParallelExp`: exponentials of elements of the completed Lie algebra of one normal.
* `Cluster.Wall.existsUnique_isParallelExp`: the automorphism of a wall is the exponential of
  exactly one element.
* `Cluster.Wall.existsUnique_wall_isParallelExp`: every such exponential is the automorphism of
  exactly one wall function.
-/

open Matrix Finset PowerSeries ComplementaryLemmas.Screening

noncomputable section

namespace Cluster

section Exponential

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- A series without constant term is the integral of its derivative. -/
theorem negIntegral_neg_derivative {h : A⟦X⟧} (h0 : constantCoeff h = 0) :
    negIntegral (-d⁄dX A h) = h := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_negIntegral,
      coeff_zero_eq_constantCoeff_apply, h0]
  · have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
    rw [negIntegral, coeff_mk, map_neg, smul_neg, neg_neg, Nat.add_sub_cancel, coeff_derivative,
      ← Nat.cast_succ, mul_comm, ← map_natCast (algebraMap ℚ A), ← Algebra.smul_def, smul_smul,
      inv_mul_cancel₀ hn, one_smul]

/-- The exponential `f` of `h` is the solution of `f' = h' f` with the constant term `1`. -/
theorem exp_subst_eq_iff {h : A⟦X⟧} (h0 : constantCoeff h = 0) (f : A⟦X⟧) :
    (exp A).subst h = f ↔ d⁄dX A f = d⁄dX A h * f ∧ constantCoeff f = 1 := by
  rw [eq_comm, ← negIntegral_neg_derivative h0, eq_exp_subst_iff, negIntegral_neg_derivative h0,
    neg_mul, neg_neg]

theorem exp_subst_nsmul {h : A⟦X⟧} (h0 : constantCoeff h = 0) (n : ℕ) :
    (exp A).subst (n • h) = (exp A).subst h ^ n := by
  obtain ⟨h₁, h₂⟩ := (exp_subst_eq_iff h0 _).1 rfl
  refine (exp_subst_eq_iff (by rw [map_nsmul, h0, smul_zero]) _).2
    ⟨?_, by rw [map_pow, h₂, one_pow]⟩
  rcases n with _ | n
  · simp
  · rw [Derivation.leibniz_pow, h₁, map_nsmul, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul,
      nsmul_eq_mul]
    ring

theorem exp_subst_neg_mul {h : A⟦X⟧} (h0 : constantCoeff h = 0) :
    (exp A).subst (-h) * (exp A).subst h = 1 := by
  obtain ⟨h₁, h₂⟩ := (exp_subst_eq_iff h0 _).1 rfl
  obtain ⟨h₃, h₄⟩ := (exp_subst_eq_iff (h := -h) (by rw [map_neg, h0, neg_zero]) _).1 rfl
  refine ((exp_subst_eq_iff (map_zero _) _).2 ⟨?_, ?_⟩).symm.trans
    ((exp_subst_eq_iff (map_zero _) _).2 ⟨?_, ?_⟩)
  · rw [Derivation.leibniz, h₁, h₃, smul_eq_mul, smul_eq_mul, map_neg, map_zero]
    ring
  · rw [map_mul, h₂, h₄, one_mul]
  · simp
  · simp

theorem coeff_exp_subst {h : A⟦X⟧} (h0 : constantCoeff h = 0) {e N : ℕ} (he : e ≤ N) :
    coeff e ((exp A).subst h) =
      ∑ i ∈ range (N + 1), (i.factorial : ℚ)⁻¹ • coeff e (h ^ i) := by
  rw [coeff_subst' (.of_constantCoeff_zero' h0), finsum_eq_finsetSum_of_support_subset]
  · refine sum_congr rfl fun i _ => ?_
    rw [coeff_exp, one_div, algebraMap_smul]
  · intro i hi
    rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    by_contra! hN
    refine hi ?_
    have h₁ : X ^ i ∣ h ^ i := pow_dvd_pow_of_dvd (X_dvd_iff.2 h0) i
    change coeff i (exp A) • coeff e (h ^ i) = 0
    rw [X_pow_dvd_iff.1 h₁ e (by omega), smul_zero]

/-- Every series with constant term `1` is the exponential of exactly one series without one. -/
theorem existsUnique_exp_subst {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    ∃! c : ℕ → A, c 0 = 0 ∧ (exp A).subst (mk fun j => j * c j) = f := by
  have hg : f * invOfUnit f 1 = 1 := mul_invOfUnit f 1 (by rw [hf, Units.val_one])
  let h := negIntegral (-(d⁄dX A f * invOfUnit f 1))
  have h0 : constantCoeff h = 0 := constantCoeff_negIntegral _
  have hh : d⁄dX A h = d⁄dX A f * invOfUnit f 1 := by rw [derivative_negIntegral, neg_neg]
  refine ⟨fun j => (j : ℚ)⁻¹ • coeff j h, ⟨by simp, ?_⟩, fun c ⟨hc, e⟩ => ?_⟩
  · have hj : (mk fun j => j * ((j : ℚ)⁻¹ • coeff j h)) = h := by
      ext j
      rw [coeff_mk]
      rcases eq_or_ne j 0 with rfl | hj
      · rw [Nat.cast_zero, zero_mul, coeff_zero_eq_constantCoeff_apply, h0]
      · rw [← map_natCast (algebraMap ℚ A), ← Algebra.smul_def, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 hj), one_smul]
    rw [hj, exp_subst_eq_iff h0, hh, mul_assoc, mul_comm (invOfUnit f 1), hg, mul_one]
    exact ⟨rfl, hf⟩
  · have hc0 : constantCoeff (mk fun j => j * c j) = 0 := by simp
    have h₁ := ((exp_subst_eq_iff hc0 f).1 e).1
    have h₂ : (mk fun j => j * c j) = h := by
      rw [← negIntegral_neg_derivative hc0]
      simp only [h, h₁, mul_assoc, hg, mul_one]
    funext j
    rw [← h₂, coeff_mk]
    rcases eq_or_ne j 0 with rfl | hj
    · simpa using hc
    · rw [← map_natCast (algebraMap ℚ A), ← Algebra.smul_def, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hj), one_smul]

end Exponential

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {k : Type*} [CommRing k]

theorem wallFactor_one (f : k⟦X⟧) (s : ℤ) : wallFactor 1 f s = f ^ s.natAbs := by
  simp [wallFactor]

/-- The powers of an exponential are exponentials. -/
theorem crossingSeries_exp_subst [Algebra ℚ k] {h : k⟦X⟧} (h0 : constantCoeff h = 0) (s : ℤ) :
    crossingSeries 1 ((exp k).subst h) s (-1) = (exp k).subst (s • h) := by
  rw [crossingSeries, wallFactor_one]
  rcases lt_or_ge s 0 with hs | hs
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = -n := ⟨s.natAbs, by omega⟩
    have hn : constantCoeff (n • h) = 0 := by rw [map_nsmul, h0, smul_zero]
    rw [if_pos (sign_eq_neg_one_iff.2 hs).symm, Int.natAbs_neg, Int.natAbs_natCast,
      ← exp_subst_nsmul h0, neg_smul, natCast_zsmul]
    refine (left_inv_eq_right_inv (exp_subst_neg_mul hn) (mul_invOfUnit _ 1 ?_)).symm
    rw [((exp_subst_eq_iff hn _).1 rfl).2, Units.val_one]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    rw [if_neg fun h => hs.not_gt (sign_eq_neg_one_iff.1 h.symm), Int.natAbs_natCast,
      natCast_zsmul, exp_subst_nsmul h0]

section Derivation

open AddMonoidAlgebra

/-- The element `∑ j ≤ N, c j z ^ p*(j n) ∂_(j n)` of the Lie algebra of the seed. -/
def parallelDerivation (B : Matrix ι ex ℤ) (n : ex →₀ ℕ) (c : ℕ → k) (N : ℕ) :
    Derivation k (AddMonoidAlgebra k (ι → ℤ)) (AddMonoidAlgebra k (ι → ℤ)) :=
  ∑ j ∈ range (N + 1), c j • Published3.Cluster.wallDerivation k B fun i => ((j • n) i : ℤ)

omit [Fintype ι] in
theorem single_mul_pow (m a : ι → ℤ) (j : ℕ) :
    (single m 1 * single a 1 ^ j : AddMonoidAlgebra k (ι → ℤ)) = single (m + j • a) 1 := by
  rw [single_pow, one_pow, single_mul_single, one_mul]

theorem wallDerivation_nsmul_single (B : Matrix ι ex ℤ) (n : ex →₀ ℕ) (j : ℕ) (m : ι → ℤ) :
    Published3.Cluster.wallDerivation k B (fun i => ((j • n) i : ℤ)) (single m 1) =
      ((j * wallHeight n m : ℤ) : k) • (single m 1 * single (wallExponent B n) 1 ^ j) := by
  have h : B *ᵥ (fun i => ((j • n) i : ℤ)) = j • wallExponent B n := wallExponent_nsmul B j n
  rw [Published3.Cluster.wallDerivation, Derivation.smul_apply, eulerDerivation_single, smul_eq_mul,
    single_mul_single, one_mul, add_comm, h, single_mul_pow, smul_single', mul_one, wallHeight,
    dotProduct_wallNormal_eq, mul_sum]
  congr 1
  simp [mul_left_comm, mul_comm]

theorem parallelDerivation_single (B : Matrix ι ex ℤ) (n : ex →₀ ℕ) (c : ℕ → k) (N : ℕ)
    (m : ι → ℤ) : parallelDerivation B n c N (single m 1) =
      single m 1 * Polynomial.aeval (single (wallExponent B n) (1 : k))
        ((wallHeight n m : k) • trunc (N + 1) (mk fun j => j * c j)) := by
  have h (s : Finset ℕ) (D : ℕ → Derivation k (AddMonoidAlgebra k (ι → ℤ))
      (AddMonoidAlgebra k (ι → ℤ))) (x) : (∑ j ∈ s, D j) x = ∑ j ∈ s, D j x :=
    (congrFun (map_sum Derivation.coeFnAddMonoidHom D s) x).trans (Finset.sum_apply x s _)
  rw [parallelDerivation, h, trunc_apply, map_smul, map_sum, Nat.Ico_zero_eq_range, smul_sum,
    mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Derivation.smul_apply, wallDerivation_nsmul_single, Polynomial.aeval_monomial, coeff_mk,
    ← Algebra.smul_def, smul_smul, smul_smul, mul_smul_comm]
  congr 1
  push_cast
  ring

/-- The powers of an element of the Lie algebra multiply monomials by powers of one polynomial. -/
theorem parallelDerivation_iterate {B : Matrix ι ex ℤ} (hB : ∀ i j : ex, B i j = -B j i)
    (n : ex →₀ ℕ) (c : ℕ → k) (N : ℕ) (m : ι → ℤ) (i : ℕ) :
    (parallelDerivation B n c N)^[i] (single m 1) =
      single m 1 * Polynomial.aeval (single (wallExponent B n) (1 : k))
        (((wallHeight n m : k) • trunc (N + 1) (mk fun j => j * c j)) ^ i) := by
  have hx : parallelDerivation B n c N (single (wallExponent B n) 1) = 0 := by
    rw [parallelDerivation_single, wallHeight, wallExponent_dotProduct_wallNormal hB]
    simp
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, Derivation.map_aeval, hx, smul_zero,
      smul_zero, zero_add, parallelDerivation_single, smul_eq_mul, pow_succ, map_mul]
    ring

omit [Fintype ι] in
theorem single_mul_aeval_monomial (B : Matrix ι ex ℤ) (n : ex →₀ ℕ) (m : ι → ℤ) (j : ℕ) (a : k) :
    AddMonoidAlgebra.single m 1 *
      Polynomial.aeval (AddMonoidAlgebra.single (wallExponent B n) (1 : k))
        (Polynomial.monomial j a) = AddMonoidAlgebra.single (m + wallExponent B (j • n)) a := by
  rw [Polynomial.aeval_monomial, ← Algebra.smul_def, mul_smul_comm, single_mul_pow, smul_single',
    mul_one, wallExponent_nsmul]

theorem coeff_single_mul_aeval {B : Matrix ι ex ℤ} (hB : Function.Injective (wallExponent B))
    {n : ex →₀ ℕ} (hn : n ≠ 0) (m : ι → ℤ) (p : Polynomial k) (e : ℕ) :
    (AddMonoidAlgebra.single m 1 *
      Polynomial.aeval (AddMonoidAlgebra.single (wallExponent B n) (1 : k)) p).coeff
        (m + wallExponent B (e • n)) = p.coeff e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (Polynomial.aeval _), mul_add, coeff_add, Finsupp.add_apply, hp, hq,
      Polynomial.coeff_add]
  | monomial j a =>
    classical
    rw [single_mul_aeval_monomial, coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial]
    refine if_congr ?_ rfl rfl
    rw [add_right_inj, hB.eq_iff]
    exact (nsmul_injective_of_ne_zero hn).eq_iff

omit [Fintype ι] in
theorem coeff_single_mul_aeval_eq_zero {B : Matrix ι ex ℤ}
    (hB : Function.Injective (wallExponent B)) {n ν : ex →₀ ℕ} (hν : ∀ j : ℕ, ν ≠ j • n)
    (m : ι → ℤ) (p : Polynomial k) :
    (AddMonoidAlgebra.single m 1 *
      Polynomial.aeval (AddMonoidAlgebra.single (wallExponent B n) (1 : k)) p).coeff
        (m + wallExponent B ν) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (Polynomial.aeval _), mul_add, coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | monomial j a =>
    rw [single_mul_aeval_monomial, coeff_single, Finsupp.single_eq_of_ne]
    exact fun h => hν j (hB (add_left_cancel h))

variable [Algebra ℚ k]

/-- The map `Θ`, recorded by its values on monomials, is the **exponential** of the element
`u = ∑ j > 0, c j z ^ p*(j n) ∂_(j n)` of the completed Lie algebra: every coefficient of
`Θ (z ^ m)` is the one of `∑ i ≤ N, u_N ^ i (z ^ m) / i!`, where `u_N` is the sum of the terms
`j ≤ N` of `u`, for all large `N`. -/
def IsParallelExp (B : Matrix ι ex ℤ) (n : ex →₀ ℕ) (c : ℕ → k)
    (Θ : (ι → ℤ) → MvPowerSeries ex k) : Prop :=
  ∀ (m : ι → ℤ) (ν : ex →₀ ℕ) (N : ℕ), ν.degree ≤ N → MvPowerSeries.coeff ν (Θ m) =
    (∑ i ∈ range (N + 1), (i.factorial : ℚ)⁻¹ •
      (parallelDerivation B n c N)^[i] (AddMonoidAlgebra.single m 1)).coeff (m + wallExponent B ν)

/-- The automorphism of the function `exp (∑ j, j c j X ^ j)` is an exponential. -/
theorem isParallelExp_wallAutomorphism [DecidableEq ι] {B : Matrix ι ex ℤ}
    (hB : ∀ i j : ex, B i j = -B j i) (hinj : Function.Injective (wallExponent B)) {n : ex →₀ ℕ}
    (hn : n ≠ 0) (c : ℕ → k) : IsParallelExp B n c
      (wallAutomorphism 1 n ((exp k).subst (mk fun j => j * c j)) (-1)) := by
  intro m ν N hN
  simp only [parallelDerivation_iterate hB, coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply]
  by_cases hν : ∃ e : ℕ, ν = e • n
  · obtain ⟨e, rfl⟩ := hν
    have he : e ≤ N := by
      refine le_trans ?_ hN
      rw [map_nsmul, smul_eq_mul]
      exact Nat.le_mul_of_pos_right e
        (Nat.pos_of_ne_zero fun h0 => hn ((Finsupp.degree_eq_zero_iff n).1 h0))
    rw [wallAutomorphism, coeff_monomialAutomorphism_nsmul 1 hn, _root_.one_zpow, Units.val_one,
      one_mul, crossingSeries_exp_subst (by simp), coeff_exp_subst (by simp) he]
    refine (sum_congr rfl fun i _ => ?_).symm
    have hs : (wallHeight n m : k) • trunc (N + 1) (mk fun j => j * c j) =
        trunc (N + 1) (wallHeight n m • mk fun j => j * c j) := by
      rw [← Int.cast_smul_eq_zsmul k]
      exact (map_smul (trunc _) _ _).symm
    rw [coeff_single_mul_aeval hinj hn, hs, ← Polynomial.coeff_coe, Polynomial.coe_pow,
      ← coeff_coe_trunc_of_lt (Nat.lt_succ_of_le he), trunc_trunc_pow,
      coeff_coe_trunc_of_lt (Nat.lt_succ_of_le he)]
  · push Not at hν
    rw [wallAutomorphism, coeff_monomialAutomorphism_eq_zero 1 n _ m hν]
    exact (sum_eq_zero fun i _ => by
      rw [coeff_single_mul_aeval_eq_zero hinj hν, smul_zero]).symm

end Derivation

theorem Wall.injective_wallExponent {B : Matrix ι ex ℤ} (W : Wall B k) :
    Function.Injective (wallExponent B) :=
  fun n n' h => Finsupp.ext fun j => by simpa using congrFun (W.injective h) j

variable [DecidableEq ι]

/-- A wall function is determined by its automorphism. -/
theorem wallAutomorphism_injective {n : ex →₀ ℕ} (hn : univ.gcd n = 1) {f g : k⟦X⟧}
    (h : (wallAutomorphism 1 n f (-1) : (ι → ℤ) → MvPowerSeries ex k) =
      wallAutomorphism 1 n g (-1)) : f = g := by
  obtain ⟨m, hm⟩ := exists_wallHeight_eq_one (ι := ι) hn
  ext e
  have h₁ := congrArg (MvPowerSeries.coeff (e • n)) (congrFun h m)
  have h₂ (f : k⟦X⟧) : crossingSeries 1 f 1 (-1) = f := by
    rw [crossingSeries, if_neg (by decide), wallFactor_one, Int.natAbs_one, pow_one]
  have hn0 := ne_zero_of_gcd_eq_one hn
  rwa [wallAutomorphism, wallAutomorphism, coeff_monomialAutomorphism_nsmul 1 hn0,
    coeff_monomialAutomorphism_nsmul 1 hn0, hm, h₂, h₂, _root_.one_zpow, Units.val_one, one_mul,
    one_mul] at h₁

variable [Algebra ℚ k] {B : Matrix ι ex ℤ}

/-- The automorphism of the wall function `f` is the exponential of
`∑ j, c j z ^ p*(j n) ∂_(j n)` if and only if `f = exp (∑ j, j c j X ^ j)`. -/
theorem Wall.isParallelExp_crossing_iff (W : Wall B k) (c : ℕ → k) :
    IsParallelExp B W.normal c (W.crossing 1 (-1)) ↔
      (exp k).subst (PowerSeries.mk fun j => j * c j) = W.series := by
  have h := isParallelExp_wallAutomorphism W.skew W.injective_wallExponent
    (ne_zero_of_gcd_eq_one W.normal_primitive) c
  refine ⟨fun h' => (wallAutomorphism_injective W.normal_primitive ?_).symm, fun e => by
    rwa [W.crossing_eq_wallAutomorphism, ← e]⟩
  funext m
  ext ν
  exact (h' m ν ν.degree le_rfl).trans (h m ν ν.degree le_rfl).symm

/-- **The wall function of a wall records an element of the group of the source.**  There is exactly
one element `u = ∑ j > 0, c j z ^ p*(j n₀) ∂_(j n₀)` of the completed Lie algebra whose exponential
is the automorphism `z ^ m ↦ z ^ m * f ^ ⟨n₀, m⟩` of the wall. -/
theorem Wall.existsUnique_isParallelExp (W : Wall B k) :
    ∃! c : ℕ → k, c 0 = 0 ∧ IsParallelExp B W.normal c (W.crossing 1 (-1)) := by
  simp only [W.isParallelExp_crossing_iff]
  exact existsUnique_exp_subst W.series_constantCoeff

/-- **Every element of the group of the source is the one of exactly one wall function.** -/
theorem Wall.existsUnique_wall_isParallelExp (W : Wall B k) (c : ℕ → k) :
    ∃! W' : Wall B k, W'.support = W.support ∧ W'.normal = W.normal ∧
      IsParallelExp B W.normal c (W'.crossing 1 (-1)) := by
  refine ⟨{ W with
    series := (exp k).subst (PowerSeries.mk fun j => j * c j)
    series_constantCoeff := ((exp_subst_eq_iff (by simp) _).1 rfl).2 }, ⟨rfl, rfl, ?_⟩, ?_⟩
  · exact (Wall.isParallelExp_crossing_iff _ c).2 rfl
  · rintro ⟨_, _, f, _, _, _, _, _, _⟩ ⟨rfl, rfl, h⟩
    obtain rfl := (Wall.isParallelExp_crossing_iff _ c).1 h
    rfl

end Cluster
