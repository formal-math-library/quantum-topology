import Canon.Algebra.Vertex.FreeBoson.RationalTorus
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Derivation.Lie

open Complex

namespace FreeBoson

/-- Unfolding of the momentum-winding map.
Catalogue: qt-def-rational-torus-c-1-compactified-free-boson-at-rational-radiu. -/
private lemma mw' (R : ℝ) (nm : ℤ × ℤ) :
    momentumWinding R nm = (nm.1 / R + nm.2 * R / 2, nm.1 / R - nm.2 * R / 2) := rfl

/-- `a / √2 = a √2 / 2`.
Catalogue: qt-def-rational-torus-c-1-compactified-free-boson-at-rational-radiu. -/
private lemma div_sqrt_two (a : ℝ) : a / Real.sqrt 2 = a * Real.sqrt 2 / 2 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) two_ne_zero]
  linear_combination -a * hs

/-- `L_0` on a monomial state `∏ a_{-(k+1)}^{s_k} e^{iqφ}(0)|0⟩`: the weight `q²/2 + ∑ (k+1) s_k`.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
theorem chiralL0_single_monomial (q : ℝ) (s : ℕ →₀ ℕ) (c : ℂ) :
    chiralL0 (Finsupp.single q (MvPolynomial.monomial s c)) =
      ((q ^ 2 / 2 + Finsupp.weight (fun k : ℕ => k + 1) s : ℝ) : ℂ) •
        Finsupp.single q (MvPolynomial.monomial s c) := by
  have h : (MvPolynomial.monomial s c : MvPolynomial ℕ ℂ) =
      c • MvPolynomial.basisMonomials ℕ ℂ s := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [chiralL0, Finsupp.lsum_single, LinearMap.comp_apply, h, map_smul,
    Module.Basis.constr_basis, Finsupp.lsingle_apply, MvPolynomial.coe_basisMonomials, smul_comm,
    Finsupp.smul_single]

/-- Every chiral mode preserves the momentum support of a state.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
private lemma chiralMode_mem_supported (S : Set ℝ) (n : ℤ) {x : ChiralStateSpace}
    (hx : x ∈ Finsupp.supported (MvPolynomial ℕ ℂ) ℂ S) :
    chiralMode n x ∈ Finsupp.supported (MvPolynomial ℕ ℂ) ℂ S := by
  rw [chiralMode]
  split_ifs
  · rw [Finsupp.mem_supported, Finsupp.mapRange.linearMap_apply]
    exact (Finset.coe_subset.mpr Finsupp.support_mapRange).trans hx
  · rw [Finsupp.lsum_apply]
    refine Submodule.sum_mem _ fun q hq => ?_
    simp only [LinearMap.smul_apply, Finsupp.lsingle_apply]
    exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℂ _ (hx hq))
  · rw [Finsupp.mem_supported, Finsupp.mapRange.linearMap_apply]
    exact (Finset.coe_subset.mpr Finsupp.support_mapRange).trans hx

/-- `a_n`, `n > 0`, acts by `n ∂/∂(n-1)`.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
private lemma chiralMode_single_of_pos {n : ℤ} (hn : 0 < n) (q : ℝ) (f : MvPolynomial ℕ ℂ) :
    chiralMode n (Finsupp.single q f) =
      Finsupp.single q ((n : ℂ) • MvPolynomial.pderiv (n.toNat - 1) f) := by
  simp only [chiralMode, not_lt.mpr hn.le, hn.ne', if_false, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single, LinearMap.smul_apply, Derivation.coeFn_coe]

/-- Partial derivatives commute.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
private lemma pderiv_comm (i j : ℕ) (f : MvPolynomial ℕ ℂ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  have h : ⁅(MvPolynomial.pderiv i : Derivation ℂ (MvPolynomial ℕ ℂ) (MvPolynomial ℕ ℂ)),
      MvPolynomial.pderiv j⁆ = 0 :=
    MvPolynomial.derivation_ext fun k => by
      rw [Derivation.commutator_apply, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      simp only [Pi.single_apply]
      split_ifs <;>
        simp only [Derivation.map_one_eq_zero, map_zero, sub_self, Derivation.coe_zero,
          Pi.zero_apply]
  have := congrArg (fun D : Derivation ℂ (MvPolynomial ℕ ℂ) (MvPolynomial ℕ ℂ) => D f) h
  simpa only [Derivation.commutator_apply, Derivation.coe_zero, Pi.zero_apply, sub_eq_zero]
    using this

/-- The `(q, s)` coefficient of `L_0 x` is the weight `q²/2 + ∑ (k+1) s_k` times that of `x`.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
private lemma coeff_chiralL0_apply (x : ChiralStateSpace) (q : ℝ) (s : ℕ →₀ ℕ) :
    MvPolynomial.coeff s (chiralL0 x q) =
      ((q ^ 2 / 2 + Finsupp.weight (fun k : ℕ => k + 1) s : ℝ) : ℂ) *
        MvPolynomial.coeff s (x q) := by
  let c : ChiralStateSpace →ₗ[ℂ] ℂ := (MvPolynomial.lcoeff ℂ s).comp (Finsupp.lapply q)
  change (c ∘ₗ chiralL0) x = (((q ^ 2 / 2 + Finsupp.weight (fun k : ℕ => k + 1) s : ℝ) : ℂ) • c) x
  congr 1
  refine Finsupp.lhom_ext' fun q' => (MvPolynomial.basisMonomials ℕ ℂ).ext fun s' => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MvPolynomial.coe_basisMonomials,
    chiralL0_single_monomial, LinearMap.smul_apply, c, Finsupp.lapply_apply,
    MvPolynomial.lcoeff_apply, Finsupp.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul,
    Finsupp.single_apply]
  split_ifs with h1 <;>
    simp_all only [ofReal_add, ofReal_div, ofReal_pow, ofReal_ofNat, ofReal_natCast,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero, mul_ite, mul_one, mul_zero]

/-- The self-dual gaussian model `R = √2` (`p = p' = 1`) is a rational torus.
Catalogue: qt-def-rational-torus-c-1-compactified-free-boson-at-rational-radiu. -/
theorem isRationalTorus_sqrt_two : IsRationalTorus (Real.sqrt 2) :=
  ⟨1, 1, one_pos, one_pos, Nat.coprime_one_left 1, by norm_num [rationalRadius]⟩

/-- The radius `0` is not a rational torus.
Catalogue: qt-def-rational-torus-c-1-compactified-free-boson-at-rational-radiu. -/
theorem not_isRationalTorus_zero : ¬ IsRationalTorus 0 := by
  rintro ⟨p, p', hp, hp', -, h⟩
  have : 0 < rationalRadius p p' :=
    Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (Nat.cast_pos.mpr hp)) (Nat.cast_pos.mpr hp'))
  linarith

/-- The gaussian model with `R² = 2√2` (irrational) is not a rational torus.
Catalogue: qt-def-rational-torus-c-1-compactified-free-boson-at-rational-radiu. -/
theorem not_isRationalTorus_sqrt_two_sqrt_two :
    ¬ IsRationalTorus (Real.sqrt (2 * Real.sqrt 2)) := by
  rintro ⟨p, p', -, hp', -, h⟩
  rw [rationalRadius, Real.sqrt_inj (by positivity) (by positivity)] at h
  have hp'0 : (p' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp'.ne'
  apply irrational_sqrt_two.ne_rat ((p : ℚ) / p')
  push_cast
  rw [eq_div_iff hp'0]
  rw [eq_div_iff hp'0] at h
  linarith

/-- At `p = p' = 1` the chiral momenta are `Q ℤ` with `Q = √(2pp') = √2`.
Catalogue: qt-def-rational-torus-c-1-compactified-free-boson-at-rational-radiu. -/
theorem chiralMomentum_rationalRadius_one_one :
    chiralMomentum (rationalRadius 1 1) = AddSubgroup.zmultiples (Real.sqrt 2) := by
  rw [show rationalRadius 1 1 = Real.sqrt 2 by norm_num [rationalRadius]]
  ext q
  simp only [chiralMomentum, momentumLattice, AddSubgroup.mem_comap, AddMonoidHom.mem_range,
    AddMonoidHom.inl_apply, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  constructor
  · rintro ⟨⟨n, m⟩, h⟩
    simp only [mw', Prod.mk.injEq, div_sqrt_two] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨n, by linear_combination h1 + h2⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(k, k), ?_⟩
    simp only [mw', div_sqrt_two, Prod.mk.injEq]
    constructor <;> ring

/-- At `p = p' = 1` the state `V_{(1,1)} = e^{i√2φ}` is holomorphic of weight `h = pp' = 1`.
Catalogue: qt-def-rational-torus-c-1-compactified-free-boson-at-rational-radiu. -/
theorem conformalWeight_rationalRadius_one_one :
    conformalWeight (rationalRadius 1 1) (1, 1) = (1, 0) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [show rationalRadius 1 1 = Real.sqrt 2 by norm_num [rationalRadius]]
  simp only [conformalWeight, mw', Int.cast_one, div_sqrt_two, Prod.mk.injEq]
  constructor
  · linear_combination hs / 2
  · ring

/-- The momenta of `A_2` are exactly the chiral momenta of the rational torus at `p = p' = 1`.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
theorem single_mem_chiralAlgebra_two_iff (q : ℝ) :
    Finsupp.single q (1 : MvPolynomial ℕ ℂ) ∈ chiralAlgebra 2 ↔
      q ∈ chiralMomentum (rationalRadius 1 1) := by
  rw [chiralMomentum_rationalRadius_one_one, chiralAlgebra, Finsupp.mem_supported,
    Finsupp.support_single _ one_ne_zero, Finset.coe_singleton,
    Set.singleton_subset_iff, AddSubgroup.mem_zmultiples_iff]
  simp only [Nat.cast_ofNat, Set.mem_range, zsmul_eq_mul]

/-- The primary `e^{iφ/√2}` of `[φ_1]` (momentum `√2/2`) is not a state of `A_2`.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
theorem single_half_sqrt_two_not_mem_chiralAlgebra_two :
    Finsupp.single (Real.sqrt 2 / 2) (1 : MvPolynomial ℕ ℂ) ∉ chiralAlgebra 2 := by
  rw [chiralAlgebra, Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero,
    Finset.coe_singleton, Set.singleton_subset_iff]
  rintro ⟨j, hj⟩
  have hs0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [Nat.cast_ofNat] at hj
  have h2 : (2 * j : ℝ) = 1 :=
    mul_right_cancel₀ hs0 (by linear_combination 2 * hj)
  have h2' : (2 * j : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- Degenerate level `N = 0`: `A_0` is the `U(1)` vacuum module, the states of momentum `0` only.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
theorem chiralAlgebra_zero :
    chiralAlgebra 0 = Finsupp.supported (MvPolynomial ℕ ℂ) ℂ {0} := by
  simp only [chiralAlgebra, CharP.cast_eq_zero, Real.sqrt_zero, mul_zero, Set.range_const]

/-- `a_0` acts on the sector of momentum `q` by `q`.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
theorem chiralMode_zero_single (q : ℝ) (f : MvPolynomial ℕ ℂ) :
    chiralMode 0 (Finsupp.single q f) = (q : ℂ) • Finsupp.single q f := by
  simp only [chiralMode, lt_irrefl, if_false, if_true, Finsupp.lsum_single,
    LinearMap.smul_apply, Finsupp.lsingle_apply]

/-- The Heisenberg commutator `[a_m, a_n] = m δ_{m+n,0}` of the chiral modes.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
theorem chiralMode_commutator (m n : ℤ) :
    chiralMode m * chiralMode n - chiralMode n * chiralMode m =
      if m + n = 0 then (m : ℂ) • (1 : Module.End ℂ ChiralStateSpace) else 0 := by
  have hneg : ∀ {n : ℤ}, n < 0 → ∀ (q : ℝ) (f : MvPolynomial ℕ ℂ),
      chiralMode n (Finsupp.single q f) =
        Finsupp.single q (MvPolynomial.X ((-n).toNat - 1) * f) := fun hn q f => by
    simp only [chiralMode, hn, if_true, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, LinearMap.mulLeft_apply]
  have hmix : ∀ {m n : ℤ}, m < 0 → 0 < n → ∀ (q : ℝ) (f : MvPolynomial ℕ ℂ),
      chiralMode m (chiralMode n (Finsupp.single q f)) -
          chiralMode n (chiralMode m (Finsupp.single q f)) =
        if m + n = 0 then (m : ℂ) • Finsupp.single q f else 0 := fun {m n} hm hn q f => by
    simp only [hneg hm, chiralMode_single_of_pos hn, ← Finsupp.single_sub]
    rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul]
    split_ifs with h h'
    · have hc : (n : ℂ) = -m := by exact_mod_cast (by omega : n = -m)
      rw [mul_one, mul_smul_comm, smul_add, sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul,
        hc, neg_neg, Finsupp.smul_single]
    · omega
    · omega
    · rw [mul_zero, add_zero, mul_smul_comm, sub_self, Finsupp.single_zero]
  refine Finsupp.lhom_ext fun q f => ?_
  rw [show (if m + n = 0 then (m : ℂ) • (1 : Module.End ℂ ChiralStateSpace) else 0)
      (Finsupp.single q f) = if m + n = 0 then (m : ℂ) • Finsupp.single q f else 0 by
    split_ifs <;> rfl]
  simp only [LinearMap.sub_apply, Module.End.mul_apply]
  rcases lt_trichotomy m 0 with hm | rfl | hm <;> rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [if_neg (by omega), sub_eq_zero, hneg hm, hneg hn,
      hneg hm, hneg hn, mul_left_comm]
  · rw [if_neg (by omega), sub_eq_zero, hneg hm, chiralMode_zero_single,
      chiralMode_zero_single, map_smul, hneg hm]
  · exact hmix hm hn q f
  · rw [if_neg (by omega), sub_eq_zero, hneg hn, chiralMode_zero_single,
      chiralMode_zero_single, map_smul, hneg hn]
  · simp only [chiralMode_zero_single, map_smul, sub_self, add_zero, if_true, Int.cast_zero,
      zero_smul]
  · rw [if_neg (by omega), sub_eq_zero, chiralMode_single_of_pos hn, chiralMode_zero_single,
      chiralMode_zero_single, map_smul, chiralMode_single_of_pos hn]
  · rw [← neg_sub, hmix hn hm, add_comm]
    split_ifs with h
    · have hc : (n : ℂ) = -m := by exact_mod_cast (by omega : n = -m)
      rw [hc, neg_smul, neg_neg]
    · exact neg_zero
  · rw [if_neg (by omega), sub_eq_zero, chiralMode_single_of_pos hm, chiralMode_zero_single,
      chiralMode_zero_single, map_smul, chiralMode_single_of_pos hm]
  · rw [if_neg (by omega), sub_eq_zero, chiralMode_single_of_pos hm, chiralMode_single_of_pos hn,
      chiralMode_single_of_pos hm, chiralMode_single_of_pos hn, Derivation.map_smul,
      Derivation.map_smul, pderiv_comm, smul_comm]

/-- Test (`A_2` is the `SU(2)` level 1 algebra, §6.3, p. 104): the weight-one space of `A_2` is
the three-dimensional span of `a_{-1}|0⟩` and `e^{±i√2φ}(0)|0⟩`, the currents `J, J^±` of the
adjoint of `su(2)`.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
theorem chiralAlgebra_two_inf_eigenspace_one :
    chiralAlgebra 2 ⊓ Module.End.eigenspace chiralL0 1 =
      Submodule.span ℂ {Finsupp.single 0 (MvPolynomial.X 0),
        Finsupp.single (Real.sqrt 2) 1, Finsupp.single (-Real.sqrt 2) 1} := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply le_antisymm
  · intro x hx'
    obtain ⟨hx, he⟩ := Submodule.mem_inf.mp hx'
    rw [Module.End.mem_eigenspace_iff, one_smul] at he
    rw [← Finsupp.sum_single x]
    refine Submodule.finsuppSum_mem _ _ _ _ fun q hq => ?_
    obtain ⟨j, rfl⟩ := hx (Finsupp.mem_support_iff.mpr hq)
    rw [(x _).as_sum, Finsupp.single_finsetSum]
    refine Submodule.sum_mem _ fun s hsx => ?_
    have hc := coeff_chiralL0_apply x ((j : ℝ) * Real.sqrt (2 : ℕ)) s
    rw [he] at hc
    have hw : (j : ℝ) ^ 2 + Finsupp.weight (fun k : ℕ => k + 1) s = 1 := by
      have h1 : (((j * Real.sqrt (2 : ℕ)) ^ 2 / 2 +
          Finsupp.weight (fun k : ℕ => k + 1) s : ℝ) : ℂ) = 1 :=
        (mul_eq_right₀ (MvPolynomial.mem_support_iff.mp hsx)).mp hc.symm
      rw [Complex.ofReal_eq_one, mul_pow, Nat.cast_ofNat, hs] at h1
      linarith
    have hw' : (j ^ 2 : ℤ) + (Finsupp.weight (fun k : ℕ => k + 1) s : ℤ) = 1 := by
      exact_mod_cast hw
    have hj : j = 0 ∨ j = 1 ∨ j = -1 := by
      have : j ^ 2 ≤ 1 := by omega
      have : j * j ≤ 1 := by nlinarith
      rcases lt_trichotomy j 0 with h | h | h
      · right; right; nlinarith
      · left; exact h
      · right; left; nlinarith
    have hle : ∀ k, s k ≠ 0 → k + 1 ≤ Finsupp.weight (fun k : ℕ => k + 1) s :=
      fun k h => Finsupp.le_weight_of_ne_zero' _ h
    rcases hj with rfl | rfl | rfl
    · have hW : Finsupp.weight (fun k : ℕ => k + 1) s = 1 := by omega
      have hne : s ≠ 0 := by
        rintro rfl
        simp only [map_zero, zero_ne_one] at hW
      obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hne
      have hk0 : k = 0 := by have := hle k hk; omega
      subst hk0
      have hs0 : s 0 ≤ 1 := hW ▸ Finsupp.le_weight _ (by norm_num) s
      have hss : s = Finsupp.single 0 1 := by
        ext k
        rcases k with _ | k
        · simp only [Finsupp.coe_zero, Pi.zero_apply] at hk
          simp only [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne (by omega)]
          by_contra h
          have := hle _ h
          omega
      subst hss
      convert Submodule.smul_mem _ (MvPolynomial.coeff (Finsupp.single 0 1) (x (0 * √(2 : ℕ))))
        (Submodule.subset_span (Set.mem_insert _ _)) using 1
      simp only [Int.cast_zero, zero_mul, Finsupp.smul_single, MvPolynomial.X,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    · have hW : Finsupp.weight (fun k : ℕ => k + 1) s = 0 := by omega
      have hss : s = 0 := by
        ext k
        by_contra h
        have := hle k h
        omega
      subst hss
      convert Submodule.smul_mem _ (MvPolynomial.coeff 0 (x (1 * √(2 : ℕ))))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) using 1
      simp only [Int.cast_one, one_mul, Nat.cast_ofNat, Finsupp.smul_single,
        MvPolynomial.monomial_zero', MvPolynomial.smul_eq_C_mul, mul_one]
    · have hW : Finsupp.weight (fun k : ℕ => k + 1) s = 0 := by omega
      have hss : s = 0 := by
        ext k
        by_contra h
        have := hle k h
        omega
      subst hss
      convert Submodule.smul_mem _ (MvPolynomial.coeff 0 (x (((-1 : ℤ) : ℝ) * √(2 : ℕ))))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_singleton _)))) using 1
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul, Nat.cast_ofNat, Finsupp.smul_single,
        MvPolynomial.monomial_zero', MvPolynomial.smul_eq_C_mul, mul_one]
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl | rfl)
    · refine ⟨Finsupp.single_mem_supported ℂ _ ⟨0, by
      simp only [Int.cast_zero, Nat.cast_ofNat, zero_mul]⟩, ?_⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, MvPolynomial.X,
        chiralL0_single_monomial]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        Finsupp.weight_single, zero_add, smul_eq_mul, mul_one, Nat.cast_one, ofReal_one, one_smul]
    · refine ⟨Finsupp.single_mem_supported ℂ _ ⟨1, by
      simp only [Int.cast_one, Nat.cast_ofNat, one_mul]⟩, ?_⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, ← MvPolynomial.C_1,
        ← MvPolynomial.monomial_zero', chiralL0_single_monomial, hs]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self, map_zero,
        CharP.cast_eq_zero, add_zero, ofReal_one, MvPolynomial.monomial_zero', MvPolynomial.C_1,
        one_smul]
    · refine ⟨Finsupp.single_mem_supported ℂ _ ⟨-1, by
      simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, Nat.cast_ofNat, neg_mul, one_mul]⟩, ?_⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, ← MvPolynomial.C_1,
        ← MvPolynomial.monomial_zero', chiralL0_single_monomial, neg_sq, hs]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self, map_zero,
        CharP.cast_eq_zero, add_zero, ofReal_one, MvPolynomial.monomial_zero', MvPolynomial.C_1,
        one_smul]

/-- `A_N` is stable under every Heisenberg mode `a_n`.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
theorem chiralMode_mem_chiralAlgebra (N : ℕ) (n : ℤ) {x : ChiralStateSpace}
    (hx : x ∈ chiralAlgebra N) : chiralMode n x ∈ chiralAlgebra N :=
  chiralMode_mem_supported _ n hx

/-- For even `N` every state of `A_N` is a sum of `L_0`-eigenstates of integer weight.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
theorem chiralAlgebra_le_iSup_eigenspace_chiralL0 (N : ℕ) (hN : Even N) :
    chiralAlgebra N ≤ ⨆ n : ℤ, Module.End.eigenspace chiralL0 (n : ℂ) := by
  intro x hx
  rw [← Finsupp.sum_single x]
  refine Submodule.finsuppSum_mem _ _ _ _ fun q hq => ?_
  obtain ⟨j, rfl⟩ := hx (Finsupp.mem_support_iff.mpr hq)
  obtain ⟨m, rfl⟩ := hN
  rw [(x ((j : ℝ) * Real.sqrt ↑(m + m))).as_sum, Finsupp.single_finsetSum]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : Real.sqrt ↑(m + m) ^ 2 = m + m := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  refine Submodule.mem_iSup_of_mem (j ^ 2 * m + Finsupp.weight (fun k : ℕ => k + 1) s : ℤ) ?_
  rw [Module.End.mem_eigenspace_iff, chiralL0_single_monomial]
  congr 1
  rw [mul_pow, hs]
  push_cast
  ring

/-- For odd `N`, `e^{i√Nφ}` is a state of `A_N` of half-integer weight `N/2` (fermionic models).
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
theorem chiralL0_single_sqrt_of_odd (N : ℕ) (hN : Odd N) :
    Finsupp.single (Real.sqrt N) (1 : MvPolynomial ℕ ℂ) ∈ chiralAlgebra N ∧
      chiralL0 (Finsupp.single (Real.sqrt N) 1) =
        ((N / 2 : ℝ) : ℂ) • Finsupp.single (Real.sqrt N) (1 : MvPolynomial ℕ ℂ) ∧
      ∀ n : ℤ, (N / 2 : ℝ) ≠ n := by
  refine ⟨Finsupp.single_mem_supported ℂ _ ⟨1, by simp only [Int.cast_one, one_mul]⟩, ?_, ?_⟩
  · rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', chiralL0_single_monomial, map_zero,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    simp only [CharP.cast_eq_zero, add_zero]
  · intro n h
    have h2 : ((N : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) := by
      push_cast
      linear_combination 2 * h
    have h2' : (N : ℤ) = 2 * n := Int.cast_injective h2
    obtain ⟨m, rfl⟩ := hN
    omega

/-- The primary state `φ_k` lies in `[φ_k]`.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
theorem primaryState_mem_representation (N : ℕ) [NeZero N] (k : ZMod N) :
    primaryState N k ∈ representation N k := by
  rw [primaryState, representation, Finsupp.mem_supported,
    Finsupp.support_single _ one_ne_zero, Finset.coe_singleton, Set.singleton_subset_iff]
  exact ⟨k.valMinAbs, k.coe_valMinAbs, rfl⟩

/-- `V_±` identifies `q ∼ q + √N`: the momentum `k/√N + √N` also lies in `[φ_k]`.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
theorem single_add_sqrt_mem_representation (N : ℕ) [NeZero N] (k : ZMod N) :
    Finsupp.single ((k.val : ℝ) / Real.sqrt N + Real.sqrt N) (1 : MvPolynomial ℕ ℂ) ∈
      representation N k := by
  rw [representation, Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero,
    Finset.coe_singleton, Set.singleton_subset_iff]
  refine ⟨k.val + N, ?_, ?_⟩
  · push_cast
    rw [ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
  · push_cast
    rw [add_div, Real.div_sqrt]

/-- The identity representation `[φ_0]` is `A_N` itself.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
theorem representation_zero (N : ℕ) [NeZero N] : representation N 0 = chiralAlgebra N := by
  have hN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  rw [representation, chiralAlgebra]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_range, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨j, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    push_cast
    rw [eq_div_iff hN.ne']
    linear_combination (i : ℝ) * hs
  · rintro ⟨i, rfl⟩
    refine ⟨N * i, dvd_mul_right _ _, ?_⟩
    push_cast
    rw [eq_div_iff hN.ne']
    linear_combination (i : ℝ) * hs

/-- `φ_1` of `A_2` does not lie in the identity representation `[φ_0]`.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
theorem primaryState_one_not_mem_representation_zero :
    primaryState 2 1 ∉ representation 2 0 := by
  rw [primaryState, representation, Finsupp.mem_supported,
    Finsupp.support_single _ one_ne_zero, Finset.coe_singleton, Set.singleton_subset_iff]
  rintro ⟨j, hj, h⟩
  have hs0 : Real.sqrt ((2 : ℕ) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hv : (1 : ZMod 2).valMinAbs = 1 := rfl
  rw [hv, div_left_inj' hs0] at h
  have hj1 : j = 1 := by exact_mod_cast h.symm
  subst hj1
  exact absurd hj (by decide)

/-- Each `[φ_k]` is stable under every Heisenberg mode `a_n`.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
theorem chiralMode_mem_representation (N : ℕ) [NeZero N] (k : ZMod N) (n : ℤ)
    {x : ChiralStateSpace} (hx : x ∈ representation N k) :
    chiralMode n x ∈ representation N k :=
  chiralMode_mem_supported _ n hx

/-- The primary `φ_k` has weight `h = k²/(2N)` (eq. (6.49)), `k` represented by the integer of
least absolute value.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
theorem chiralL0_primaryState (N : ℕ) [NeZero N] (k : ZMod N) :
    chiralL0 (primaryState N k) =
      (((k.valMinAbs : ℝ) ^ 2 / (2 * N) : ℝ) : ℂ) • primaryState N k := by
  rw [primaryState, ← MvPolynomial.C_1, ← MvPolynomial.monomial_zero',
    chiralL0_single_monomial, map_zero, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  congr 2
  push_cast
  ring

/-- The weight of an `L_0`-eigenstate of `[φ_k]`, read off at a momentum `j/√N` and a monomial `s`
in which it has a coefficient: `h = j²/(2N) + ∑ (k+1) s_k`.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
private lemma weight_eq_of_coeff_ne_zero {N : ℕ} [NeZero N] {x : ChiralStateSpace} {h : ℝ}
    (he : chiralL0 x = (h : ℂ) • x) {j : ℤ} {s : ℕ →₀ ℕ}
    (hs : MvPolynomial.coeff s (x (j / Real.sqrt N)) ≠ 0) :
    h = (j : ℝ) ^ 2 / (2 * N) + Finsupp.weight (fun k : ℕ => k + 1) s := by
  have hc := coeff_chiralL0_apply x (j / Real.sqrt N) s
  rw [he, Finsupp.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul] at hc
  have h1 := Complex.ofReal_injective (mul_right_cancel₀ hs hc)
  rw [h1, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- `k.valMinAbs` has the least square among the integers `j ≡ k (mod N)`.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
private lemma valMinAbs_sq_le {N : ℕ} [NeZero N] {k : ZMod N} {j : ℤ} (hj : (j : ZMod N) = k) :
    k.valMinAbs ^ 2 ≤ j ^ 2 := by
  have h := ZMod.natAbs_min_of_le_div_two N _ _ (k.coe_valMinAbs.trans hj.symm)
    k.natAbs_valMinAbs_le
  rw [sq_le_sq, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast h

/-- The primary state `φ_k` has the lowest weight of `[φ_k]`: no state of `[φ_k]` has a weight
below that of `φ_k`.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
theorem weight_primaryState_le (N : ℕ) [NeZero N] (k : ZMod N) {h h' : ℝ} {x : ChiralStateSpace}
    (hp : chiralL0 (primaryState N k) = (h : ℂ) • primaryState N k)
    (hx : x ∈ representation N k) (hx0 : x ≠ 0) (he : chiralL0 x = (h' : ℂ) • x) : h ≤ h' := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hp0 : primaryState N k ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hh : (k.valMinAbs : ℝ) ^ 2 / (2 * N) = h :=
    Complex.ofReal_injective (smul_left_injective ℂ hp0 ((chiralL0_primaryState N k).symm.trans hp))
  obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr hx0
  obtain ⟨j, hj, rfl⟩ := hx hq
  obtain ⟨s, hs⟩ := MvPolynomial.exists_coeff_ne_zero (Finsupp.mem_support_iff.mp hq)
  have hsq : (k.valMinAbs : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by exact_mod_cast valMinAbs_sq_le hj
  rw [← hh, weight_eq_of_coeff_ne_zero he hs]
  exact (div_le_div_of_nonneg_right hsq (by positivity)).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- Off the middle label `k = N/2` the primary state `φ_k` is the only state of lowest weight of
`[φ_k]`, up to a factor.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
theorem exists_eq_smul_primaryState (N : ℕ) [NeZero N] (k : ZMod N) (hk : 2 * k.val ≠ N)
    {h : ℝ} {x : ChiralStateSpace}
    (hp : chiralL0 (primaryState N k) = (h : ℂ) • primaryState N k)
    (hx : x ∈ representation N k) (he : chiralL0 x = (h : ℂ) • x) :
    ∃ c : ℂ, x = c • primaryState N k := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hp0 : primaryState N k ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hh : (k.valMinAbs : ℝ) ^ 2 / (2 * N) = h :=
    Complex.ofReal_injective (smul_left_injective ℂ hp0 ((chiralL0_primaryState N k).symm.trans hp))
  have key : ∀ (j : ℤ) (s : ℕ →₀ ℕ), (j : ZMod N) = k →
      MvPolynomial.coeff s (x (j / Real.sqrt N)) ≠ 0 → j = k.valMinAbs ∧ s = 0 := by
    intro j s hj hs
    have hw := weight_eq_of_coeff_ne_zero he hs
    rw [← hh] at hw
    have hsq : k.valMinAbs ^ 2 ≤ j ^ 2 := valMinAbs_sq_le hj
    have hw' : (k.valMinAbs : ℝ) ^ 2 =
        (j : ℝ) ^ 2 + 2 * N * Finsupp.weight (fun k : ℕ => k + 1) s := by
      field_simp at hw
      linarith
    have hw'' : k.valMinAbs ^ 2 =
        j ^ 2 + 2 * N * (Finsupp.weight (fun k : ℕ => k + 1) s : ℤ) := by exact_mod_cast hw'
    have hN' : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
    have hW : Finsupp.weight (fun k : ℕ => k + 1) s = 0 := by
      by_contra hne
      have : (1 : ℤ) ≤ Finsupp.weight (fun k : ℕ => k + 1) s := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [hW, Nat.cast_zero, mul_zero, add_zero] at hw''
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw'' with h1 | h1
      · exact h1.symm
      · have h2 : k = -k := by
          conv_lhs => rw [← k.coe_valMinAbs, h1, Int.cast_neg, hj]
        have h3 : k.valMinAbs = -k.valMinAbs := by
          conv_lhs => rw [h2, ZMod.valMinAbs_neg_of_ne_half hk]
        rw [h1] at h3 ⊢
        omega
    · ext i
      by_contra hi
      have := Finsupp.le_weight_of_ne_zero' (fun k : ℕ => k + 1) hi
      omega
  refine ⟨MvPolynomial.coeff 0 (x (k.valMinAbs / Real.sqrt N)), ?_⟩
  ext q s
  rw [primaryState, Finsupp.smul_apply, Finsupp.single_apply, MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hc : MvPolynomial.coeff s (x q) = 0
  · rw [hc]
    split_ifs with hq
    · subst hq
      rw [MvPolynomial.coeff_one]
      split_ifs with hs
      · rw [hs, hc, zero_mul]
      · rw [mul_zero]
    · rw [MvPolynomial.coeff_zero, mul_zero]
  · have hq : q ∈ x.support := by
      rw [Finsupp.mem_support_iff]
      rintro h0
      rw [h0, MvPolynomial.coeff_zero] at hc
      exact hc rfl
    obtain ⟨j, hj, rfl⟩ := hx hq
    obtain ⟨rfl, rfl⟩ := key j s hj hc
    rw [if_pos rfl, MvPolynomial.coeff_zero_one, mul_one]

/-- At the middle label `k = N/2` (`N` even) there are two states of lowest weight, of momenta
`±√N/2`: for `N = 2` they are the doublet `e^{±iφ/√2}` of `SU(2)` level 1, both of weight `1/4`.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
theorem chiralL0_doublet (e : ℝ) (he : e = 1 ∨ e = -1) :
    Finsupp.single (e / Real.sqrt (2 : ℕ)) (1 : MvPolynomial ℕ ℂ) ∈ representation 2 1 ∧
      chiralL0 (Finsupp.single (e / Real.sqrt (2 : ℕ)) 1) =
        ((1 / 4 : ℝ) : ℂ) • Finsupp.single (e / Real.sqrt (2 : ℕ)) 1 := by
  refine ⟨Finsupp.single_mem_supported ℂ _ ?_, ?_⟩
  · rcases he with rfl | rfl
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨-1, by decide, by norm_num⟩
  · rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', chiralL0_single_monomial, map_zero,
      div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    congr 2
    rcases he with rfl | rfl <;> norm_num

/-- The primary of label `2` of `A_3` is `e^{-iφ/√3}`, of weight `1/6`, and not `e^{2iφ/√3}`, of
weight `2/3`: the representative of least absolute value counts.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
theorem primaryState_three_two :
    primaryState 3 2 = Finsupp.single (-1 / Real.sqrt 3) 1 := by
  have hv : (2 : ZMod 3).valMinAbs = -1 := rfl
  rw [primaryState, hv, Int.cast_neg, Int.cast_one, Nat.cast_ofNat]

/-- The untwisted `J[0;0](τ) = ϑ₃(0|2τ)/η(τ)` is the identity character `χ_0` of `SU(2)` level 1.
Catalogue: qt-def-generalized-theta-function-j. -/
theorem generalizedTheta_zero_zero (τ : ℂ) :
    generalizedTheta 0 0 τ = jacobiTheta (2 * τ) / ModularForm.eta τ := by
  simp only [generalizedTheta, ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_mul, exp_zero, add_zero, one_mul, jacobiTheta_eq_jacobiTheta₂]

/-- `J[α;β]` is `1`-periodic in `β`.
Catalogue: qt-def-generalized-theta-function-j. -/
theorem generalizedTheta_add_one_right (α β : ℝ) (τ : ℂ) :
    generalizedTheta α (β + 1) τ = generalizedTheta α β τ := by
  simp only [generalizedTheta]
  push_cast
  rw [← add_assoc, jacobiTheta₂_add_left]

/-- `J[α + 1;β] = e^{-2πiβ} J[α;β]`.
Catalogue: qt-def-generalized-theta-function-j. -/
theorem generalizedTheta_add_one_left (α β : ℝ) (τ : ℂ) :
    generalizedTheta (α + 1) β τ =
      cexp (-2 * Real.pi * I * β) * generalizedTheta α β τ := by
  simp only [generalizedTheta]
  push_cast
  have h : 2 * ((α : ℂ) + 1) * τ + β = (2 * α * τ + β) + 2 * τ := by ring
  rw [h, jacobiTheta₂_add_left']
  simp only [mul_div_assoc]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

/-- `J[-α;-β] = J[α;β]`.
Catalogue: qt-def-generalized-theta-function-j. -/
theorem generalizedTheta_neg (α β : ℝ) (τ : ℂ) :
    generalizedTheta (-α) (-β) τ = generalizedTheta α β τ := by
  simp only [generalizedTheta, ofReal_neg, neg_sq]
  rw [show 2 * -(α : ℂ) * τ + -(β : ℂ) = -(2 * α * τ + β) by ring, jacobiTheta₂_neg_left]

/-- `rationalRadius p p'` is Mathlib's `Real.sqrt` of `2p/p'`, split as `√2 √p / √p'`, and it
satisfies the thesis's rationality condition `½R² = p/p'`.
Catalogue: qt-def-rational-torus-c-1-compactified-free-boson-at-rational-radiu. -/
theorem rationalRadius_eq_sqrt_and_sq (p p' : ℕ) :
    rationalRadius p p' = Real.sqrt 2 * Real.sqrt p / Real.sqrt p' ∧
      rationalRadius p p' ^ 2 / 2 = p / p' := by
  refine ⟨?_, ?_⟩
  · rw [rationalRadius, Real.sqrt_div' _ (Nat.cast_nonneg _), Real.sqrt_mul zero_le_two]
  · rw [rationalRadius, Real.sq_sqrt (by positivity)]
    ring

/-- On a monomial state of momentum `q`, `L_0` is Mathlib's `Finsupp.lsum` of the sectorwise
scalars `q'²/2 + ∑ (k+1) s_k` times the inclusion of the sector `q'`.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
theorem chiralL0_single_monomial_eq_lsum (q : ℝ) (s : ℕ →₀ ℕ) (c : ℂ) :
    chiralL0 (Finsupp.single q (MvPolynomial.monomial s c)) =
      Finsupp.lsum ℂ (fun q' : ℝ =>
        ((q' ^ 2 / 2 + Finsupp.weight (fun k : ℕ => k + 1) s : ℝ) : ℂ) •
          (Finsupp.lsingle q' : MvPolynomial ℕ ℂ →ₗ[ℂ] ChiralStateSpace))
        (Finsupp.single q (MvPolynomial.monomial s c)) := by
  rw [chiralL0_single_monomial, Finsupp.lsum_single, LinearMap.smul_apply,
    Finsupp.lsingle_apply]

/-- The primary state `φ_k` is Mathlib's `Finsupp.single q 1` exactly at the momentum
`q = k/√N` of `e^{ikφ/√N}`, `k` the representative of least absolute value, and at no other
momentum.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
theorem primaryState_eq_single_iff (N : ℕ) [NeZero N] (k : ZMod N) (q : ℝ) :
    primaryState N k = Finsupp.single q 1 ↔ q = (k.valMinAbs : ℝ) / Real.sqrt N := by
  rw [primaryState, Finsupp.single_left_inj one_ne_zero, eq_comm]

/-- The primary `φ_1` of `A_2` is the state `Finsupp.single (√2/2) 1` of momentum `1/√2`.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
theorem primaryState_two_one :
    primaryState 2 1 = Finsupp.single (Real.sqrt 2 / 2) 1 := by
  rw [primaryState_eq_single_iff]
  have hv : (1 : ZMod 2).valMinAbs = 1 := rfl
  rw [hv, Int.cast_one, Nat.cast_ofNat, div_sqrt_two, one_mul]

/-- `A_N` is Mathlib's `Finsupp.supported` on the subgroup `√N ℤ` of momenta.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
theorem chiralAlgebra_eq_supported_zmultiples (N : ℕ) :
    chiralAlgebra N =
      Finsupp.supported (MvPolynomial ℕ ℂ) ℂ (AddSubgroup.zmultiples (Real.sqrt N) : Set ℝ) := by
  rw [chiralAlgebra]
  congr 1
  ext q
  simp only [Set.mem_range, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]

/-- `[φ_k]` is Mathlib's `Finsupp.supported` on the coset `k/√N + √N ℤ` of momenta.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
theorem representation_eq_supported_coset (N : ℕ) [NeZero N] (k : ZMod N) :
    representation N k = Finsupp.supported (MvPolynomial ℕ ℂ) ℂ
      {q | ∃ m : ℤ, q = (k.val : ℝ) / Real.sqrt N + m * Real.sqrt N} := by
  have hN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  rw [representation]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hd : (N : ℤ) ∣ j - k.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hj, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    obtain ⟨m, hm⟩ := hd
    have hj' : (j : ℝ) = k.val + N * m := by
      have : (j : ℝ) - k.val = N * m := by exact_mod_cast hm
      linarith
    refine ⟨m, ?_⟩
    rw [hj', add_div]
    congr 1
    rw [div_eq_iff hN.ne']
    linear_combination -(m : ℝ) * hs
  · rintro ⟨m, rfl⟩
    refine ⟨k.val + N * m, ?_, ?_⟩
    · push_cast
      rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · push_cast
      rw [add_div]
      congr 1
      rw [eq_div_iff hN.ne']
      linear_combination (m : ℝ) * hs

end FreeBoson
