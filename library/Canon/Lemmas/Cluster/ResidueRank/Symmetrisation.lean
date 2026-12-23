/-
Symmetrisation of residue pairings and invariance of their rank under units.
-/
import Canon.Lemmas.Cluster.ResidueRank.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Symmetrisation of residue pairings

The residue at zero only sees the Taylor coefficients of low degree, so a polynomial with nonzero
constant term acts invertibly on it. An alternating polynomial is the Vandermonde product times a
block-symmetric one. Hence the pairing `(F, G) ↦ L (G * k * Alt (h * F))` of all polynomials, for
units `h`, `k` and the residue `L` without discriminant, has the rank of the residue pairing of
the block-symmetric polynomials.

## Main results

* `Cluster.ResidueRank.exists_eq_blockVandermonde_mul`: alternating polynomials.
* `Cluster.ResidueRank.rank_mul_unit`: a block-symmetric unit does not change the rank.
* `Cluster.ResidueRank.finrank_range_alternation_pairing`: the symmetrisation.
-/

noncomputable section

open MvPolynomial

namespace Cluster.ResidueRank

variable {σ K : Type*} [Field K]

/-- A power of a polynomial without constant term has no coefficient of lower degree. -/
theorem coeff_pow_mul_eq_zero {r : MvPolynomial σ K} (hr : constantCoeff r = 0) {M : ℕ}
    {d : σ →₀ ℕ} (hd : d.degree < M) (Q : MvPolynomial σ K) : coeff d (r ^ M * Q) = 0 := by
  induction M generalizing d with
  | zero => exact absurd hd (Nat.not_lt_zero _)
  | succ M ih =>
    classical
    rw [pow_succ', mul_assoc, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases eq_or_ne x.1 0 with h | h
    · rw [h, ← constantCoeff_eq, hr, zero_mul]
    · rw [ih (d := x.2) ?_, mul_zero]
      have h1 : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx]
      have h2 : x.1.degree ≠ 0 := fun h0 => h ((Finsupp.degree_eq_zero_iff _).1 h0)
      omega

/-- A polynomial with nonzero constant term has an inverse below any degree, a polynomial in
it. -/
theorem exists_inverse_below {h : MvPolynomial σ K} (hh : constantCoeff h ≠ 0) (d : σ →₀ ℕ) :
    ∃ h' ∈ Algebra.adjoin K {h}, ∀ Q, coeff d (h * h' * Q) = coeff d Q := by
  set r := 1 - C (constantCoeff h)⁻¹ * h with hr
  have h0 : constantCoeff r = 0 := by simp [hr, hh]
  refine ⟨C (constantCoeff h)⁻¹ * ∑ i ∈ Finset.range (d.degree + 1), r ^ i, ?_, fun Q => ?_⟩
  · have hC : ∀ a, (C a : MvPolynomial σ K) ∈ Algebra.adjoin K {h} := fun a =>
      Subalgebra.algebraMap_mem _ a
    exact mul_mem (hC _) (sum_mem fun i _ => pow_mem
      (sub_mem (one_mem _) (mul_mem (hC _) (Algebra.self_mem_adjoin_singleton K h))) i)
  · have h1 : h * (C (constantCoeff h)⁻¹ * ∑ i ∈ Finset.range (d.degree + 1), r ^ i) =
        1 - r ^ (d.degree + 1) := by
      rw [← mul_neg_geom_sum, ← mul_assoc, hr, sub_sub_cancel, mul_comm h]
    rw [h1, sub_mul, one_mul, coeff_sub, coeff_pow_mul_eq_zero h0 (Nat.lt_succ_self _), sub_zero]

variable {ι : Type*} [Fintype ι] {β : ι → ℕ}

/-- The coefficient of `∏ x (k, a) ^ (γ k - 1)` in a product with `w`, zero when one of these
exponents is negative: the residue without the discriminant. -/
def coeffResidue (γ : ι → ℤ) (β : ι → ℕ) (w : MvPolynomial (Var β) K) :
    MvPolynomial (Var β) K →ₗ[K] K :=
  if ∀ v : Var β, 0 < γ v.1 then
    lcoeff K (Finsupp.equivFunOnFinite.symm fun v : Var β => (γ v.1 - 1).toNat) ∘ₗ
      LinearMap.mulLeft K w
  else 0

/-- The residue is the functional `coeffResidue` at the weight times the discriminant. -/
theorem residue_eq_coeffResidue (γ : ι → ℤ) (w : MvPolynomial (Var β) K) :
    residue K γ β w = coeffResidue γ β (blockDiscriminant K β * w) :=
  rfl

/-- A factor of the argument may be moved into the weight. -/
theorem coeffResidue_mul (γ : ι → ℤ) (w p q : MvPolynomial (Var β) K) :
    coeffResidue γ β w (p * q) = coeffResidue γ β (w * p) q := by
  unfold coeffResidue
  split_ifs
  · simp
  · rfl

/-- A polynomial with nonzero constant term acts invertibly on the residue. -/
theorem exists_coeffResidue_inverse (γ : ι → ℤ) {h : MvPolynomial (Var β) K}
    (hh : constantCoeff h ≠ 0) : ∃ h' ∈ Algebra.adjoin K {h},
      ∀ w Q, coeffResidue γ β w (h * h' * Q) = coeffResidue γ β w Q := by
  obtain ⟨h', hm, he⟩ := exists_inverse_below hh
    (Finsupp.equivFunOnFinite.symm fun v : Var β => (γ v.1 - 1).toNat)
  refine ⟨h', hm, fun w Q => ?_⟩
  unfold coeffResidue
  split_ifs
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, lcoeff_apply]
    rw [mul_left_comm, he]
  · rfl

/-- With a block-symmetric weight the residue is invariant under the permutations in the
blocks. -/
theorem coeffResidue_rename (γ : ι → ℤ) {w : MvPolynomial (Var β) K} (hw : w ∈ blockSymmetric K β)
    (e : ∀ k, Equiv.Perm (Fin (β k))) (P : MvPolynomial (Var β) K) :
    coeffResidue γ β w (rename (Equiv.sigmaCongrRight e) P) = coeffResidue γ β w P := by
  unfold coeffResidue
  split_ifs
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, lcoeff_apply]
    conv_lhs => rw [← hw e, ← map_mul]
    have he : Finsupp.mapDomain (Equiv.sigmaCongrRight e)
        (Finsupp.equivFunOnFinite.symm fun v : Var β => (γ v.1 - 1).toNat) =
        Finsupp.equivFunOnFinite.symm fun v : Var β => (γ v.1 - 1).toNat := by
      ext v
      rw [← Finsupp.equivMapDomain_eq_mapDomain]
      rfl
    conv_lhs => rw [← he, coeff_rename_mapDomain _ (Equiv.injective _)]
  · rfl

/-- Linear maps with the same kernel have images of the same dimension. -/
theorem finrank_range_eq_of_ker_eq {V W W' : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] {f : V →ₗ[K] W}
    {g : V →ₗ[K] W'} (h : LinearMap.ker f = LinearMap.ker g) :
    Module.finrank K (LinearMap.range f) = Module.finrank K (LinearMap.range g) :=
  ((f.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ h)).trans
    g.quotKerEquivRange).finrank_eq

/-- A block-symmetric unit in the weight does not change the rank. -/
theorem rank_mul_unit (γ : ι → ℤ) (w : MvPolynomial (Var β) K) {U : MvPolynomial (Var β) K}
    (hU : U ∈ blockSymmetric K β) (hU0 : constantCoeff U ≠ 0) :
    rank K γ β (w * U) = rank K γ β w := by
  obtain ⟨U', hm, he⟩ := exists_coeffResidue_inverse γ hU0
  have hU' : U' ∈ blockSymmetric K β :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hU) hm
  have key : ∀ p q : blockSymmetric K β,
      pairing K γ β (w * U) p q = pairing K γ β w (⟨U, hU⟩ * p) q := fun p q => by
    change residue K γ β (w * U) (_ * _) = residue K γ β w (U * _ * _)
    rw [residue_eq_coeffResidue, residue_eq_coeffResidue, mul_assoc U, coeffResidue_mul,
      coeffResidue_mul γ _ U, ← mul_assoc (blockDiscriminant K β)]
    exact (coeffResidue_mul γ _ _ _).symm
  have key' : ∀ p q : blockSymmetric K β,
      pairing K γ β w p q = pairing K γ β (w * U) (⟨U', hU'⟩ * p) q := fun p q => by
    rw [key]
    change residue K γ β w (_ * _) = residue K γ β w (U * (U' * _) * _)
    rw [residue_eq_coeffResidue, ← mul_assoc U, mul_assoc (U * U'), he]
    rfl
  unfold rank
  rw [le_antisymm (a := LinearMap.range (pairing K γ β (w * U)))]
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, LinearMap.ext fun q => (key p q).symm⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, LinearMap.ext fun q => (key' p q).symm⟩

section Alternation

variable [DecidableEq ι]

/-- The product of the signs of the permutations in the blocks. -/
def blockSign (K : Type*) [CommRing K] (e : ∀ k, Equiv.Perm (Fin (β k))) : K :=
  ∏ k, ((Equiv.Perm.sign (e k) : ℤ) : K)

/-- The signed sum over the permutations in the blocks. -/
def alternation (K : Type*) [CommRing K] (β : ι → ℕ) :
    MvPolynomial (Var β) K →ₗ[K] MvPolynomial (Var β) K :=
  ∑ e : ∀ k, Equiv.Perm (Fin (β k)),
    blockSign K e • (rename (Equiv.sigmaCongrRight e)).toLinearMap

/-- The product over the vertices of the Vandermonde determinants. -/
def blockVandermonde (K : Type*) [CommRing K] (β : ι → ℕ) : MvPolynomial (Var β) K :=
  ∏ k, (Matrix.vandermonde fun a : Fin (β k) => (X ⟨k, a⟩ : MvPolynomial (Var β) K)).det

/-- The value of the signed sum. -/
theorem alternation_apply (P : MvPolynomial (Var β) K) :
    alternation K β P = ∑ e : ∀ k, Equiv.Perm (Fin (β k)),
      blockSign K e • rename (Equiv.sigmaCongrRight e) P := by
  simp [alternation]

omit [DecidableEq ι] in
/-- The square of a sign is one. -/
theorem blockSign_mul_self (e : ∀ k, Equiv.Perm (Fin (β k))) :
    blockSign K e * blockSign K e = 1 := by
  rw [blockSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- A signed sum is alternating. -/
theorem rename_alternation (e : ∀ k, Equiv.Perm (Fin (β k))) (P : MvPolynomial (Var β) K) :
    rename (Equiv.sigmaCongrRight e) (alternation K β P) = blockSign K e • alternation K β P := by
  rw [alternation_apply, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun f => ?_
  rw [map_smul, rename_rename, smul_smul]
  have h1 : blockSign K (e * f) = blockSign K e * blockSign K f := by
    simp only [blockSign, ← Finset.prod_mul_distrib, Pi.mul_apply, Equiv.Perm.sign_mul,
      Units.val_mul, Int.cast_mul]
  rw [Equiv.coe_mulLeft, h1, ← mul_assoc, blockSign_mul_self, one_mul]
  rfl

/-- On alternating polynomials the signed sum is multiplication by the number of
permutations. -/
theorem alternation_of_alternating {p : MvPolynomial (Var β) K}
    (hp : ∀ e, rename (Equiv.sigmaCongrRight e) p = blockSign K e • p) :
    alternation K β p = (Fintype.card (∀ k, Equiv.Perm (Fin (β k))) : K) • p := by
  rw [alternation_apply]
  simp only [hp, smul_smul, blockSign_mul_self, one_smul, Finset.sum_const, Finset.card_univ,
    Nat.cast_smul_eq_nsmul]

/-- The signed sum is self-adjoint for a residue with block-symmetric weight. -/
theorem coeffResidue_alternation_mul (γ : ι → ℤ) {w : MvPolynomial (Var β) K}
    (hw : w ∈ blockSymmetric K β) (P Q : MvPolynomial (Var β) K) :
    coeffResidue γ β w (alternation K β P * Q) = coeffResidue γ β w (P * alternation K β Q) := by
  rw [alternation_apply, alternation_apply, Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun e => ?_
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, Equiv.inv_apply]
  have h1 : blockSign K e⁻¹ = blockSign K e := by simp [blockSign]
  rw [h1]
  congr 1
  rw [← coeffResidue_rename γ hw e (P * _), map_mul (rename (Equiv.sigmaCongrRight e)),
    rename_rename]
  congr 2
  conv_lhs => rw [← AlgHom.id_apply (R := K) Q, ← rename_id]
  congr 2
  funext v
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact ((e v.1).apply_symm_apply v.2).symm

omit [DecidableEq ι] in
/-- The Vandermonde product is alternating. -/
theorem rename_blockVandermonde (e : ∀ k, Equiv.Perm (Fin (β k))) :
    rename (Equiv.sigmaCongrRight e) (blockVandermonde K β) =
      blockSign K e • blockVandermonde K β := by
  rw [blockVandermonde, map_prod, smul_eq_C_mul, blockSign, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [AlgHom.map_det, map_intCast,
    ← Matrix.det_permute (e k) (Matrix.vandermonde fun a : Fin (β k) =>
      (X ⟨k, a⟩ : MvPolynomial (Var β) K))]
  congr 1
  ext a b
  simp [Matrix.vandermonde]

/-- A difference of two variables divides what its substitution kills. -/
theorem X_sub_X_dvd_sub [DecidableEq σ] (u v : σ) (p : MvPolynomial σ K) :
    (X v - X u) ∣ p - aeval (Function.update X v (X u)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    obtain ⟨t, ht⟩ := hp
    rcases eq_or_ne i v with rfl | hi
    · rw [Function.update_self, show p * X i - aeval (Function.update X i (X u)) p * X u =
        (p - aeval (Function.update X i (X u)) p) * X i +
          aeval (Function.update X i (X u)) p * (X i - X u) by ring, ht]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_left _ _)
    · rw [Function.update_of_ne hi, ← sub_mul, ht]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- A difference of two variables is irreducible. -/
theorem irreducible_X_sub_X {u v : σ} (h : v ≠ u) :
    Irreducible (X v - X u : MvPolynomial σ K) := by
  classical
  have hc : coeff (Finsupp.single v 1) (X v - X u : MvPolynomial σ K) = 1 := by
    rw [coeff_sub, coeff_X, coeff_X, if_neg (fun e => h (Finsupp.single_left_injective
      one_ne_zero e).symm), if_pos rfl, sub_zero]
  refine irreducible_of_totalDegree_eq_one (le_antisymm ?_ ?_) fun x hx => ?_
  · exact (totalDegree_sub _ _).trans (by simp)
  · refine le_trans (le_of_eq ?_) (le_totalDegree (s := Finsupp.single v 1) ?_)
    · simp
    · rw [mem_support_iff, hc]; exact one_ne_zero
  · exact isUnit_of_dvd_one (hc ▸ hx (Finsupp.single v 1))

variable [CharZero K]

/-- **An alternating polynomial is the Vandermonde product times a block-symmetric one.** -/
theorem exists_eq_blockVandermonde_mul {p : MvPolynomial (Var β) K}
    (hp : ∀ e, rename (Equiv.sigmaCongrRight e) p = blockSign K e • p) :
    ∃ s ∈ blockSymmetric K β, p = blockVandermonde K β * s := by
  set f : (Σ k, Σ _ : Fin (β k), Fin (β k)) → MvPolynomial (Var β) K :=
    fun x => X ⟨x.1, x.2.2⟩ - X ⟨x.1, x.2.1⟩ with hf
  set t : Finset (Σ k, Σ _ : Fin (β k), Fin (β k)) :=
    Finset.univ.sigma fun k => (Finset.univ : Finset (Fin (β k))).sigma fun i => Finset.Ioi i
  have ht : ∀ x ∈ t, x.2.1 < x.2.2 := fun x hx =>
    Finset.mem_Ioi.1 (Finset.mem_sigma.1 (Finset.mem_sigma.1 hx).2).2
  have hne : ∀ x ∈ t, (⟨x.1, x.2.2⟩ : Var β) ≠ ⟨x.1, x.2.1⟩ := fun x hx h =>
    (ht x hx).ne' (eq_of_heq (Sigma.mk.inj h).2)
  have hprod : blockVandermonde K β = ∏ x ∈ t, f x := by
    rw [Finset.prod_sigma, blockVandermonde]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Matrix.det_vandermonde, Finset.prod_sigma]
  have hdvd : blockVandermonde K β ∣ p := by
    rw [hprod]
    refine Finset.prod_dvd_of_isRelPrime (fun x hx y hy hxy => ?_) fun x hx => ?_
    · refine (irreducible_X_sub_X (hne x hx)).isRelPrime_iff_not_dvd.2 fun hd => hxy ?_
      obtain ⟨c, hc⟩ := hd
      have h0 := congrArg (aeval (R := K) (Function.update (X : Var β → MvPolynomial (Var β) K)
        ⟨x.1, x.2.2⟩ (X ⟨x.1, x.2.1⟩))) hc
      simp only [hf, map_sub, map_mul, aeval_X, Function.update_self,
        Function.update_of_ne (hne x hx).symm, sub_self, zero_mul, sub_eq_zero] at h0
      obtain ⟨k, i, j⟩ := x
      obtain ⟨k', i', j'⟩ := y
      have hij := ht _ hx
      have hij' := ht _ hy
      have hne' := hne _ hy
      simp only [Function.update_apply] at h0
      split_ifs at h0 with e1 e2 e2
      · exact absurd (e1.trans e2.symm) hne'
      · obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.1 e1
        obtain rfl := eq_of_heq ha
        obtain rfl : i = i' := eq_of_heq (Sigma.mk.inj_iff.1 (X_injective h0)).2
        rfl
      · obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.1 e2
        obtain rfl := eq_of_heq ha
        obtain rfl : j' = i := eq_of_heq (Sigma.mk.inj_iff.1 (X_injective h0)).2
        exact absurd hij' (lt_asymm hij)
      · exact absurd (X_injective h0) hne'
    · set e : ∀ k, Equiv.Perm (Fin (β k)) := Pi.mulSingle x.1 (Equiv.swap x.2.1 x.2.2)
      have hs : blockSign K e = -1 := by
        rw [blockSign, Fintype.prod_eq_single x.1 fun k hk => by
          simp [e, Pi.mulSingle_eq_of_ne hk]]
        simp [e, Equiv.Perm.sign_swap (ht x hx).ne]
      set g : Var β → MvPolynomial (Var β) K :=
        Function.update X ⟨x.1, x.2.2⟩ (X ⟨x.1, x.2.1⟩)
      have hg : g ∘ Equiv.sigmaCongrRight e = g := by
        funext ⟨k, a⟩
        rcases eq_or_ne k x.1 with rfl | hk
        · rcases eq_or_ne a x.2.1 with rfl | h1
          · simp [g, e, (ht x hx).ne]
          rcases eq_or_ne a x.2.2 with rfl | h2
          · simp [g, e, (ht x hx).ne]
          · simp [g, e, Equiv.swap_apply_of_ne_of_ne h1 h2]
        · simp [g, e, Pi.mulSingle_eq_of_ne hk]
      have h1 : aeval g p = -aeval g p := by
        have := congrArg (aeval g) (hp e)
        rwa [aeval_rename, hg, hs, neg_one_smul, map_neg] at this
      have h2 : aeval g p = 0 := by
        have h3 : (2 : MvPolynomial (Var β) K) * aeval g p = 0 := by linear_combination h1
        exact (mul_eq_zero.1 h3).resolve_left two_ne_zero
      simpa [g, h2] using X_sub_X_dvd_sub (K := K) (⟨x.1, x.2.1⟩ : Var β) ⟨x.1, x.2.2⟩ p
  obtain ⟨s, hs⟩ := hdvd
  refine ⟨s, fun e => ?_, hs⟩
  have h0 : blockSign K e • blockVandermonde K β ≠ 0 := by
    refine smul_ne_zero (fun h => one_ne_zero (α := K) ?_) ?_
    · rw [← blockSign_mul_self (K := K) e, h, zero_mul]
    · rw [hprod, Finset.prod_ne_zero_iff]
      exact fun x hx => (irreducible_X_sub_X (hne x hx)).ne_zero
  refine mul_left_cancel₀ h0 ?_
  conv_rhs => rw [smul_mul_assoc, ← hs, ← hp e, hs, map_mul, rename_blockVandermonde]

omit [CharZero K] [DecidableEq ι] in
/-- The discriminant is a nonzero multiple of the square of the Vandermonde product. -/
theorem exists_blockDiscriminant_eq :
    ∃ c : K, c ≠ 0 ∧
      blockDiscriminant K β = C c * (blockVandermonde K β * blockVandermonde K β) := by
  refine ⟨∏ k : ι, ∏ a : Fin (β k), (-1) ^ (Finset.Ioi a).card, ?_, ?_⟩
  · simp [Finset.prod_ne_zero_iff]
  rw [blockDiscriminant, blockVandermonde, ← Finset.prod_mul_distrib, map_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Matrix.det_vandermonde]
  set x : Fin (β k) → MvPolynomial (Var β) K := fun a => X ⟨k, a⟩
  have h1 : ∀ a, ∏ b ∈ Finset.univ.erase a, (x a - x b) =
      (∏ b ∈ Finset.Iio a, (x a - x b)) * ∏ b ∈ Finset.Ioi a, (x a - x b) := fun a => by
    rw [← Finset.prod_union (Finset.disjoint_left.2 fun b h h' =>
      lt_asymm (Finset.mem_Iio.1 h) (Finset.mem_Ioi.1 h'))]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext b
    simp [lt_or_lt_iff_ne]
  have h2 : ∀ a, ∏ b ∈ Finset.Ioi a, (x a - x b) =
      (-1) ^ (Finset.Ioi a).card * ∏ b ∈ Finset.Ioi a, (x b - x a) := fun a => by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun b _ => by ring
  have h3 : ∏ a, ∏ b ∈ Finset.Iio a, (x a - x b) = ∏ a, ∏ b ∈ Finset.Ioi a, (x b - x a) :=
    Finset.prod_comm' fun a b => by simp
  rw [Finset.prod_congr rfl fun a _ => h1 a, Finset.prod_mul_distrib, h3,
    Finset.prod_congr rfl fun a _ => h2 a, Finset.prod_mul_distrib, map_prod]
  simp only [map_pow, map_neg, map_one]
  ring

/-- **Symmetrisation**: for a block-symmetric weight and units `h`, `k` the pairing
`(F, G) ↦ L (G * k * Alt (h * F))` has the rank of the residue pairing. -/
theorem finrank_range_alternation_pairing (γ : ι → ℤ) {w h k : MvPolynomial (Var β) K}
    (hw : w ∈ blockSymmetric K β) (hh : constantCoeff h ≠ 0) (hk : constantCoeff k ≠ 0)
    {B : MvPolynomial (Var β) K →ₗ[K] Module.Dual K (MvPolynomial (Var β) K)}
    (hB : ∀ F G, B F G = coeffResidue γ β w (G * k * alternation K β (h * F))) :
    Module.finrank K (LinearMap.range B) = rank K γ β w := by
  set L := coeffResidue γ β w with hL
  set A : MvPolynomial (Var β) K →ₗ[K] Module.Dual K (MvPolynomial (Var β) K) :=
    (LinearMap.mul K _).compr₂ L ∘ₗ alternation K β with hA
  have hA' : ∀ F G, A F G = L (alternation K β F * G) := fun F G => rfl
  obtain ⟨h', -, hh'⟩ := exists_coeffResidue_inverse γ hh
  obtain ⟨k', -, hk'⟩ := exists_coeffResidue_inverse γ hk
  -- remove `k`, then `h`
  have e1 : LinearMap.ker B = LinearMap.ker (A ∘ₗ LinearMap.mulLeft K h) := by
    ext F
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, hA', hB]
    refine ⟨fun H G => ?_, fun H G => ?_⟩
    · rw [← hk', ← H (G * k')]
      congr 1
      ring
    · rw [← H (G * k), mul_comm]
  have e2 : LinearMap.range (A ∘ₗ LinearMap.mulLeft K h) = LinearMap.range A := by
    refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
    rintro _ ⟨F, rfl⟩
    refine ⟨h' * F, LinearMap.ext fun G => ?_⟩
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hA', hA', hL,
      coeffResidue_alternation_mul γ hw, coeffResidue_alternation_mul γ hw, ← mul_assoc h,
      mul_assoc (h * h'), hh']
  -- the alternating polynomials
  set S : blockSymmetric K β →ₗ[K] Module.Dual K (MvPolynomial (Var β) K) :=
    (LinearMap.mul K _).compr₂ L ∘ₗ LinearMap.mulLeft K (blockVandermonde K β) ∘ₗ
      (blockSymmetric K β).val.toLinearMap with hS
  have hS' : ∀ s G, S s G = L (blockVandermonde K β * s * G) := fun s G => rfl
  have hN : (Fintype.card (∀ k, Equiv.Perm (Fin (β k))) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have halt : ∀ s : blockSymmetric K β, alternation K β (blockVandermonde K β * s) =
      (Fintype.card (∀ k, Equiv.Perm (Fin (β k))) : K) • (blockVandermonde K β * s) := fun s =>
    alternation_of_alternating fun e => by
      rw [map_mul, rename_blockVandermonde, s.2 e, smul_mul_assoc]
  have e3 : LinearMap.range A = LinearMap.range S := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨F, rfl⟩
      obtain ⟨s, hs, he⟩ := exists_eq_blockVandermonde_mul fun e => rename_alternation e F
      exact ⟨⟨s, hs⟩, LinearMap.ext fun G => by rw [hS', hA', he]⟩
    · rintro _ ⟨s, rfl⟩
      refine ⟨(Fintype.card (∀ k, Equiv.Perm (Fin (β k))) : K)⁻¹ • (blockVandermonde K β * s),
        LinearMap.ext fun G => ?_⟩
      rw [hA', hS', map_smul, halt, smul_smul, inv_mul_cancel₀ hN, one_smul]
  obtain ⟨c, hc, hcd⟩ := exists_blockDiscriminant_eq (K := K) (β := β)
  have hP : ∀ s t : blockSymmetric K β, pairing K γ β w s t =
      c * L (blockVandermonde K β * s * (blockVandermonde K β * t)) := fun s t => by
    change residue K γ β w ((s : MvPolynomial (Var β) K) * t) = _
    rw [residue_eq_coeffResidue, hcd, mul_comm _ w, ← coeffResidue_mul, ← smul_eq_mul c,
      ← map_smul, smul_eq_C_mul]
    congr 1
    ring
  have e4 : LinearMap.ker S = LinearMap.ker (pairing K γ β w) := by
    ext s
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, hS', hP]
    refine ⟨fun H t => by rw [H, mul_zero], fun H G => ?_⟩
    obtain ⟨t, ht, he⟩ := exists_eq_blockVandermonde_mul fun e => rename_alternation e G
    have h1 := coeffResidue_alternation_mul γ hw (blockVandermonde K β * s) G
    rw [halt, he, smul_mul_assoc, map_smul, (mul_eq_zero.1 (H ⟨t, ht⟩)).resolve_left hc,
      smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hN
  rw [finrank_range_eq_of_ker_eq e1, e2, e3, finrank_range_eq_of_ker_eq e4, rank]

end Alternation

end Cluster.ResidueRank

end
