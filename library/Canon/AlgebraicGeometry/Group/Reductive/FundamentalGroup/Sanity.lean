import Canon.AlgebraicGeometry.Group.Reductive.FundamentalGroup
import Canon.LinearAlgebra.RootSystem.GoodPrime.Sanity

noncomputable section

open RootPairing GoodPrimeSanity

namespace BadPrimeProductSanity

/-- The roots of `G₂`, in the basis of simple roots. -/
def rootG2 : Fin 12 → V :=
  ![![1, 0], ![0, 1], ![1, 1], ![2, 1], ![3, 1], ![3, 2],
    ![-1, 0], ![0, -1], ![-1, -1], ![-2, -1], ![-3, -1], ![-3, -2]]

/-- The coroots of `G₂`, as vectors `c` for the functionals `v ↦ ⟨v, c⟩`. -/
def corootG2 : Fin 12 → V :=
  ![![2, -3], ![-1, 2], ![-1, 3], ![1, 0], ![1, -1], ![0, 1],
    ![-2, 3], ![1, -2], ![1, -3], ![-1, 0], ![-1, 1], ![0, -1]]

/-- The reflection permutations of `G₂`: `reflG2 i j` indexes `s_{γ_i}(γ_j)`. -/
def reflG2 : Fin 12 → Fin 12 → Fin 12 :=
  ![![6, 4, 3, 2, 1, 5, 0, 10, 9, 8, 7, 11], ![2, 7, 0, 3, 5, 4, 8, 1, 6, 9, 11, 10],
    ![3, 11, 8, 0, 4, 7, 9, 5, 2, 6, 10, 1], ![8, 1, 6, 9, 11, 10, 2, 7, 0, 3, 5, 4],
    ![9, 5, 2, 6, 10, 1, 3, 11, 8, 0, 4, 7], ![0, 10, 9, 8, 7, 11, 6, 4, 3, 2, 1, 5],
    ![6, 4, 3, 2, 1, 5, 0, 10, 9, 8, 7, 11], ![2, 7, 0, 3, 5, 4, 8, 1, 6, 9, 11, 10],
    ![3, 11, 8, 0, 4, 7, 9, 5, 2, 6, 10, 1], ![8, 1, 6, 9, 11, 10, 2, 7, 0, 3, 5, 4],
    ![9, 5, 2, 6, 10, 1, 3, 11, 8, 0, 4, 7], ![0, 10, 9, 8, 7, 11, 6, 4, 3, 2, 1, 5]]

lemma reflG2_involutive (i : Fin 12) : Function.Involutive (reflG2 i) := by
  have h : ∀ i x, reflG2 i (reflG2 i x) = x := by decide
  exact h i

lemma rootG2_injective : Function.Injective rootG2 := by decide

lemma corootG2_injective : Function.Injective corootG2 := by decide

/-- The root pairing of type `G₂` on `ℤ²`. -/
def G2 : RootPairing (Fin 12) ℤ V (Module.Dual ℤ V) where
  toLinearMap := Module.Dual.eval ℤ V
  root := ⟨rootG2, rootG2_injective⟩
  coroot := ⟨fun i => dual (corootG2 i), dual_injective.comp corootG2_injective⟩
  root_coroot_two i := by
    change pair (rootG2 i) (corootG2 i) = 2
    revert i
    decide
  reflectionPerm i := Function.Involutive.toPerm (reflG2 i) (reflG2_involutive i)
  reflectionPerm_root i j := by
    change rootG2 j - pair (rootG2 j) (corootG2 i) • rootG2 i = rootG2 (reflG2 i j)
    revert i j
    decide
  reflectionPerm_coroot i j := by
    change dual (corootG2 j) - pair (rootG2 i) (corootG2 j) • dual (corootG2 i) =
      dual (corootG2 (reflG2 i j))
    rw [← map_smul, ← map_sub]
    congr 1
    revert i j
    decide

lemma G2_root_apply (i : Fin 12) : G2.root i = rootG2 i := rfl

lemma G2_coroot_apply (i : Fin 12) : G2.coroot i = dual (corootG2 i) := rfl

lemma pairingIn_G2 (i j : Fin 12) : G2.pairingIn ℤ i j = pair (rootG2 i) (corootG2 j) := by
  have h := G2.algebraMap_pairingIn ℤ i j
  rw [Algebra.algebraMap_self_apply] at h
  rw [h, ← root_coroot_eq_pairing]
  rfl

/-- The cone `ℕα + ℕβ = {v | 0 ≤ v₀, 0 ≤ v₁}`. -/
def coneG2 : AddSubmonoid V where
  carrier := {v | 0 ≤ v 0 ∧ 0 ≤ v 1}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    show 0 ≤ (a + b) 0 ∧ 0 ≤ (a + b) 1
    simp only [Pi.add_apply]
    exact ⟨by omega, by omega⟩
  zero_mem' := by simp only [Fin.isValue, Set.mem_ofPred_eq, Pi.zero_apply, Std.le_refl,
      and_self]

lemma mem_closure_G2 (v : V) :
    v ∈ AddSubmonoid.closure (G2.root '' {0, 1}) ↔ 0 ≤ v 0 ∧ 0 ≤ v 1 := by
  constructor
  · intro hv
    have hle : AddSubmonoid.closure (G2.root '' {0, 1}) ≤ coneG2 := by
      rw [AddSubmonoid.closure_le]
      rintro _ ⟨j, hj, rfl⟩
      rcases hj with rfl | rfl
      · exact (by decide : 0 ≤ rootG2 0 0 ∧ 0 ≤ rootG2 0 1)
      · exact (by decide : 0 ≤ rootG2 1 0 ∧ 0 ≤ rootG2 1 1)
    exact hle hv
  · rintro ⟨h0, h1⟩
    have hv : v = (v 0).toNat • G2.root 0 + (v 1).toNat • G2.root 1 := by
      funext k
      revert k
      rw [Fin.forall_fin_two]
      simp only [Fin.isValue, G2_root_apply, rootG2, Matrix.cons_val_zero, Matrix.smul_cons,
          Int.nsmul_eq_mul, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, mul_one, mul_zero,
          Matrix.smul_empty, Matrix.cons_val_one, Pi.add_apply, add_zero, zero_add,
          Matrix.cons_val_fin_one, and_self]
    rw [hv]
    exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem G2.root
      (by simp only [Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff, zero_ne_one,
          or_false] : (0 : Fin 12) ∈ ({0, 1} : Set (Fin 12))))) _)
      (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem G2.root
      (by simp only [Fin.isValue, Set.mem_insert_iff, one_ne_zero, Set.mem_singleton_iff,
          or_true] : (1 : Fin 12) ∈ ({0, 1} : Set (Fin 12))))) _)

lemma coroot_mem_G2 (c : V) (n m : ℕ) (h : c = n • corootG2 0 + m • corootG2 1) :
    dual c ∈ AddSubmonoid.closure (G2.coroot '' {0, 1}) := by
  rw [h, map_add, map_nsmul, map_nsmul]
  exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem G2.coroot
    (by simp only [Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff, zero_ne_one,
        or_false] : (0 : Fin 12) ∈ ({0, 1} : Set (Fin 12))))) _)
    (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem G2.coroot
    (by simp only [Fin.isValue, Set.mem_insert_iff, one_ne_zero, Set.mem_singleton_iff,
        or_true] : (1 : Fin 12) ∈ ({0, 1} : Set (Fin 12))))) _)

/-- The base `{α, β}` of `G₂`. -/
def bG2 : G2.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Fin.isValue, G2_root_apply, rootG2, Matrix.cons_val_zero, Matrix.smul_cons,
        Int.zsmul_eq_mul, mul_one, mul_zero, Matrix.smul_empty, Matrix.cons_val_one,
        Pi.add_apply, add_zero, zero_add, Pi.zero_apply, Matrix.cons_val_fin_one] at h0 h1
    exact ⟨h0, h1⟩
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := LinearMap.congr_fun h ![1, 0]
    have h1 := LinearMap.congr_fun h ![0, 1]
    simp only [Fin.isValue, G2_coroot_apply, corootG2, Int.reduceNeg, Matrix.cons_val_zero,
        Matrix.cons_val_one, LinearMap.add_apply, LinearMap.smul_apply, dual_apply, pair, mul_one,
        Matrix.cons_val_fin_one, mul_neg, neg_zero, add_zero, Int.zsmul_eq_mul, zero_mul,
        LinearMap.zero_apply, zero_add, one_mul] at h0 h1
    exact ⟨by omega, by omega⟩
  root_mem_or_neg_mem i := by
    rw [Finset.coe_insert, Finset.coe_singleton, mem_closure_G2, mem_closure_G2, G2_root_apply]
    revert i
    decide
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_insert, Finset.coe_singleton, G2_coroot_apply, ← map_neg]
    fin_cases i
    · exact Or.inl (coroot_mem_G2 _ 1 0 (by decide))
    · exact Or.inl (coroot_mem_G2 _ 0 1 (by decide))
    · exact Or.inl (coroot_mem_G2 _ 1 3 (by decide))
    · exact Or.inl (coroot_mem_G2 _ 2 3 (by decide))
    · exact Or.inl (coroot_mem_G2 _ 1 1 (by decide))
    · exact Or.inl (coroot_mem_G2 _ 1 2 (by decide))
    · exact Or.inr (coroot_mem_G2 _ 1 0 (by decide))
    · exact Or.inr (coroot_mem_G2 _ 0 1 (by decide))
    · exact Or.inr (coroot_mem_G2 _ 1 3 (by decide))
    · exact Or.inr (coroot_mem_G2 _ 2 3 (by decide))
    · exact Or.inr (coroot_mem_G2 _ 1 1 (by decide))
    · exact Or.inr (coroot_mem_G2 _ 1 2 (by decide))

lemma support_bG2 : bG2.support = {0, 1} := rfl

lemma mem_closure_bG2 (v : V) :
    v ∈ AddSubmonoid.closure (G2.root '' bG2.support) ↔ 0 ≤ v 0 ∧ 0 ≤ v 1 := by
  rw [support_bG2, Finset.coe_insert, Finset.coe_singleton]
  exact mem_closure_G2 v

/-- In `G₂` every root lies below `3α + 2β`, so `3α + 2β` is the only maximal root. -/
lemma maximal_bG2 (i : Fin 12) :
    (∀ j, G2.root j - G2.root i ∈ AddSubmonoid.closure (G2.root '' bG2.support) → j = i) ↔
      i = 5 := by
  simp only [mem_closure_bG2, G2_root_apply]
  revert i
  decide

/-- The coefficients of the highest root `3α + 2β` of `G₂` in the simple roots. -/
lemma repr_bG2_five (k : bG2.support) :
    bG2.toWeightBasisInt.repr (G2.rootSpanMem ℤ 5) k = if (k : Fin 12) = 0 then 3 else 2 := by
  have h : G2.rootSpanMem ℤ 5 = (3 : ℤ) • bG2.toWeightBasisInt ⟨0, by simp only [support_bG2,
      Fin.isValue, Finset.mem_insert, Finset.mem_singleton, zero_ne_one, or_false]⟩ +
      (2 : ℤ) • bG2.toWeightBasisInt ⟨1, by simp only [support_bG2, Fin.isValue, Finset.mem_insert,
          one_ne_zero, Finset.mem_singleton, or_true]⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, Base.coe_toWeightBasisInt_apply,
      G2_root_apply]
    decide
  rw [h, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
  obtain ⟨k, hk⟩ := k
  simp only [support_bG2, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl <;> simp only [Fin.isValue, Finsupp.smul_single, Int.zsmul_eq_mul,
      mul_one, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      ↓reduceIte, add_eq_left, ite_eq_right_iff, OfNat.ofNat_ne_zero, imp_false, ne_eq, one_ne_zero,
      add_eq_right] <;>
    exact fun h => absurd (congrArg Subtype.val h)
      (by first | (show ¬ (1 : Fin 12) = 0; decide) | (show ¬ (0 : Fin 12) = 1; decide))

/-- `α ↦ 0`, `β ↦ 1`: the simple roots of `G₂` indexed by `Fin 2`. -/
def eG2 : Fin 2 ≃ bG2.support where
  toFun k := ⟨![0, 1] k, by fin_cases k <;> simp only [support_bG2, Fin.isValue,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Matrix.cons_val_zero, Finset.mem_insert,
      Finset.mem_singleton, zero_ne_one, or_false, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_ne_zero, or_true]⟩
  invFun x := if (x : Fin 12) = 0 then 0 else 1
  left_inv k := by fin_cases k <;> rfl
  right_inv := by
    rintro ⟨x, hx⟩
    simp only [support_bG2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rfl

/-- The Cartan matrix `((2, -1), (-3, 2))` of `G₂` has determinant `1`. -/
lemma det_bG2 : bG2.cartanMatrix.det = 1 := by
  rw [← Matrix.det_submatrix_equiv_self eG2, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Base.cartanMatrixIn_def, pairingIn_G2]
  decide

/-- The maximal root of `A₁` is the simple root `α = e₁ - e₂`. -/
lemma maximal_bA1 (i : Fin 2)
    (hi : ∀ j, A1.root j - A1.root i ∈ AddSubmonoid.closure (A1.root '' bA1.support) → j = i) :
    i = 0 := by
  refine (hi 0 ?_).symm
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, sub_self, zero_mem]
  · change A1.root 0 - A1.root 1 ∈ _
    rw [show A1.root 0 - A1.root 1 = 2 • A1.root 0 from
      (by decide : rootA1 0 - rootA1 1 = 2 • rootA1 0)]
    exact nsmul_mem (AddSubmonoid.subset_closure
      (Set.mem_image_of_mem A1.root
        (by simp only [support_bA1, Fin.isValue, Finset.coe_singleton,
            Set.mem_singleton_iff] : (0 : Fin 2) ∈ (bA1.support : Set (Fin 2))))) 2

/-- Every prime is good for `A₁`: the highest root is simple, with coefficient `1`. -/
lemma isGoodPrime_bA1 (p : ℕ) (hp : p.Prime) : bA1.IsGoodPrime p := by
  refine ⟨hp, fun i hi k hdvd => ?_⟩
  exfalso
  have h0 : (0 : Fin 2) ∈ bA1.support := by simp only [support_bA1, Fin.isValue,
      Finset.mem_singleton]
  obtain rfl := maximal_bA1 i hi
  have hk : k = ⟨0, h0⟩ := by
    obtain ⟨k, hk⟩ := k
    simp only [support_bA1, Finset.mem_singleton] at hk
    subst hk
    rfl
  have hspan : A1.rootSpanMem ℤ 0 = bA1.toWeightBasisInt ⟨0, h0⟩ :=
    Subtype.ext (by simp only [Fin.isValue, Base.coe_toWeightBasisInt_apply])
  rw [hspan, Module.Basis.repr_self, hk, Finsupp.single_eq_same] at hdvd
  exact hp.not_dvd_one (by exact_mod_cast hdvd)

/-- The Cartan determinant of `A₁` is `2`. -/
lemma det_bA1 : bA1.cartanMatrix.det = 2 := by
  rw [Matrix.det_eq_elem_of_card_eq_one (by simp only [support_bA1, Fin.isValue,
      Finset.mem_singleton, Fintype.card_unique]) ⟨0, by simp only [support_bA1, Fin.isValue,
      Finset.mem_singleton]⟩, Base.cartanMatrix_apply_same]

/-- A prime other than `2` and `3` is good for `G₂` (coefficients `3, 2` of `3α + 2β`). -/
lemma isGoodPrime_bG2 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : bG2.IsGoodPrime p := by
  refine ⟨hp, fun i hi k hk => ?_⟩
  obtain rfl := (maximal_bG2 i).1 hi
  rw [repr_bG2_five] at hk ⊢
  split_ifs at hk ⊢
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (by exact_mod_cast hk)) h3
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast hk)) h2

/-- A prime dividing `2` or `4` is `2`. -/
lemma eq_two_of_dvd_four (p : ℕ) (hp : p.Prime) (h : p ∣ 4) : p = 2 :=
  (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
    (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h))

/-- Test (exceptional type, `B = {2, 3}` for `G₂`): `N_{G₂} = 6`. The Cartan determinant of
`G₂` is `1`, so `2` and `3` are bad only through the coefficients `3, 2` of `3α + 2β`. 
Catalogue: rt-not-ng-product-bad-primes-g. -/
theorem badPrimeProduct_bG2 : bG2.badPrimeProduct = 6 := by
  have hset : {p : ℕ | p.Prime ∧ ¬ bG2.IsVeryGoodPrime p} = {2, 3} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hb⟩
      by_contra h
      refine hb ⟨isGoodPrime_bG2 p hp (fun h2 => h (Or.inl h2)) (fun h3 => h (Or.inr h3)), ?_⟩
      rw [det_bG2]
      exact fun h1 => hp.not_dvd_one (by exact_mod_cast h1)
    · rintro (rfl | rfl)
      · refine ⟨Nat.prime_two, ?_⟩
        rintro ⟨⟨-, h⟩, -⟩
        have h1 := h 5 ((maximal_bG2 5).2 rfl) ⟨1, by simp only [support_bG2, Fin.isValue,
            Finset.mem_insert, one_ne_zero, Finset.mem_singleton, or_true]⟩
        rw [repr_bG2_five] at h1
        exact absurd (h1 (by decide)) (by decide)
      · refine ⟨Nat.prime_three, ?_⟩
        rintro ⟨⟨-, h⟩, -⟩
        have h1 := h 5 ((maximal_bG2 5).2 rfl) ⟨0, by simp only [support_bG2, Fin.isValue,
            Finset.mem_insert, Finset.mem_singleton, zero_ne_one, or_false]⟩
        rw [repr_bG2_five] at h1
        exact absurd (h1 (by decide)) (by decide)
  rw [Base.badPrimeProduct, hset, finprod_mem_pair (by decide)]
  rfl

/-- If the primes that are not very good are exactly `2`, then `N = 2`. -/
lemma badPrimeProduct_eq_two {ι : Type*} [Finite ι] [DecidableEq ι]
    {P : RootPairing ι ℤ V (Module.Dual ℤ V)} (b : P.Base)
    (h : ∀ p : ℕ, p.Prime → (¬ b.IsVeryGoodPrime p ↔ p = 2)) : b.badPrimeProduct = 2 := by
  have hset : {p : ℕ | p.Prime ∧ ¬ b.IsVeryGoodPrime p} = {2} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hp, hb⟩ => (h p hp).1 hb, by rintro rfl; exact ⟨Nat.prime_two, (h 2
      Nat.prime_two).2 rfl⟩⟩
  rw [Base.badPrimeProduct, hset, finprod_mem_singleton]

/-- Test (type `A_n`, `B` = the prime divisors of `n + 1`): `N_{SL₂} = 2`, although every prime
is good for `A₁`. 
Catalogue: rt-not-ng-product-bad-primes-g. -/
theorem badPrimeProduct_bA1 : bA1.badPrimeProduct = 2 := by
  refine badPrimeProduct_eq_two bA1 fun p hp => ⟨fun hb => ?_, ?_⟩
  · by_contra h2
    refine hb ⟨isGoodPrime_bA1 p hp, ?_⟩
    rw [det_bA1]
    exact fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h))
  · rintro rfl
    exact isGoodPrime_bA1_two_and_not_isVeryGoodPrime.2

/-- Test (reducible, `B` is the union over the factors): `N_{SL₂ × SL₂} = 2`, not `4`: the bad
prime `2` of the two factors is counted once, although the Cartan determinant is `4`. 
Catalogue: rt-not-ng-product-bad-primes-g. -/
theorem badPrimeProduct_bAA : bAA.badPrimeProduct = 2 := by
  refine badPrimeProduct_eq_two bAA fun p hp => ⟨fun hb => ?_, ?_⟩
  · by_contra h2
    refine hb ⟨isGoodPrime_bAA p hp, ?_⟩
    rw [det_bAA]
    exact fun h => h2 (eq_two_of_dvd_four p hp (by exact_mod_cast h))
  · rintro rfl
    exact not_isVeryGoodPrime_bAA_two

/-- Degenerate (torus): for a root pairing with no roots every prime is very good, so `N = 1`. 
Catalogue: rt-not-ng-product-bad-primes-g. -/
theorem badPrimeProduct_of_isEmpty {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]
    [IsEmpty ι] [Finite ι] [DecidableEq ι] (b : P.Base) : b.badPrimeProduct = 1 := by
  have hset : {p : ℕ | p.Prime ∧ ¬ b.IsVeryGoodPrime p} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun hp => (isGoodPrime_iff_and_isVeryGoodPrime_iff_of_isEmpty b p).2.2 hp
  rw [Base.badPrimeProduct, hset, finprod_mem_empty]

end BadPrimeProductSanity
