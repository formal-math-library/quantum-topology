/-
The algebra of symmetric functions of one part of the blocks modulo those of the whole blocks.
-/
import Canon.Lemmas.Cluster.ResidueRank.Move.Splitting
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Lifts

/-!
# The algebra of a part of the blocks

In the quotient `Coinvariant K n` of the polynomials in blocks of `n k` variables by the
coefficients of `∏ (y - x) - y ^ n k`, the functional `coinvariantForm` is defined. When each
block is split in two parts, the symmetric polynomials in either part have the same image, and the
functional there is the residue of the Grassmannians of either part.

## Main results

* `Cluster.ResidueRank.coinvariantForm_eq_zero`: the functional kills the relations.
* `Cluster.ResidueRank.flagAlgebra_swap`: both parts give the same algebra.
* `Cluster.ResidueRank.exists_partHom_eq`: symmetric polynomials map onto the algebra.
* `Cluster.ResidueRank.exists_flagForm_partHom`: the functional is the residue.
-/

noncomputable section

open MvPolynomial

namespace Cluster.ResidueRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {β : ι → ℕ}

/-- The monic polynomial with the variables of a block as roots. -/
def blockPoly (K : Type*) [CommRing K] (β : ι → ℕ) (k : ι) :
    Polynomial (MvPolynomial (Var β) K) :=
  ∏ a : Fin (β k), (Polynomial.X - Polynomial.C (X ⟨k, a⟩))

omit [Fintype ι] [DecidableEq ι] in
/-- It is monic. -/
theorem monic_blockPoly (k : ι) : (blockPoly K β k).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

omit [Fintype ι] [DecidableEq ι] in
/-- Its degree is the size of the block. -/
theorem natDegree_blockPoly (k : ι) : (blockPoly K β k).natDegree = β k := by
  rw [blockPoly, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- Permutations of the blocks fix it. -/
theorem map_rename_blockPoly (e : ∀ k, Equiv.Perm (Fin (β k))) (k : ι) :
    (blockPoly K β k).map (rename (Equiv.sigmaCongrRight e)).toRingHom = blockPoly K β k := by
  rw [blockPoly, Polynomial.map_prod]
  exact Fintype.prod_equiv (e k) _ _ fun a => by simp [Equiv.sigmaCongrRight]

omit [Fintype ι] [DecidableEq ι] in
/-- Its coefficients are block-symmetric. -/
theorem coeff_blockPoly_mem (k : ι) (i : ℕ) :
    (blockPoly K β k).coeff i ∈ blockSymmetric K β := fun e => by
  conv_rhs => rw [← map_rename_blockPoly e k, Polynomial.coeff_map]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Its coefficients are the signed elementary symmetric polynomials. -/
theorem coeff_blockPoly {k : ι} {i : ℕ} (h : i ≤ β k) :
    (blockPoly K β k).coeff i = ∑ t ∈ (Finset.univ : Finset (Fin (β k))).powersetCard (β k - i),
      ∏ a ∈ t, -(X ⟨k, a⟩ : MvPolynomial (Var β) K) := by
  rw [blockPoly]
  simp only [sub_eq_add_neg, ← Polynomial.C_neg]
  rw [Finset.prod_X_add_C_coeff _ _ (by simpa using h), Finset.card_univ, Fintype.card_fin]

/-- The signed sum commutes with block-symmetric factors. -/
theorem alternation_mul_of_mem {s : MvPolynomial (Var β) K} (hs : s ∈ blockSymmetric K β)
    (p : MvPolynomial (Var β) K) : alternation K β (s * p) = s * alternation K β p := by
  simp only [alternation_apply, Finset.mul_sum, map_mul, hs _, mul_smul_comm]

/-- The Vandermonde product is the signed sum of the staircase monomial. -/
theorem alternation_staircase :
    alternation K β (monomial (Finsupp.equivFunOnFinite.symm fun v : Var β => (v.2 : ℕ)) 1) =
      blockVandermonde K β := by
  rw [alternation_monomial]
  rfl

/-- An alternating polynomial has no coefficient at exponents repeating in a block. -/
theorem coeff_alternation_eq_zero [CharZero K] (p : MvPolynomial (Var β) K) (d : Var β →₀ ℕ)
    {k : ι} {a b : Fin (β k)} (hab : a ≠ b) (h : d ⟨k, a⟩ = d ⟨k, b⟩) :
    coeff d (alternation K β p) = 0 := by
  set e : ∀ k, Equiv.Perm (Fin (β k)) := Pi.mulSingle k (Equiv.swap a b)
  have hs : blockSign K e = -1 := by
    rw [blockSign, Fintype.prod_eq_single k fun j hj => by
      simp [e, Pi.mulSingle_eq_of_ne hj]]
    simp [e, Equiv.Perm.sign_swap hab]
  have hd : Finsupp.mapDomain (Equiv.sigmaCongrRight e) d = d := by
    ext ⟨j, c⟩
    rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]
    rcases eq_or_ne j k with rfl | hj
    · rcases eq_or_ne c a with rfl | ha
      · simp [e, Equiv.sigmaCongrRight, h]
      rcases eq_or_ne c b with rfl | hb
      · simp [e, Equiv.sigmaCongrRight, h]
      · simp [e, Equiv.sigmaCongrRight, Equiv.swap_apply_of_ne_of_ne ha hb]
    · simp [e, Equiv.sigmaCongrRight, Pi.mulSingle_eq_of_ne hj, Equiv.Perm.one_def]
  have h1 := congrArg (coeff (Finsupp.mapDomain (Equiv.sigmaCongrRight e) d))
    (rename_alternation e p)
  rw [coeff_rename_mapDomain _ (Equiv.injective _), hd, hs, coeff_smul, neg_one_smul] at h1
  exact CharZero.eq_neg_self_iff.1 h1

/-- The coefficient functional of the full flags. -/
def coinvariantForm (K : Type*) [Field K] (n : ι → ℕ) : MvPolynomial (Var n) K →ₗ[K] K :=
  coeffResidue (fun k => (n k : ℤ)) n (blockVandermonde K n)

variable {n : ι → ℕ}

omit [DecidableEq ι] in
/-- The residue at a weight with all exponents positive. -/
theorem coeffResidue_apply {γ : ι → ℤ} (hγ : ∀ v : Var β, 0 < γ v.1)
    (w p : MvPolynomial (Var β) K) : coeffResidue γ β w p =
      coeff (Finsupp.equivFunOnFinite.symm fun v : Var β => (γ v.1 - 1).toNat) (w * p) := by
  rw [coeffResidue, if_pos hγ]
  rfl

/-- The relations of the coinvariants. -/
def relationIdeal (K : Type*) [Field K] (n : ι → ℕ) : Ideal (MvPolynomial (Var n) K) :=
  Ideal.span (Set.range fun v : Var n => (blockPoly K n v.1).coeff v.2)

/-- The functional kills the relations. -/
theorem coinvariantForm_eq_zero [CharZero K] {p : MvPolynomial (Var n) K}
    (hp : p ∈ relationIdeal K n) : coinvariantForm K n p = 0 := by
  refine Submodule.span_induction (p := fun p _ => ∀ g, coinvariantForm K n (g * p) = 0)
    ?_ (by simp) (fun x y _ _ hx hy g => by rw [mul_add, map_add, hx, hy, add_zero])
    (fun c x _ hx g => by rw [smul_eq_mul, ← mul_assoc, hx]) hp 1 |> fun h => by
      rwa [one_mul] at h
  rintro _ ⟨⟨k, i⟩, rfl⟩ g
  have hpos : ∀ v : Var n, 0 < (n v.1 : ℤ) := fun v => by
    have := v.2.isLt
    omega
  have hone : (1 : MvPolynomial (Var n) K) ∈ blockSymmetric K n := one_mem _
  have h1 : coinvariantForm K n (g * (blockPoly K n k).coeff i) =
      coeffResidue (fun k => (n k : ℤ)) n 1
        (monomial (Finsupp.equivFunOnFinite.symm fun v : Var n => (v.2 : ℕ)) 1 *
          ((blockPoly K n k).coeff i * alternation K n g)) := by
    rw [← alternation_mul_of_mem (coeff_blockPoly_mem k i), ← coeffResidue_alternation_mul _ hone,
      alternation_staircase, coeffResidue_mul _ 1, one_mul, mul_comm g]
    rfl
  rw [h1, coeffResidue_apply hpos, one_mul, coeff_monomial_mul']
  split_ifs with hle
  · rw [one_mul, coeff_blockPoly i.isLt.le, Finset.sum_mul, coeff_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.prod_neg, mul_assoc, ← map_one C, ← map_neg, ← map_pow, coeff_C_mul]
    refine mul_eq_zero_of_right _ ?_
    have ht' : t.Nonempty := by
      rw [← Finset.card_pos, (Finset.mem_powersetCard.1 ht).2]
      have := i.isLt
      omega
    have hm : ∏ a ∈ t, (X ⟨k, a⟩ : MvPolynomial (Var n) K) =
        monomial (∑ a ∈ t, Finsupp.single (⟨k, a⟩ : Var n) 1) 1 := by
      simp [monomial_sum_one, X]
    set u : Var n →₀ ℕ := ∑ a ∈ t, Finsupp.single (⟨k, a⟩ : Var n) 1
    have hu : ∀ a, u ⟨k, a⟩ = if a ∈ t then 1 else 0 := fun a => by
      simp [u, Finsupp.single_apply, Finset.sum_apply']
    rw [hm, coeff_monomial_mul']
    split_ifs with hle'
    · rw [one_mul]
      set a := t.max' ht'
      have ha : a ∈ t := t.max'_mem ht'
      have h2 := hle' ⟨k, a⟩
      simp only [hu, if_pos ha, Finsupp.tsub_apply, Finsupp.coe_equivFunOnFinite_symm] at h2
      have hlt : (a : ℕ) + 1 < n k := by omega
      have hnot : (⟨(a : ℕ) + 1, hlt⟩ : Fin (n k)) ∉ t := fun hc => by
        have := t.le_max' _ hc
        simp only [a] at *
        rw [Fin.le_def] at this
        simp at this
      refine coeff_alternation_eq_zero g _ (k := k) (a := a) (b := ⟨(a : ℕ) + 1, hlt⟩)
        (fun hc => by simpa using congrArg Fin.val hc) ?_
      simp only [Finsupp.tsub_apply, hu, if_pos ha, if_neg hnot,
        Finsupp.coe_equivFunOnFinite_symm]
      omega
    · rfl
  · rfl

/-- The quotient by the relations. -/
abbrev Coinvariant (K : Type*) [Field K] (n : ι → ℕ) : Type _ :=
  MvPolynomial (Var n) K ⧸ relationIdeal K n

/-- The functional on the coinvariants. -/
def coinvariantLift (K : Type*) [Field K] [CharZero K] (n : ι → ℕ) : Coinvariant K n →ₗ[K] K :=
  (Submodule.liftQ ((relationIdeal K n).restrictScalars K) (coinvariantForm K n)
    fun _ hp => coinvariantForm_eq_zero hp) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv K (relationIdeal K n)).symm.toLinearMap

/-- Its value on a class. -/
theorem coinvariantLift_mk [CharZero K] (p : MvPolynomial (Var n) K) :
    coinvariantLift K n (Ideal.Quotient.mkₐ K _ p) = coinvariantForm K n p :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Modulo the relations the polynomial of a block is a power. -/
theorem map_mk_blockPoly (k : ι) :
    (blockPoly K n k).map (Ideal.Quotient.mkₐ K (relationIdeal K n)).toRingHom =
      Polynomial.X ^ n k := by
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
  rcases lt_trichotomy i (n k) with h | rfl | h
  · rw [if_neg h.ne]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨k, ⟨i, h⟩⟩, rfl⟩)
  · rw [if_pos rfl, ← natDegree_blockPoly (K := K) (β := n) k,
      (monic_blockPoly k).coeff_natDegree, map_one]
  · rw [if_neg h.ne', Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero]
    rwa [natDegree_blockPoly]

omit [DecidableEq ι] in
/-- The coinvariants are finite-dimensional. -/
theorem finiteDimensional_coinvariant : FiniteDimensional K (Coinvariant K n) := by
  have : Algebra.IsIntegral K (Coinvariant K n) := ⟨fun x => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ x
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← algebraMap_eq, AlgHom.commutes]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p v hp =>
      rw [map_mul]
      refine hp.mul ⟨Polynomial.X ^ n v.1, Polynomial.monic_X_pow _, ?_⟩
      set g := Ideal.Quotient.mkₐ K (relationIdeal K n)
      have h := congrArg (Polynomial.eval (g (X v))) (map_mk_blockPoly (K := K) (n := n) v.1)
      rw [Polynomial.eval_pow, Polynomial.eval_X, blockPoly, Polynomial.map_prod,
        Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ v.2) (by simp [g])] at h
      rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, ← h]⟩
  exact Algebra.IsIntegral.finite

section Flag

variable {μ κ : ι → ℕ} (f : ∀ k, Fin (μ k) ⊕ Fin (κ k) ≃ Fin (n k))

/-- Polynomials in the first part, read in the coinvariants. -/
def partHom (K : Type*) [Field K] : MvPolynomial (Var μ) K →ₐ[K] Coinvariant K n :=
  (Ideal.Quotient.mkₐ K _).comp (rename fun v => splitEquiv f (Sum.inl v))

/-- The exchange of the two parts. -/
def swapParts (k : ι) : Fin (κ k) ⊕ Fin (μ k) ≃ Fin (n k) :=
  (Equiv.sumComm _ _).trans (f k)

/-- The algebra generated by the coefficients of the polynomials of the first part. -/
def flagAlgebra (K : Type*) [Field K] : Subalgebra K (Coinvariant K n) :=
  Algebra.adjoin K (Set.range fun x : ι × ℕ =>
    partHom f K ((blockPoly K μ x.1).coeff x.2))

omit [Fintype ι] [DecidableEq ι] in
/-- The polynomials of the two parts multiply to a power. -/
theorem map_partHom_mul_swap (k : ι) :
    (blockPoly K μ k).map (partHom f K).toRingHom *
        (blockPoly K κ k).map (partHom (swapParts f) K).toRingHom = Polynomial.X ^ n k := by
  rw [← map_mk_blockPoly k]
  simp only [blockPoly, Polynomial.map_prod]
  rw [← Fintype.prod_equiv (f k) _ _ fun v => rfl, Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun a _ => ?_ <;> simp [partHom, swapParts]

omit [Fintype ι] [DecidableEq ι] in
/-- The second part gives nothing new. -/
theorem flagAlgebra_swap_le : flagAlgebra (swapParts f) K ≤ flagAlgebra f K := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨⟨k, i⟩, rfl⟩
  set p := (blockPoly K μ k).map (partHom f K).toRingHom with hp
  set q := (blockPoly K κ k).map (partHom (swapParts f) K).toRingHom with hq
  have hpl : p ∈ Polynomial.lifts (flagAlgebra f K).val.toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun j => ⟨⟨p.coeff j, by rw [hp, Polynomial.coeff_map]
                                   exact Algebra.subset_adjoin ⟨(k, j), rfl⟩⟩, rfl⟩
  obtain ⟨p₀, hp₀⟩ := (Polynomial.mem_lifts p).1 hpl
  have hpm : p.Monic := (monic_blockPoly k).map _
  have hm₀ : p₀.Monic := Polynomial.monic_of_injective Subtype.val_injective (hp₀ ▸ hpm)
  have h : q = (Polynomial.X ^ n k /ₘ p₀).map (flagAlgebra f K).val.toRingHom := by
    rw [Polynomial.map_divByMonic _ hm₀, hp₀, Polynomial.map_pow, Polynomial.map_X,
      ← map_partHom_mul_swap f k, ← hp, ← hq]
    exact (Polynomial.mul_divByMonic_cancel_left q hpm).symm
  have h' := congrArg (fun P => Polynomial.coeff P i) h
  rw [hq, Polynomial.coeff_map, Polynomial.coeff_map] at h'
  change partHom (swapParts f) K _ ∈ flagAlgebra f K
  exact h' ▸ ((Polynomial.X ^ n k /ₘ p₀).coeff i).2

omit [Fintype ι] [DecidableEq ι] in
/-- **Both parts give the same algebra.** -/
theorem flagAlgebra_swap : flagAlgebra (swapParts f) K = flagAlgebra f K := by
  refine (flagAlgebra_swap_le f).antisymm ?_
  have h : swapParts (swapParts f) = f := by
    funext k
    ext (a | a) <;> rfl
  conv_lhs => rw [← h]
  exact flagAlgebra_swap_le _

/-- Elementary symmetric polynomials of a block generate the block-symmetric polynomials. -/
theorem blockSymmetric_le_adjoin [CharZero K] :
    blockSymmetric K β ≤
      Algebra.adjoin K (Set.range fun x : ι × ℕ => (blockPoly K β x.1).coeff x.2) := by
  set C' := Algebra.adjoin K (Set.range fun x : ι × ℕ => (blockPoly K β x.1).coeff x.2)
  have hblock : ∀ k (p : MvPolynomial (Fin (β k)) K), p.IsSymmetric →
      rename (fun a => (⟨k, a⟩ : Var β)) p ∈ C' := by
    intro k p hp
    obtain ⟨q, hq⟩ := esymmAlgHom_surjective K (σ := Fin (β k)) (n := β k) (by simp) ⟨p, hp⟩
    replace hq : aeval (fun i : Fin (β k) => esymm (Fin (β k)) K (i + 1)) q = p := by
      rw [← esymmAlgHom_apply, hq]
    rw [← hq]
    clear hq hp
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, AlgHom.commutes]
      exact C'.algebraMap_mem a
    | add q q' h h' => rw [map_add, map_add]; exact add_mem h h'
    | mul_X q i h =>
      rw [map_mul, map_mul, aeval_X]
      refine mul_mem h ?_
      have hi := i.isLt
      have e : rename (fun a => (⟨k, a⟩ : Var β)) (esymm (Fin (β k)) K (i + 1)) =
          C ((-1 : K) ^ ((i : ℕ) + 1)) * (blockPoly K β k).coeff (β k - (i + 1)) := by
        rw [coeff_blockPoly (Nat.sub_le _ _), Nat.sub_sub_self (Nat.succ_le_of_lt hi), esymm,
          map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.prod_neg, (Finset.mem_powersetCard.1 ht).2, map_prod, map_pow, map_neg,
          map_one, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
        exact Finset.prod_congr rfl fun a _ => rename_X _ a
      rw [e]
      exact mul_mem (C'.algebraMap_mem _) (Algebra.subset_adjoin ⟨(k, _), rfl⟩)
  have havg : ∀ p : MvPolynomial (Var β) K,
      ∑ e : ∀ k, Equiv.Perm (Fin (β k)), rename (Equiv.sigmaCongrRight e) p ∈ C' := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | add p q h h' => simp only [map_add, Finset.sum_add_distrib]; exact add_mem h h'
    | monomial u c =>
      set m : ∀ k, MvPolynomial (Fin (β k)) K := fun k => ∏ a, X a ^ u ⟨k, a⟩
      have he : ∀ e : ∀ k, Equiv.Perm (Fin (β k)), rename (Equiv.sigmaCongrRight e) (monomial u c) =
          C c * ∏ k, rename (fun a => (⟨k, a⟩ : Var β)) (rename (e k) (m k)) := fun e => by
        rw [monomial_eq, Finsupp.prod_fintype _ _ fun v => pow_zero _, map_mul, rename_C,
          map_prod, ← Finset.univ_sigma_univ, Finset.prod_sigma]
        simp [m, Equiv.sigmaCongrRight]
      simp only [he, ← Finset.mul_sum]
      refine mul_mem (C'.algebraMap_mem c) ?_
      rw [← Fintype.prod_sum fun k (π : Equiv.Perm (Fin (β k))) =>
        rename (fun a => (⟨k, a⟩ : Var β)) (rename π (m k))]
      refine prod_mem fun k _ => ?_
      rw [← map_sum]
      refine hblock k _ fun π => ?_
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun ρ => ?_
      rw [rename_rename]
      rfl
  intro s hs
  have h := havg s
  simp only [hs _, Finset.sum_const, Finset.card_univ] at h
  rw [← Nat.cast_smul_eq_nsmul K] at h
  have h2 := C'.smul_mem h (Fintype.card (∀ k, Equiv.Perm (Fin (β k))) : K)⁻¹
  rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul] at h2

/-- Symmetric polynomials land in the algebra. -/
theorem partHom_mem [CharZero K] {s : MvPolynomial (Var μ) K} (hs : s ∈ blockSymmetric K μ) :
    partHom f K s ∈ flagAlgebra f K := by
  have h : (Algebra.adjoin K (Set.range fun x : ι × ℕ => (blockPoly K μ x.1).coeff x.2)).map
      (partHom f K) = flagAlgebra f K := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  rw [← h]
  exact ⟨s, blockSymmetric_le_adjoin hs, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Every element of the algebra comes from a symmetric polynomial. -/
theorem exists_partHom_eq {z : Coinvariant K n} (hz : z ∈ flagAlgebra f K) :
    ∃ s ∈ blockSymmetric K μ, partHom f K s = z := by
  have h : flagAlgebra f K ≤ (blockSymmetric K μ).map (partHom f K) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨k, i⟩, rfl⟩
    exact ⟨_, coeff_blockPoly_mem k i, rfl⟩
  exact h hz

/-- The functional with the Vandermonde products of the two parts. -/
def flagForm (K : Type*) [Field K] [CharZero K] : Coinvariant K n →ₗ[K] K :=
  coinvariantLift K n ∘ₗ LinearMap.mulRight K
    (partHom f K (blockVandermonde K μ) * partHom (swapParts f) K (blockVandermonde K κ))

/-- The two parts give the same functional. -/
theorem flagForm_swap [CharZero K] : flagForm (swapParts f) K = flagForm f K := by
  have h : swapParts (swapParts f) = f := by
    funext k
    ext (a | a) <;> rfl
  rw [flagForm, flagForm, h, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- A shifted coefficient. -/
theorem coeff_X_pow_mul_eq_ite {R : Type*} [CommRing R] (P : Polynomial R) (j i : ℕ) :
    (Polynomial.X ^ j * P).coeff i = if j ≤ i then P.coeff (i - j) else 0 := by
  rw [mul_comm, Polynomial.coeff_mul_X_pow']

omit [Fintype ι] [DecidableEq ι] in
/-- The matrix of shifted coefficients of a monic polynomial is antitriangular. -/
theorem exists_det_shift {R : Type*} [CommRing R] {P : Polynomial R} (hP : P.Monic) {p q : ℕ}
    (hd : P.natDegree = p) :
    ∃ ε : ℤˣ, (Matrix.of fun r c : Fin q =>
      (Polynomial.X ^ ((c : ℕ) + r) * P).coeff (p + q - 1)).det = ((ε : ℤ) : R) := by
  set M := Matrix.of fun r c : Fin q => (Polynomial.X ^ ((c : ℕ) + r) * P).coeff (p + q - 1)
  refine ⟨Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin q)), ?_⟩
  have ht : (M.submatrix id Fin.revPerm).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun r _ => ?_
      have := r.isLt
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply, Fin.val_rev,
        coeff_X_pow_mul_eq_ite]
      rw [if_pos (by omega), show p + q - 1 - (q - ((r : ℕ) + 1) + r) = P.natDegree by omega,
        hP.coeff_natDegree]
    · intro r c hrc
      replace hrc : (r : ℕ) < c := Fin.lt_def.1 (OrderDual.toDual_lt_toDual.1 hrc)
      have := c.isLt
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply, Fin.val_rev,
        coeff_X_pow_mul_eq_ite]
      rw [if_pos (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [Matrix.det_permute'] at ht
  calc M.det = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin q)) : ℤ) : R) *
        (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin q)) : ℤ) : R) * M.det) := by
        rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          Int.cast_one, one_mul]
    _ = _ := by rw [ht, mul_one]

/-- The top coefficient of the square of a Vandermonde product times monic polynomials. -/
theorem exists_coeff_sq_mul [CharZero K] {R : Type*} [CommRing R] [Algebra K R] (d : Var κ →₀ ℕ)
    (P : ι → Polynomial R) (p : ι → ℕ) (hP : ∀ k, (P k).Monic ∧ (P k).natDegree = p k)
    (hd : ∀ v, d v = p v.1 + κ v.1 - 1) :
    ∃ c : K, c ≠ 0 ∧ coeff d
      ((∏ k, (Matrix.vandermonde fun b => (X ⟨k, b⟩ : MvPolynomial (Var κ) R)).det) *
        (∏ k, (Matrix.vandermonde fun b => (X ⟨k, b⟩ : MvPolynomial (Var κ) R)).det) *
          ∏ k, ∏ b, Polynomial.aeval (X ⟨k, b⟩ : MvPolynomial (Var κ) R) (P k)) =
        algebraMap K R c := by
  choose ε hε using fun k => exists_det_shift (q := κ k) (hP k).1 (hP k).2
  refine ⟨Fintype.card (∀ k, Equiv.Perm (Fin (κ k))) * ∏ k, ((ε k : ℤ) : K),
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Finset.prod_ne_zero_iff.2 fun k _ => by simp), ?_⟩
  rw [mul_comm (∏ k, (Matrix.vandermonde _).det) (∏ k, (Matrix.vandermonde _).det)]
  nth_rw 1 [show (∏ k, (Matrix.vandermonde fun b => (X ⟨k, b⟩ : MvPolynomial (Var κ) R)).det) =
    ∑ e : ∀ k, Equiv.Perm (Fin (κ k)),
      C (∏ k, ((Equiv.Perm.sign (e k) : ℤ) : R)) * ∏ k, ∏ r, X ⟨k, r⟩ ^ (e k r : ℕ) by
    simp only [← Matrix.det_transpose (Matrix.vandermonde _), Matrix.det_apply', Fintype.prod_sum,
      Finset.prod_mul_distrib]
    exact Finset.sum_congr rfl fun e _ => by simp [Matrix.vandermonde, map_prod]]
  rw [Finset.sum_mul, Finset.sum_mul, coeff_sum]
  have h : ∀ e : ∀ k, Equiv.Perm (Fin (κ k)), coeff d
      (C (∏ k, ((Equiv.Perm.sign (e k) : ℤ) : R)) * (∏ k, ∏ r, X ⟨k, r⟩ ^ (e k r : ℕ)) *
        (∏ k, (Matrix.vandermonde fun b => (X ⟨k, b⟩ : MvPolynomial (Var κ) R)).det) *
        ∏ k, ∏ b, Polynomial.aeval (X ⟨k, b⟩ : MvPolynomial (Var κ) R) (P k)) =
      ∏ k, ((ε k : ℤ) : R) := by
    intro e
    rw [mul_assoc, mul_assoc, coeff_C_mul]
    have h1 : (∏ k, ∏ r, (X ⟨k, r⟩ : MvPolynomial (Var κ) R) ^ (e k r : ℕ)) *
        ((∏ k, (Matrix.vandermonde fun b => (X ⟨k, b⟩ : MvPolynomial (Var κ) R)).det) *
          ∏ k, ∏ b, Polynomial.aeval (X ⟨k, b⟩ : MvPolynomial (Var κ) R) (P k)) =
        ∏ k, (Matrix.of fun r c : Fin (κ k) =>
          Polynomial.aeval (X ⟨k, r⟩ : MvPolynomial (Var κ) R)
          (Polynomial.X ^ ((c : ℕ) + (e k r : ℕ)) * P k)).det := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mul_comm (Matrix.det _), ← mul_assoc, ← Finset.prod_mul_distrib, ← Matrix.det_mul_column]
      congr 1
      refine Matrix.ext fun r c => ?_
      simp [Matrix.vandermonde, pow_add]
      ring
    rw [h1, coeff_prod_det, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h2 : (Matrix.of fun r c : Fin (κ k) =>
        (Polynomial.X ^ ((c : ℕ) + (e k r : ℕ)) * P k).coeff (d ⟨k, r⟩)) =
        (Matrix.of fun r c : Fin (κ k) =>
          (Polynomial.X ^ ((c : ℕ) + r) * P k).coeff (p k + κ k - 1)).submatrix (e k) id := by
      ext r c
      simp [hd]
    rw [h2, Matrix.det_permute, hε, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
  rw [Finset.sum_congr rfl fun e _ => h e, Finset.sum_const, Finset.card_univ, map_mul, map_natCast,
    map_prod, nsmul_eq_mul]
  simp

/-- **The functional is the residue of the Grassmannians of a part.** -/
theorem exists_flagForm_partHom [CharZero K] :
    ∃ c : K, c ≠ 0 ∧ ∀ s : MvPolynomial (Var μ) K, flagForm f K (partHom f K s) =
      c * coeffResidue (fun k => (n k : ℤ)) μ 1
        (blockVandermonde K μ * blockVandermonde K μ * s) := by
  have hsum : ∀ k, μ k + κ k = n k := fun k => by simpa using Fintype.card_congr (f k)
  set top : Var n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => ((n v.1 : ℤ) - 1).toNat
  set Y : ∀ k, Fin (κ k) → MvPolynomial (Var κ) (MvPolynomial (Var μ) K) := fun k b => X ⟨k, b⟩
  obtain ⟨c, hc, hce⟩ := exists_coeff_sq_mul (K := K) (R := MvPolynomial (Var μ) K)
    (Finsupp.equivFunOnFinite.symm fun b : Var κ => top (splitEquiv f (Sum.inr b)))
    (blockPoly K μ) μ (fun k => ⟨monic_blockPoly k, natDegree_blockPoly k⟩) fun v => by
      obtain ⟨k, b⟩ := v
      simp only [top, Finsupp.coe_equivFunOnFinite_symm, splitEquiv_inr]
      have := hsum k
      have := b.isLt
      omega
  choose ε hε using fun k => exists_det_vandermonde_eq (f k)
    fun a => (X ⟨k, a⟩ : MvPolynomial (Var n) K)
  refine ⟨(∏ k, ((ε k : ℤ) : K)) * c, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => by simp)
    hc, fun s => ?_⟩
  have h1 : flagForm f K (partHom f K s) = coinvariantForm K n
      (rename (fun v => splitEquiv f (Sum.inl v)) (s * blockVandermonde K μ) *
        rename (fun v => splitEquiv (swapParts f) (Sum.inl v)) (blockVandermonde K κ)) := by
    rw [flagForm, LinearMap.comp_apply, LinearMap.mulRight_apply, ← coinvariantLift_mk]
    simp only [partHom, AlgHom.comp_apply, map_mul, mul_assoc]
  have hl : ∀ q : MvPolynomial (Var μ) K,
      splitVars f K (rename (fun v => splitEquiv f (Sum.inl v)) q) = C q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [← algebraMap_eq, IsScalarTower.algebraMap_apply K (MvPolynomial (Var μ) K)
        (MvPolynomial (Var κ) (MvPolynomial (Var μ) K))]
    | add p q hp hq => simp [hp, hq]
    | mul_X p v hp =>
      obtain ⟨k, a⟩ := v
      simp [hp]
  have hr : splitVars f K (rename (fun v => splitEquiv (swapParts f) (Sum.inl v))
      (blockVandermonde K κ)) = ∏ k, (Matrix.vandermonde (Y k)).det := by
    rw [blockVandermonde, map_prod, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [AlgHom.map_det, AlgHom.map_det]
    congr 1
    ext a b
    simp [Matrix.vandermonde, swapParts, Y]
  have hV : splitVars f K (blockVandermonde K n) =
      C (C (∏ k, ((ε k : ℤ) : K)) * blockVandermonde K μ) *
        ((∏ k, (Matrix.vandermonde (Y k)).det) *
          ∏ k, ∏ b, Polynomial.aeval (Y k b) (blockPoly K μ k)) := by
    simp only [blockVandermonde, map_prod, map_mul, map_intCast, hε, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [AlgHom.map_det, RingHom.map_det, blockPoly, map_prod, map_sub, splitVars_X_inl,
      splitVars_X_inr, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq, Y]
    have e1 : (Matrix.vandermonde fun a => X ⟨k, f k (Sum.inl a)⟩).map (splitVars f K) =
        (Matrix.vandermonde fun a => (X ⟨k, a⟩ : MvPolynomial (Var μ) K)).map C := by
      ext a b
      simp [Matrix.vandermonde]
    have e2 : (Matrix.vandermonde fun b => X ⟨k, f k (Sum.inr b)⟩).map (splitVars f K) =
        Matrix.vandermonde fun b =>
          (X ⟨k, b⟩ : MvPolynomial (Var κ) (MvPolynomial (Var μ) K)) := by
      ext a b
      simp [Matrix.vandermonde]
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, e1, e2]
    ring
  have hmove : ∀ (a b d : MvPolynomial (Var κ) (MvPolynomial (Var μ) K))
      (x y : MvPolynomial (Var μ) K),
      C x * (a * b) * (C y * d) = C (x * y) * (d * a * b) := fun a b d x y => by
    rw [C_mul]
    ring
  rw [h1, coinvariantForm, coeffResidue_apply (fun v => by have := v.2.isLt; omega),
    coeff_splitVars f, map_mul, map_mul, hl, hr, hV, hmove, coeff_C_mul, hce,
    coeffResidue_apply (fun v => by
      have := v.2.isLt
      have := hsum v.1
      omega), one_mul, algebraMap_eq]
  rw [show C (∏ k, ((ε k : ℤ) : K)) * blockVandermonde K μ * (s * blockVandermonde K μ) * C c =
      C ((∏ k, ((ε k : ℤ) : K)) * c) * (blockVandermonde K μ * blockVandermonde K μ * s) by
    rw [C_mul]
    ring, coeff_C_mul]
  congr 2

end Flag

end Cluster.ResidueRank

end
