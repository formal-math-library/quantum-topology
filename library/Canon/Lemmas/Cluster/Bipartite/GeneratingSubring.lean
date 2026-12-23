/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.PolynomialRing
import Canon.Lemmas.Cluster.Bipartite.SeedBridge
import Canon.Lemmas.Cluster.LaurentPhenomenon.Semifield
import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.Cluster.TropicalValue

/-!
# The cluster algebra of a bipartite quiver with a frozen copy of its vertices

The cluster algebra of the quiver of Hernandez and Leclerc is the polynomial ring in the cluster
`x_i` and the variables `x'_i` of the `n` neighbouring clusters: a cluster variable is a Laurent
polynomial in the initial cluster, polynomial in the frozen variables by its least exponents, and a
Laurent polynomial in each neighbouring cluster.

## Main definitions

* `Cluster.neighbourHom`: the map from the polynomial ring in the `x_i` and the `x'_i`.

## Main statements

* `Cluster.injective_neighbourHom`, `Cluster.range_neighbourHom`.
-/

noncomputable section

namespace Cluster

open ClusterAlgebra MvPolynomial SkewSymmetrizableSeed

section General

variable {K : Type*} [Field K]

/-- The elements that are quotients of members of a subring by powers of one of them. -/
def powerQuotients (R : Subring K) (d : R) : Subring K where
  carrier := {z | ∃ N : ℕ, z * (d : K) ^ N ∈ R}
  one_mem' := ⟨0, by simp [one_mem]⟩
  zero_mem' := ⟨0, by simp [zero_mem]⟩
  mul_mem' := fun {a b} ⟨N, hN⟩ ⟨M, hM⟩ => ⟨N + M, by
    rw [show a * b * (d : K) ^ (N + M) = a * (d : K) ^ N * (b * (d : K) ^ M) by ring]
    exact mul_mem hN hM⟩
  add_mem' := fun {a b} ⟨N, hN⟩ ⟨M, hM⟩ => ⟨N + M, by
    rw [show (a + b) * (d : K) ^ (N + M) =
      a * (d : K) ^ N * (d : K) ^ M + b * (d : K) ^ M * (d : K) ^ N by ring]
    exact add_mem (mul_mem hN (pow_mem d.2 M)) (mul_mem hM (pow_mem d.2 N))⟩
  neg_mem' := fun {a} ⟨N, hN⟩ => ⟨N, by rw [neg_mul]; exact neg_mem hN⟩

/-- The subring lies in its quotients. -/
theorem mem_powerQuotients_of_mem {R : Subring K} (d : R) {z : K} (hz : z ∈ R) :
    z ∈ powerQuotients R d :=
  ⟨0, by rwa [pow_zero, mul_one]⟩

/-- A divisor of the denominator has its inverse among the quotients. -/
theorem inv_mem_powerQuotients {R : Subring K} (d : R) {z w : K} (hw : w ∈ R) (h : z * w = d) :
    z⁻¹ ∈ powerQuotients R d := by
  refine ⟨1, ?_⟩
  rw [pow_one, ← h, ← mul_assoc]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [zero_mem]
  · rwa [inv_mul_cancel₀ hz, one_mul]

/-- A member of a finite product has its inverse among the quotients by a multiple of the
product. -/
theorem inv_mem_powerQuotients_prod {R : Subring K} {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {g : ι → K} (hg : ∀ i ∈ s, g i ∈ R) (d : R) {w : K} (hw : w ∈ R)
    (h : (∏ i ∈ s, g i) * w = d) {i : ι} (hi : i ∈ s) : (g i)⁻¹ ∈ powerQuotients R d := by
  refine inv_mem_powerQuotients d (mul_mem (prod_mem (t := s.erase i) fun j hj =>
    hg j (Finset.mem_of_mem_erase hj)) hw) ?_
  rw [← mul_assoc, Finset.mul_prod_erase s g hi, h]

/-- The images of the indeterminates give an injective map from integer polynomials. -/
theorem injective_eval₂Hom_int {σ τ : Type*} {g : MvPolynomial σ ℚ →+* K}
    (hg : Function.Injective g) {e : τ → σ} (he : Function.Injective e) :
    Function.Injective (eval₂Hom (Int.castRingHom K) fun u => g (X (e u))) := by
  intro p p' h
  refine algebraicIndependent_int_of_injective hg he ?_
  simp only [aeval_def, algebraMap_int_eq]
  exact h

/-- A Laurent polynomial in a seed with tropical coefficients goes to a subring as soon as the
members and their inverses do. -/
theorem map_mem_of_mem_laurentRing {n : ℕ}
    {S : SemifieldSeed (FreeTropicalSemifield (Fin n))
      (AmbientField (FreeTropicalSemifield (Fin n)) (Fin n)) (Fin n)}
    {f : AmbientField (FreeTropicalSemifield (Fin n)) (Fin n) →+* K} {b : Fin n → K}
    (hf : ∀ p : FreeTropicalSemifield (Fin n),
      f (SemifieldSeed.coeff p) = ∏ s, b s ^ (Multiplicative.toAdd p) s)
    {L : Subring K} (hb : ∀ s, b s ∈ L) (hb' : ∀ s, (b s)⁻¹ ∈ L) (hx : ∀ i, f (S.x i) ∈ L)
    (hx' : ∀ i, (f (S.x i))⁻¹ ∈ L) {z : AmbientField (FreeTropicalSemifield (Fin n)) (Fin n)}
    (hz : z ∈ S.laurentRing) : f z ∈ L := by
  classical
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hx i
    · rw [map_inv₀]
      exact hx' i
  | algebraMap a =>
    induction a using MonoidAlgebra.induction_on with
    | of p =>
      change f (SemifieldSeed.coeff p) ∈ L
      rw [hf]
      refine prod_mem fun s _ => ?_
      rcases Int.eq_nat_or_neg ((Multiplicative.toAdd p) s) with ⟨m, hm | hm⟩
      · rw [hm, zpow_natCast]
        exact pow_mem (hb s) m
      · rw [hm, zpow_neg, zpow_natCast, ← inv_pow]
        exact pow_mem (hb' s) m
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | smul r a ha => rw [map_zsmul, map_zsmul]; exact zsmul_mem ha r
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

end General

section Tropical

variable {σ : Type*}

/-- All exponents of a variable are at least the least exponent. -/
theorem axisOrder_le [DecidableEq σ] (j : σ) {p : MvPolynomial σ ℕ} {d : σ →₀ ℕ}
    (hd : d ∈ p.support) : axisOrder j p ≤ d j := by
  classical
  have hsum : axisHom j p = ∑ e ∈ p.support, Polynomial.monomial (e j) (p.coeff e) := by
    conv_lhs => rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [axisHom, eval₂Hom_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    by_cases hj : j ∈ e.support
    · rw [Finsupp.prod, Finset.prod_eq_single j (fun i _ hij => by simp [hij])
        (fun h => absurd hj h), if_pos rfl]
    · rw [Finsupp.notMem_support_iff.1 hj, pow_zero]
      refine Finset.prod_eq_one fun i hi => ?_
      simp [show i ≠ j from fun e => hj (e ▸ hi)]
  refine Polynomial.natTrailingDegree_le_of_ne_zero ?_
  rw [hsum, Polynomial.finsetSum_coeff]
  intro h
  have := Finset.sum_eq_zero_iff.1 h d hd
  rw [Polynomial.coeff_monomial, if_pos rfl] at this
  exact mem_support_iff.1 hd this

/-- If an element of least exponent zero in a variable is a polynomial over a monomial, the
monomials of the polynomial have at least the exponent of that monomial in the variable. -/
theorem le_exponent_of_hasTropicalValue [DecidableEq σ] {j : σ}
    {z : FractionRing (MvPolynomial σ ℚ)} (hz : HasTropicalValue j z 0) {P : MvPolynomial σ ℚ}
    {e : σ →₀ ℕ}
    (hP : algebraMap _ _ P = z * algebraMap (MvPolynomial σ ℚ) _ (monomial e 1)) :
    ∀ d ∈ P.support, e j ≤ d j := by
  classical
  obtain ⟨p, q, hp, hq, hpq, hv⟩ := hz
  have hpq' : axisOrder j p = axisOrder j q := by omega
  set b := axisOrder j q with hb
  have hsupp : ∀ (r : MvPolynomial σ ℕ),
      (MvPolynomial.map (Nat.castRingHom ℚ) r).support = r.support := fun r =>
    support_map_of_injective _ Nat.cast_injective
  have hdvd : ∀ {r : MvPolynomial σ ℕ}, axisOrder j r = b →
      (X j : MvPolynomial σ ℚ) ^ b ∣ MvPolynomial.map (Nat.castRingHom ℚ) r := fun {r} hr => by
    rw [X_pow_eq_monomial, monomial_one_dvd_iff_forall_le]
    intro d hd
    rw [hsupp] at hd
    rw [Finsupp.single_le_iff]
    exact hr ▸ axisOrder_le j hd
  have hex : ¬ (X j : MvPolynomial σ ℚ) ^ (b + 1) ∣ MvPolynomial.map (Nat.castRingHom ℚ) q := by
    rw [X_pow_eq_monomial, monomial_one_dvd_iff_forall_le, hsupp]
    intro h
    have hne := Polynomial.trailingCoeff_nonzero_iff_nonzero.2 (axisHom_ne_zero j hq)
    have hz : ∀ m ≤ b, (axisHom j q).coeff m = 0 := fun m hm => by
      conv_lhs => rw [q.as_sum, map_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd' := Finsupp.single_le_iff.1 (h d hd)
      rw [axisHom, eval₂Hom_monomial, Polynomial.coeff_C_mul,
        Finsupp.prod, Finset.prod_eq_single j (fun i _ hij => by simp [hij])
          (fun h => by rw [Finsupp.notMem_support_iff.1 h, pow_zero]), if_pos rfl,
        Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    exact hne (hz _ le_rfl)
  obtain ⟨p', hp'⟩ := hdvd hpq'
  obtain ⟨q', hq'⟩ := hdvd rfl
  have hkey : P * MvPolynomial.map (Nat.castRingHom ℚ) q =
      MvPolynomial.map (Nat.castRingHom ℚ) p * monomial e 1 := by
    refine IsFractionRing.injective (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) ?_
    rw [map_mul, map_mul, hP, mul_right_comm]
    exact congrArg (· * _) hpq
  rw [hp', hq', mul_left_comm, mul_assoc] at hkey
  have hkey' := mul_left_cancel₀ (pow_ne_zero b (X_ne_zero j)) hkey
  have hXj : (X j : MvPolynomial σ ℚ) ^ e j ∣ P * q' := by
    rw [hkey']
    refine Dvd.dvd.mul_left ?_ p'
    rw [X_pow_eq_monomial, monomial_one_dvd_monomial_one, Finsupp.single_le_iff]
  have hdvdP : (X j : MvPolynomial σ ℚ) ^ e j ∣ P :=
    (X_prime (i := j)).pow_dvd_of_dvd_mul_right _ (fun h => hex (by
      rw [hq', pow_succ]
      exact mul_dvd_mul_left _ h)) hXj
  rw [X_pow_eq_monomial, monomial_one_dvd_iff_forall_le] at hdvdP
  exact fun d hd => Finsupp.single_le_iff.1 (hdvdP d hd)

end Tropical

section Bipartite

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (I₀ : Finset (Fin n))

/-- The field of rational functions in the indeterminates of the two halves. -/
abbrev DoubledField (n : ℕ) : Type :=
  FractionRing (MvPolynomial (Fin (n + n)) ℚ)

/-- The neighbours of a vertex. -/
def neighbourVertices (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => A j k < 0

/-- The indeterminates. -/
def indeterminates (u : Fin (n + n)) : DoubledField n :=
  algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u)

/-- The new variable of the neighbouring cluster at `k`. -/
def neighbourVariable (k : Fin n) : DoubledField n :=
  (indeterminates (Fin.natAdd n k) + ∏ j ∈ neighbourVertices A k,
    indeterminates (Fin.castAdd n j)) / indeterminates (Fin.castAdd n k)

/-- The evaluation at the cluster and the new variables of its neighbours. -/
def neighbourHom : MvPolynomial (Fin n ⊕ Fin n) ℤ →+* DoubledField n :=
  eval₂Hom (Int.castRingHom (DoubledField n))
    (Sum.elim (fun i => indeterminates (Fin.castAdd n i)) (neighbourVariable A))

/-- The indeterminates are not zero. -/
theorem indeterminates_ne_zero (u : Fin (n + n)) : indeterminates u ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero u)

/-- The image of `f_k`. -/
theorem neighbourHom_frozenElement (k : Fin n) :
    neighbourHom A (frozenElement (neighbourVertices A) k) = indeterminates (Fin.natAdd n k) := by
  simp only [frozenElement, neighbourHom, map_sub, map_mul, eval₂Hom_X', map_prod, Sum.elim_inl,
    Sum.elim_inr, neighbourVariable]
  rw [mul_div_cancel₀ _ (indeterminates_ne_zero _), add_sub_cancel_right]

/-- The substitution followed by the evaluation is the evaluation at the indeterminates. -/
theorem neighbourHom_clusterToNeighbours (p : MvPolynomial (Fin n ⊕ Fin n) ℤ) :
    neighbourHom A (clusterToNeighbours (neighbourVertices A) p) =
      eval₂Hom (Int.castRingHom (DoubledField n))
        (fun u => algebraMap (MvPolynomial (Fin (n + n)) ℚ) (DoubledField n)
          (X (finSumFinEquiv u))) p := by
  refine RingHom.congr_fun (f := (neighbourHom A).comp
    (clusterToNeighbours (neighbourVertices A)).toRingHom) (MvPolynomial.ringHom_ext
      (fun a => by simp) fun u => ?_) p
  rcases u with i | k
  · simp [clusterToNeighbours, neighbourHom, indeterminates]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, clusterToNeighbours,
      aeval_X, Sum.elim_inr, neighbourHom_frozenElement, eval₂Hom_X', finSumFinEquiv_apply_right]
    rfl

/-- The cluster and the new variables of the neighbours are algebraically independent. -/
theorem injective_neighbourHom : Function.Injective (neighbourHom A) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  obtain ⟨M, r, hr⟩ := exists_prod_X_pow_mul_mem_range (neighbourVertices A) p
  have h : neighbourHom A (clusterToNeighbours (neighbourVertices A) r) = 0 := by
    rw [show clusterToNeighbours (neighbourVertices A) r = _ from hr, map_mul, hp, mul_zero]
  rw [neighbourHom_clusterToNeighbours] at h
  have hr0 : r = 0 := injective_eval₂Hom_int (IsFractionRing.injective _ _)
    (finSumFinEquiv (m := n) (n := n)).injective (h.trans (map_zero _).symm)
  rw [hr0, map_zero] at hr
  exact (mul_eq_zero.1 hr.symm).resolve_left (pow_ne_zero _
    (Finset.prod_ne_zero_iff.2 fun i _ => X_ne_zero _))

variable {A I₀}

/-- The principal part of the matrix is skew-symmetric. -/
theorem hernandezLeclercMatrix_skew (hsym : ∀ i j, A i j = A j i)
    (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (i j : Fin n) :
    (-hernandezLeclercMatrix A I₀) (Fin.castAdd n i) (mutableEquiv n j) =
      -(-hernandezLeclercMatrix A I₀) (Fin.castAdd n j) (mutableEquiv n i) := by
  simp only [hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply, Fin.addCases_left,
    mutableVertex_mutableEquiv]
  have hji : A j i < 0 ↔ A i j < 0 := by rw [hsym j i]
  by_cases h : A i j < 0
  · have := hA i j h
    by_cases hi : i ∈ I₀
    · simp [h, hji, hi, this.1 hi]
    · have hj : j ∈ I₀ := by_contra fun hj => hi (this.2 hj)
      simp [h, hji, hi, hj]
  · simp [h, hji]

/-- The mutation at a vertex gives the new variable of that neighbour. -/
theorem mutationAt_hernandezLeclercMatrix
    (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (k : Fin n) :
    (mutationAt (mutableEquiv n k) (indeterminates (n := n))
      ((-hernandezLeclercMatrix A I₀))).1 =
        Function.update indeterminates (Fin.castAdd n k) (neighbourVariable A k) := by
  classical
  simp only [SkewSymmetrizableSeed.mutationAt, coe_mutableEquiv, neighbourVariable]
  congr 2
  have hkey : ∀ (δ : ℤ), (δ = 1 ∨ δ = -1) →
      ∏ u, indeterminates u ^ (δ * (-hernandezLeclercMatrix A I₀) u (mutableEquiv n k)).toNat =
        (if (if k ∈ I₀ then (1 : ℤ) else -1) = δ then indeterminates (Fin.natAdd n k)
        else ∏ j ∈ neighbourVertices A k, indeterminates (Fin.castAdd n j)) := by
    intro δ hδ
    rw [Fin.prod_univ_add]
    have hfroz : ∀ s : Fin n, indeterminates (Fin.natAdd n s) ^
        (δ * (-hernandezLeclercMatrix A I₀) (Fin.natAdd n s) (mutableEquiv n k)).toNat =
        if s = k then (if (if k ∈ I₀ then (1 : ℤ) else -1) = δ then
          indeterminates (Fin.natAdd n k) else 1) else 1 := by
      intro s
      simp only [hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply, Fin.addCases_right,
        mutableVertex_mutableEquiv]
      by_cases hs : s = k
      · subst hs
        by_cases hk : s ∈ I₀ <;> rcases hδ with rfl | rfl <;> simp [hk]
      · simp [hs]
    have hmut : ∀ i : Fin n, indeterminates (Fin.castAdd n i) ^
        (δ * (-hernandezLeclercMatrix A I₀) (Fin.castAdd n i) (mutableEquiv n k)).toNat =
        if i ∈ neighbourVertices A k then (if (if k ∈ I₀ then (1 : ℤ) else -1) = δ then 1 else
          indeterminates (Fin.castAdd n i)) else 1 := by
      intro i
      simp only [hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply, Fin.addCases_left,
        mutableVertex_mutableEquiv, neighbourVertices, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases h : A i k < 0
      · have := hA i k h
        by_cases hi : i ∈ I₀
        · rcases hδ with rfl | rfl <;> simp [h, hi, this.1 hi]
        · have hk : k ∈ I₀ := by_contra fun hk => hi (this.2 hk)
          rcases hδ with rfl | rfl <;> simp [h, hi, hk]
      · simp [h]
    simp only [hfroz, hmut, Finset.prod_ite_eq', Finset.mem_univ, if_true, Finset.prod_ite_mem,
      Finset.univ_inter]
    split_ifs <;> simp
  have h1 := hkey 1 (Or.inl rfl)
  have h2 := hkey (-1) (Or.inr rfl)
  simp only [one_mul, neg_mul] at h1 h2
  rw [h1, h2]
  by_cases hk : k ∈ I₀
  · simp [hk]
  · simp [hk, add_comm]

/-- **The cluster algebra.** It is the ring of polynomials in the cluster and the new variables of
the neighbouring clusters. -/
theorem range_neighbourHom (hsym : ∀ i j, A i j = A j i)
    (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hdiag : ∀ i, 0 ≤ A i i) :
    (neighbourHom A).range =
      clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix A I₀)) := by
  classical
  set B := (-hernandezLeclercMatrix A I₀) with hB
  set R := (neighbourHom A).range with hR
  have hx : ∀ i, indeterminates (Fin.castAdd n i) ∈ R := fun i =>
    ⟨X (Sum.inl i), by simp [neighbourHom]⟩
  have hy : ∀ k, neighbourVariable A k ∈ R := fun k => ⟨X (Sum.inr k), by simp [neighbourHom]⟩
  have hb : ∀ s, indeterminates (Fin.natAdd n s) ∈ R := fun s =>
    ⟨_, neighbourHom_frozenElement A s⟩
  refine le_antisymm ?_ ((Subring.closure_le).2 ?_)
  · rintro _ ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C a => rw [neighbourHom, eval₂Hom_C]; exact intCast_mem _ a
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a s ha =>
      rw [map_mul]
      refine mul_mem ha (Subring.subset_closure ?_)
      rcases s with i | k
      · exact ⟨_, Relation.ReflTransGen.refl, Fin.castAdd n i, by simp [neighbourHom]⟩
      · refine ⟨_, Relation.ReflTransGen.single ⟨mutableEquiv n k, rfl⟩, Fin.castAdd n k, ?_⟩
        rw [mutationAt_hernandezLeclercMatrix hA k, Function.update_self]
        simp [neighbourHom]
  rintro z ⟨T, hT, u, rfl⟩
  -- the seed with tropical coefficients
  obtain ⟨S, f, hS, hf⟩ := exists_isCoefficientImage B ⟨fun _ => 1, fun _ => Int.one_pos,
    fun i j => by simpa [hB] using hernandezLeclercMatrix_skew hsym hA i j⟩
  have hb0 : ∀ s : Fin n, indeterminates (Fin.natAdd n s) ≠ 0 := fun s => indeterminates_ne_zero _
  obtain ⟨S', hS', hT'⟩ := hS.exists_of_reachable hf hb0 hT
  induction u using Fin.addCases with
  | right s => rw [hT'.frozen]; exact hb s
  | left i =>
    -- a Laurent polynomial in the initial cluster
    set U : DoubledField n := ∏ j, indeterminates (Fin.castAdd n j) with hU
    set W : DoubledField n := ∏ j, indeterminates (Fin.natAdd n j) with hW
    let g₀ : MvPolynomial (Fin n ⊕ Fin n) ℤ →+* DoubledField n :=
      eval₂Hom (Int.castRingHom (DoubledField n))
      fun v => algebraMap (MvPolynomial (Fin (n + n)) ℚ) (DoubledField n) (X (finSumFinEquiv v))
    have hx₀ : ∀ j, indeterminates (Fin.castAdd n j) ∈ g₀.range := fun j =>
      ⟨X (Sum.inl j), by simp [g₀, indeterminates]⟩
    have hb₀ : ∀ j, indeterminates (Fin.natAdd n j) ∈ g₀.range := fun j =>
      ⟨X (Sum.inr j), by simp [g₀, indeterminates]⟩
    have hUW : U * W ∈ g₀.range := mul_mem (prod_mem fun j _ => hx₀ j) (prod_mem fun j _ => hb₀ j)
    obtain ⟨N, P, hP⟩ : ∃ N : ℕ, T.1 (Fin.castAdd n i) * (U * W) ^ N ∈ g₀.range := by
      rw [hT'.cluster]
      refine map_mem_of_mem_laurentRing (L := powerQuotients g₀.range ⟨U * W, hUW⟩) hf
        (fun s => mem_powerQuotients_of_mem _ (hb₀ s))
        (fun s => inv_mem_powerQuotients_prod (g := fun j => indeterminates (Fin.natAdd n j))
          (fun j _ => hb₀ j) _ (prod_mem fun j _ => hx₀ j) (mul_comm W U) (Finset.mem_univ s))
        (fun j => ?_) (fun j => ?_) (SemifieldSeed.mem_laurentRing_of_reachable hS' i)
      · rw [← hS.cluster j]
        exact mem_powerQuotients_of_mem _ (hx₀ j)
      · rw [← hS.cluster j]
        exact inv_mem_powerQuotients_prod (g := fun j => indeterminates (Fin.castAdd n j))
          (fun l _ => hx₀ l) _ (prod_mem fun l _ => hb₀ l) rfl (Finset.mem_univ j)
    -- polynomial in the frozen variables
    let P' : MvPolynomial (Fin (n + n)) ℚ :=
      rename finSumFinEquiv (MvPolynomial.map (Int.castRingHom ℚ) P)
    let e : Fin (n + n) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N
    have hg₀ : ∀ Q : MvPolynomial (Fin n ⊕ Fin n) ℤ, g₀ Q =
        algebraMap (MvPolynomial (Fin (n + n)) ℚ) (DoubledField n)
          (rename finSumFinEquiv (MvPolynomial.map (Int.castRingHom ℚ) Q)) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp [g₀]
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a v ha => simp only [map_mul, ha, g₀, eval₂Hom_X', MvPolynomial.map_X, rename_X]
    have hUWe : (U * W) ^ N =
        algebraMap (MvPolynomial (Fin (n + n)) ℚ) (DoubledField n) (monomial e 1) := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_add, map_mul, map_prod, map_prod, mul_pow, hU, hW, ← Finset.prod_pow,
        ← Finset.prod_pow]
      simp [e, indeterminates]
    have hval : ∀ s : Fin n, ∀ d ∈ P'.support, N ≤ d (Fin.natAdd n s) := fun s => by
      have h := hasTropicalValue_of_labelledReachable (j := Fin.natAdd n s)
        (l := Fin.natAdd n s)
        (fun h => absurd (Finset.mem_filter.1 h).2 (by simp [Fin.natAdd]))
        (fun v => hasTropicalValue_X (Fin.natAdd n s) v) hT (Fin.castAdd n i)
      rw [if_neg fun he => natAdd_ne_castAdd s i he.symm] at h
      have := le_exponent_of_hasTropicalValue h (P := P') (e := e)
        (by rw [← hg₀, hP, hUWe])
      simpa [e] using this
    obtain ⟨P₁, hP₁⟩ : monomial (∑ s : Fin n, Finsupp.single (Sum.inr s) N) (1 : ℤ) ∣ P := by
      rw [monomial_one_dvd_iff_forall_le]
      intro d hd v
      rcases v with v | v
      · simp [Finsupp.finsetSum_apply]
      have hd' : Finsupp.mapDomain finSumFinEquiv d ∈ P'.support := by
        rw [show P' = rename finSumFinEquiv (MvPolynomial.map (Int.castRingHom ℚ) P) from rfl,
          mem_support_iff, coeff_rename_mapDomain _ finSumFinEquiv.injective, coeff_map]
        simpa using mem_support_iff.1 hd
      have := hval v _ hd'
      rw [show Fin.natAdd n v = finSumFinEquiv (Sum.inr v) from rfl,
        Finsupp.mapDomain_apply finSumFinEquiv.injective] at this
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single v (fun w _ hw =>
        Finsupp.single_eq_of_ne fun he => hw (Sum.inr_injective he).symm)
        (fun h => absurd (Finset.mem_univ v) h), Finsupp.single_eq_same]
      exact this
    have hW0 : W ^ N ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ => hb0 j)
    have hz : T.1 (Fin.castAdd n i) * U ^ N =
        neighbourHom A (clusterToNeighbours (neighbourVertices A) P₁) := by
      refine mul_right_cancel₀ hW0 ?_
      rw [neighbourHom_clusterToNeighbours, mul_assoc, ← mul_pow, ← hP, hP₁, map_mul, mul_comm]
      congr 1
      rw [monomial_sum_one, map_prod, hW, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun s _ => by
        rw [← X_pow_eq_monomial, map_pow]
        simp [g₀, indeterminates]
    -- a Laurent polynomial in each neighbouring cluster
    set r := clusterToNeighbours (neighbourVertices A) P₁ with hr
    have hUpoly : U = neighbourHom A (∏ j, X (Sum.inl j)) := by
      rw [map_prod]; simp [hU, neighbourHom]
    obtain ⟨r₁, hr₁⟩ : (∏ j, X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin n) ℤ) ^ N ∣ r := by
      refine prod_X_pow_dvd_of_neighbours (neighbourVertices A) (fun k hk => ?_) fun k => ?_
      · exact (hdiag k).not_gt (Finset.mem_filter.1 hk).2
      set D : MvPolynomial (Fin n ⊕ Fin n) ℤ := (∏ j ∈ Finset.univ.erase k, X (Sum.inl j)) *
        X (Sum.inr k) * ∏ j, frozenElement (neighbourVertices A) j with hD
      have hD' : neighbourHom A D =
          (∏ j ∈ Finset.univ.erase k, indeterminates (Fin.castAdd n j)) * neighbourVariable A k *
            ∏ j, indeterminates (Fin.natAdd n j) := by
        simp only [hD, map_mul, map_prod, neighbourHom_frozenElement]
        simp [neighbourHom]
      obtain ⟨L, r', hL⟩ : T.1 (Fin.castAdd n i) ∈
          powerQuotients R ⟨neighbourHom A D, ⟨D, rfl⟩⟩ := by
        rw [hT'.cluster]
        have hVk := hS.mutationAt hf hb0 k
        have hreach : (S.mutate k).Reachable S' :=
          ((SemifieldSeed.reachable_mutate S k).symm).trans hS'
        refine map_mem_of_mem_laurentRing hf (fun s => mem_powerQuotients_of_mem _ (hb s))
          (fun s => inv_mem_powerQuotients_prod (g := fun j => indeterminates (Fin.natAdd n j))
            (fun j _ => hb j) _
            (mul_mem (prod_mem (t := Finset.univ.erase k) fun j _ => hx j) (hy k))
            ((mul_comm _ _).trans hD'.symm) (Finset.mem_univ s))
          (fun j => ?_) (fun j => ?_) (SemifieldSeed.mem_laurentRing_of_reachable hreach i)
        · rw [← hVk.cluster j]
          show (SkewSymmetrizableSeed.mutationAt (mutableEquiv n k) (indeterminates (n := n))
            ((-hernandezLeclercMatrix A I₀))).1 _ ∈ _
          rw [mutationAt_hernandezLeclercMatrix hA k]
          refine mem_powerQuotients_of_mem _ ?_
          rcases eq_or_ne j k with rfl | hjk
          · rw [Function.update_self]; exact hy j
          · rw [Function.update_of_ne fun h => hjk (Fin.castAdd_injective n n h)]; exact hx j
        · rw [← hVk.cluster j]
          show ((SkewSymmetrizableSeed.mutationAt (mutableEquiv n k) (indeterminates (n := n))
            ((-hernandezLeclercMatrix A I₀))).1 _)⁻¹ ∈ _
          rw [mutationAt_hernandezLeclercMatrix hA k]
          rcases eq_or_ne j k with rfl | hjk
          · rw [Function.update_self]
            refine inv_mem_powerQuotients _
              (mul_mem (prod_mem (t := Finset.univ.erase j) fun l _ => hx l)
                (prod_mem (t := Finset.univ) fun l _ => hb l)) ?_
            show _ = neighbourHom A D
            rw [hD']
            ring
          · rw [Function.update_of_ne fun h => hjk (Fin.castAdd_injective n n h)]
            refine inv_mem_powerQuotients_prod (g := fun l => indeterminates (Fin.castAdd n l))
              (fun l _ => hx l) _
              (mul_mem (hy k) (prod_mem (t := Finset.univ) fun l _ => hb l)) ?_
              (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩)
            show _ = neighbourHom A D
            rw [hD']
            ring
      refine ⟨L, r', injective_neighbourHom A ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow, ← hUpoly, hr, ← hz, hL]
      show _ = T.1 (Fin.castAdd n i) * neighbourHom A D ^ L * U ^ N
      ring
    refine ⟨r₁, mul_right_cancel₀ (pow_ne_zero N (Finset.prod_ne_zero_iff.2 fun j _ =>
      indeterminates_ne_zero _) : U ^ N ≠ 0) ?_⟩
    rw [hz, hr₁, map_mul, map_pow, ← hUpoly, mul_comm]

end Bipartite

end Cluster
