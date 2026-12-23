import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Expansion
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Expansions in adjacent seeds

An element that is a Laurent polynomial in two adjacent seeds has the same expansion in theta
functions in both, up to the change of labels.  This is shown layer by layer in the degree in the
coefficient variables other than that of the mutation: after the theta functions seen on one
side of the hyperplane are taken away, the layer of the one polynomial lies strictly on the other
side and that of the other polynomial, carried over, does not.

## Main statements

* `GarsideBaxter.DonaldsonThomas.expansionCoeff_mutation`: one expansion in adjacent seeds.
-/

open Cluster Matrix Finset

namespace GarsideBaxter.DonaldsonThomas

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J} {η : Matrix J J ℤ} {k : J}

/-- The change of labels as a bijection. -/
def thetaMutationEquiv (h0 : η k k = 0) : (J ⊕ J → ℤ) ≃ (J ⊕ J → ℤ) where
  toFun := thetaMutation η k
  invFun g := Sum.elim
    (fun a => if a = k then -g (.inl k) else
      g (.inl a) - max (η k a) 0 * -g (.inl k) - η k a * max (g (.inl k)) 0)
    fun a => if a = k then
      -g (.inr k) - max (-g (.inl k)) 0 + ∑ j, max (η j k) 0 * g (.inr j) else g (.inr a)
  left_inv g := by
    funext x
    rcases x with a | a <;> by_cases ha : a = k
    · simp [thetaMutation, ha]
    · simp [thetaMutation, ha]
      ring
    · subst ha
      simp only [thetaMutation, Sum.elim_inr, Sum.elim_inl, if_true, neg_neg]
      rw [Finset.sum_congr rfl fun j _ => show max (η j a) 0 * (if j = a then
        -g (.inr a) - max (g (.inl a)) 0 + ∑ i, max (η i a) 0 * g (.inr i) else g (.inr j)) =
          max (η j a) 0 * g (.inr j) by by_cases hj : j = a <;> simp [hj, h0]]
      ring
    · simp [thetaMutation, ha]
  right_inv g := by
    funext x
    rcases x with a | a <;> by_cases ha : a = k
    · simp [thetaMutation, ha]
    · simp [thetaMutation, ha]
      ring
    · subst ha
      simp only [thetaMutation, Sum.elim_inr, Sum.elim_inl, if_true]
      rw [Finset.sum_congr rfl fun j _ => show max (η j a) 0 * (if j = a then
        -g (.inr a) - max (-g (.inl a)) 0 + ∑ i, max (η i a) 0 * g (.inr i) else g (.inr j)) =
          max (η j a) 0 * g (.inr j) by by_cases hj : j = a <;> simp [hj, h0]]
      ring
    · simp [thetaMutation, ha]

/-- The bijection is the change of labels. -/
theorem thetaMutationEquiv_apply (h0 : η k k = 0) (g : J ⊕ J → ℤ) :
    thetaMutationEquiv h0 g = thetaMutation η k g := rfl

/-- The change of labels keeps the degree off `k`. -/
theorem offCoefficientDegree_thetaMutation (η : Matrix J J ℤ) (k : J) (g : J ⊕ J → ℤ) :
    offCoefficientDegree ex k (thetaMutation η k g) = offCoefficientDegree ex k g :=
  Finset.sum_congr rfl fun i hi => by simp [thetaMutation, Finset.ne_of_mem_erase hi]

/-- A degree of degree zero off `k` is a multiple of the unit degree of `k`. -/
theorem eq_single_of_offCoefficientDegree (η : Matrix J J ℤ) (k : ex) {ν : exIndices ex →₀ ℕ}
    (h : offCoefficientDegree ex k (wallExponent (prinMatrix η ex) ν) ≤ 0) :
    ν = Finsupp.single (exIndex k) (ν (exIndex k)) := by
  simp only [offCoefficientDegree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, wallExponent_prinMatrix,
    Sum.elim_inr] at h
  refine Finsupp.ext fun j => ?_
  obtain ⟨i, rfl⟩ := exists_exIndex_eq j
  by_cases hi : i = k
  · subst hi
    rw [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne fun e => hi (exIndex_injective e)]
    have := (Finset.single_le_sum (f := fun i => degreeCoord ν i)
      (fun a ha => (Int.natCast_nonneg _).trans_eq
        (degreeCoord_eq ν ⟨a, Finset.mem_of_mem_erase ha⟩).symm)
      (Finset.mem_erase.2 ⟨fun e => hi (Subtype.ext e), i.2⟩)).trans h
    simp only [degreeCoord_eq] at this
    omega

/-- The exponent of a multiple of the unit degree of `k` does not see the variable of `k`. -/
theorem wallExponent_single_apply_self (k : ex) (h0 : η k k = 0) (j : ℕ) :
    wallExponent (prinMatrix η ex) (Finsupp.single (exIndex k) j) (.inl k.1) = 0 := by
  rw [wallExponent_prinMatrix]
  simp only [Sum.elim_inl, sum_mul_degreeCoord]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = k
  · simp [hi, h0]
  · rw [Finsupp.single_eq_of_ne fun e => hi (exIndex_injective e)]
    simp

/-- A label that is not negative at `k` has no bend at the hyperplane of `k`. -/
theorem thetaCoeff_single (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) {k : ex} {q : J ⊕ J → ℤ}
    (hq : 0 ≤ q (.inl k.1)) {j : ℕ} (hj : j ≠ 0) :
    thetaCoeff η ex q (Finsupp.single (exIndex k) j) = 0 := by
  obtain ⟨𝔇, hD⟩ := exists_diagram_prinMatrix hη
  obtain ⟨Q, hQ, hpos⟩ := exists_isGenericOn_pos (J ⊕ J)
  have h0 := apply_self_eq_zero_of_mem hη k
  rw [← lineSum_eq_thetaCoeff hη (fun i j => prinMatrix_inl η _ _) hD hQ (fun i _ => hpos i)
    (m := q) (fun _ _ => rfl), ScatteringDiagram.lineSum, if_neg (by simpa using hj), zero_add]
  refine Finset.sum_eq_zero fun p _ => if_neg ?_
  obtain ⟨hp2, hgcd, hle⟩ := mem_bendDegrees.1 p.2
  have hsingle : p.1.1 = Finsupp.single (exIndex k) 1 := by
    have hsupp : p.1.1 = Finsupp.single (exIndex k) (p.1.1 (exIndex k)) := by
      refine Finsupp.ext fun i => ?_
      rcases eq_or_ne i (exIndex k) with rfl | hi
      · rw [Finsupp.single_eq_same]
      · have := hle i
        rw [Finsupp.single_eq_of_ne hi] at this ⊢
        simp only [Finsupp.smul_apply, smul_eq_mul, Nat.le_zero, mul_eq_zero] at this
        exact this.resolve_left hp2.ne'
    rw [hsupp]
    congr 1
    refine Nat.dvd_one.1 (hgcd ▸ Finset.dvd_gcd fun i _ => ?_)
    rw [hsupp]
    rcases eq_or_ne i (exIndex k) with rfl | hi
    · simp
    · simp [Finsupp.single_eq_of_ne hi]
  rw [hsingle, wallHeight_single, intPairing_wallNormal_single, Pi.add_apply]
  change ¬(q (.inl k.1) + wallExponent (prinMatrix η ex) _ (.inl k.1) ≠ 0 ∧
    0 < -Q (.inl k.1) / ((q (.inl k.1) + wallExponent (prinMatrix η ex) _ (.inl k.1) : ℤ) : ℝ))
  rw [wallExponent_single_apply_self k h0, add_zero]
  exact fun h => absurd h.2 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (hpos _).le) (by exact_mod_cast hq)))

/-- A combination of labels in one layer, in that layer on the side without bends and below. -/
theorem thetaCombination_apply_layer (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) {k : ex} {d : (J ⊕ J → ℤ) →₀ ℚ} {L : ℤ}
    (hd : ∀ q ∈ d.support, offCoefficientDegree ex k q = L)
    {r : J ⊕ J → ℤ} (hr : offCoefficientDegree ex k r ≤ L)
    (hk : offCoefficientDegree ex k r = L → 0 ≤ r (.inl k.1)) :
    thetaCombination η ex d r = d r := by
  refine thetaCombination_apply_eq hη hfin d fun q hq ν hν hqr => ?_
  have h1 := offCoefficientDegree_wallExponent_nonneg η k.1 ν
  have h2 : offCoefficientDegree ex k r =
      L + offCoefficientDegree ex k (wallExponent (prinMatrix η ex) ν) := by
    rw [hqr, map_add, hd q hq]
  have hs := eq_single_of_offCoefficientDegree η k (ν := ν) (by linarith)
  by_contra hne
  refine hν ?_
  rw [hs] at hne hqr ⊢
  refine thetaCoeff_single hη ?_ fun h => hne (by rw [h, Finsupp.single_zero])
  have h3 := hk (le_antisymm hr (by linarith))
  rwa [hqr, Pi.add_apply, wallExponent_single_apply_self k (apply_self_eq_zero_of_mem hη k),
    add_zero] at h3

/-- The exchange polynomial of the mutation at `k`. -/
abbrev prinExchangeSum (η : Matrix J J ℤ) (k : J) {F : Type*} [Field F] (z : J ⊕ J → F) : F :=
  z (.inr k) * (∏ j, z (.inl j) ^ (η k j).toNat) + ∏ j, z (.inl j) ^ (-η k j).toNat

variable {F : Type*} [Field F] {z : J ⊕ J → F}

/-- A monomial of the mutated seed in the coordinates of the seed. -/
theorem exists_prod_zpow_mutation (h0 : η k k = 0) (hz : ∀ s, z s ≠ 0) (r : J ⊕ J → ℤ) :
    ∃ e : J ⊕ J → ℤ, offCoefficientDegree ex k e = offCoefficientDegree ex k r ∧
      e (.inl k) = -r (.inl k) ∧
      ∏ s, principalAMutation η k z s ^ r s =
        (∏ s, z s ^ e s) * prinExchangeSum η k z ^ r (.inl k) := by
  refine ⟨Sum.elim (fun a => if a = k then -r (.inl k) else r (.inl a)) fun a => if a = k then
    -r (.inr k) + ∑ j, max (η j k) 0 * r (.inr j) else r (.inr a),
    Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi], by simp, ?_⟩
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, mul_right_comm]
  congr 1
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_right_comm]
    congr 1
    · simp [principalAMutation, prinExchangeSum, mul_zpow]
    · exact Finset.prod_congr rfl fun a ha => by
        simp [principalAMutation, Finset.ne_of_mem_erase ha]
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    simp only [principalAMutation, Sum.elim_inr, if_true]
    rw [Finset.prod_congr rfl fun a ha => show (if a = k then (z (.inr k))⁻¹ else
        z (.inr a) * z (.inr k) ^ (η a k).toNat) ^ r (.inr a) =
        z (.inr a) ^ r (.inr a) * z (.inr k) ^ (max (η a k) 0 * r (.inr a)) by
          rw [if_neg (Finset.ne_of_mem_erase ha), mul_zpow, ← zpow_natCast, ← zpow_mul,
            Int.toNat_eq_max],
      Finset.prod_mul_distrib, prod_zpow_eq (hz _), zpow_add₀ (hz _), zpow_neg, inv_zpow,
      ← Finset.add_sum_erase (a := k) _ _ (Finset.mem_univ k), h0, max_self, zero_mul, zero_add,
      mul_assoc]
    congr 1
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun a ha => by simp [Finset.ne_of_mem_erase ha]

variable [Algebra ℚ F]

/-- The span of the monomials of the exponents in a set. -/
abbrev monomialSpan (z : J ⊕ J → F) (S : Set (J ⊕ J → ℤ)) : Submodule ℚ F :=
  Submodule.span ℚ ((fun r => ∏ s, z s ^ r s) '' S)

/-- Multiplication by powers of the exchange polynomial keeps the layer and the side. -/
theorem mul_prinExchangeSum_pow_mem (h0 : η k k = 0) (hz : ∀ s, z s ≠ 0) {S : Set (J ⊕ J → ℤ)}
    (hS : ∀ e e', e ∈ S → offCoefficientDegree ex k e' = offCoefficientDegree ex k e →
      e' (.inl k) = e (.inl k) → e' ∈ S) {x : F} (hx : x ∈ monomialSpan z S) (n : ℕ) :
    x * prinExchangeSum η k z ^ n ∈ monomialSpan z S := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    generalize x * prinExchangeSum η k z ^ n = y at ih
    induction ih using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨e, he, rfl⟩ := hy
      have hmono : ∀ c : J ⊕ J → ℤ, c (.inl k) = 0 → offCoefficientDegree ex k c = 0 →
          (∏ s, z s ^ e s) * ∏ s, z s ^ c s ∈ monomialSpan z S := fun c hc hc' => by
        refine Submodule.subset_span ⟨e + c, hS e _ he (by rw [map_add, hc', add_zero])
          (by rw [Pi.add_apply, hc, add_zero]), ?_⟩
        simp only [Pi.add_apply, zpow_add₀ (hz _), Finset.prod_mul_distrib]
      rw [prinExchangeSum, mul_add]
      refine Submodule.add_mem _ ?_ ?_
      · convert hmono (Sum.elim (fun j => ((η k j).toNat : ℤ)) fun a => if a = k then 1 else 0)
          (by simp [h0]) (Finset.sum_eq_zero fun i hi => by simp [Finset.ne_of_mem_erase hi])
          using 2
        simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, zpow_natCast]
        rw [Finset.prod_eq_single k
          (f := fun a => z (.inr a) ^ (if a = k then (1 : ℤ) else 0))
          (fun a _ ha => by rw [if_neg ha, zpow_zero]) (by simp), if_pos rfl, zpow_one, mul_comm]
      · set c : J ⊕ J → ℤ := Sum.elim (fun j => ((-η k j).toNat : ℤ)) fun _ => 0 with hc
        have hck : c (.inl k) = 0 := by rw [hc, Sum.elim_inl, h0]; rfl
        have hc0 : offCoefficientDegree ex k c = 0 := Finset.sum_eq_zero fun i _ => rfl
        convert hmono c hck hc0 using 2
        simp only [hc, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, zpow_natCast,
          zpow_zero, Finset.prod_const_one, mul_one]
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

omit [DecidableEq J] in
/-- A Laurent polynomial lies in the span of its monomials. -/
theorem monomialSum_mem (z : J ⊕ J → F) {P : (J ⊕ J → ℤ) →₀ ℚ} {S : Set (J ⊕ J → ℤ)}
    (hP : ∀ r ∈ P.support, r ∈ S) : monomialSum z P ∈ monomialSpan z S := by
  rw [monomialSum, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun r hr =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hP r hr, rfl⟩)

/-- Coordinates with independent monomials are not zero. -/
theorem ne_zero_of_linearIndependent_prod_zpow
    (hz : LinearIndependent ℚ fun r : J ⊕ J → ℤ => ∏ s, z s ^ r s) (s : J ⊕ J) : z s ≠ 0 := by
  simpa [Finset.prod_eq_single s, Pi.single_apply] using hz.ne_zero (Pi.single s 1)

/-- The exchange polynomial is not zero. -/
theorem prinExchangeSum_ne_zero
    (hz' : LinearIndependent ℚ fun r : J ⊕ J → ℤ => ∏ s, principalAMutation η k z s ^ r s) :
    prinExchangeSum η k z ≠ 0 := fun hN => by
  refine ne_zero_of_linearIndependent_prod_zpow hz' (.inl k) ?_
  change Sum.elim _ _ (Sum.inl k) = (0 : F)
  rw [Sum.elim_inl, Function.update_self]
  exact mul_eq_zero_of_right _ hN

/-- A polynomial of the mutated seed, times a large power of the exchange polynomial, in the
monomials of the seed. -/
theorem monomialSum_mul_pow_mem (h0 : η k k = 0) (hz : ∀ s, z s ≠ 0)
    (hN : prinExchangeSum η k z ≠ 0) {P : (J ⊕ J → ℤ) →₀ ℚ} {M : ℕ}
    (hM : ∀ r ∈ P.support, 0 ≤ r (.inl k) + M) {S : Set (J ⊕ J → ℤ)}
    (hS : ∀ e e', e ∈ S → offCoefficientDegree ex k e' = offCoefficientDegree ex k e →
      e' (.inl k) = e (.inl k) → e' ∈ S)
    (hP : ∀ r ∈ P.support, ∀ e, offCoefficientDegree ex k e = offCoefficientDegree ex k r →
      e (.inl k) = -r (.inl k) → e ∈ S) :
    monomialSum (principalAMutation η k z) P * prinExchangeSum η k z ^ M ∈ monomialSpan z S := by
  rw [monomialSum, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨e, he, hek, hprod⟩ := exists_prod_zpow_mutation h0 hz q
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hM q hq)
  rw [hprod, mul_assoc, ← zpow_natCast, ← zpow_add₀ hN, hn, zpow_natCast]
  exact mul_prinExchangeSum_pow_mem h0 hz hS
    (Submodule.subset_span ⟨e, hP q hq e he hek, rfl⟩) n

/-- The lowest layers of two forms of one element that lie on different sides vanish. -/
theorem layer_eq_zero (h0 : η k k = 0)
    (hz : LinearIndependent ℚ fun r : J ⊕ J → ℤ => ∏ s, z s ^ r s)
    (hz' : LinearIndependent ℚ fun r : J ⊕ J → ℤ => ∏ s, principalAMutation η k z s ^ r s)
    {P P' : (J ⊕ J → ℤ) →₀ ℚ} {L : ℤ}
    (heq : monomialSum z P = monomialSum (principalAMutation η k z) P')
    (hP : ∀ r ∈ P.support, L ≤ offCoefficientDegree ex k r ∧
      (offCoefficientDegree ex k r = L → r (.inl k) < 0))
    (hP' : ∀ r ∈ P'.support, L ≤ offCoefficientDegree ex k r ∧
      (offCoefficientDegree ex k r = L → r (.inl k) ≤ 0))
    {r : J ⊕ J → ℤ} (hr : offCoefficientDegree ex k r = L) : P r = 0 ∧ P' r = 0 := by
  classical
  set z' := principalAMutation η k z
  have hne := ne_zero_of_linearIndependent_prod_zpow hz
  have hN := prinExchangeSum_ne_zero (η := η) (k := k) hz'
  set N := prinExchangeSum η k z
  set M : ℕ := P'.support.sup fun r => (-r (.inl k)).toNat
  have hM : ∀ r ∈ P'.support, 0 ≤ r (.inl k) + M := fun r hr => by
    have : (-r (.inl k)).toNat ≤ M :=
      Finset.le_sup (f := fun r : J ⊕ J → ℤ => (-r (.inl k)).toNat) hr
    omega
  let A : Set (J ⊕ J → ℤ) := {e | offCoefficientDegree ex k e = L ∧ e (.inl k) < 0}
  let B : Set (J ⊕ J → ℤ) := {e | offCoefficientDegree ex k e = L ∧ 0 ≤ e (.inl k)}
  let C : Set (J ⊕ J → ℤ) := {e | L < offCoefficientDegree ex k e}
  let low := fun r : J ⊕ J → ℤ => offCoefficientDegree ex k r = L
  have hxA : monomialSum z (P.filter low) * N ^ M ∈ monomialSpan z A := by
    refine mul_prinExchangeSum_pow_mem (S := A) h0 hne (fun e e' he h1 h2 =>
      ⟨h1.trans he.1, lt_of_eq_of_lt h2 he.2⟩) (monomialSum_mem z fun q hq => ?_) M
    rw [Finsupp.support_filter, Finset.mem_filter] at hq
    exact ⟨hq.2, (hP q hq.1).2 hq.2⟩
  have hxC : monomialSum z (P.filter fun r => ¬low r) * N ^ M ∈ monomialSpan z C := by
    refine mul_prinExchangeSum_pow_mem (ex := ex) (S := C) h0 hne (fun e e' he h1 _ => ?_)
      (monomialSum_mem z fun q hq => ?_) M
    · exact lt_of_lt_of_eq he h1.symm
    · rw [Finsupp.support_filter, Finset.mem_filter] at hq
      exact lt_of_le_of_ne (hP q hq.1).1 (Ne.symm hq.2)
  have hxB : monomialSum z' (P'.filter low) * N ^ M ∈ monomialSpan z B := by
    refine monomialSum_mul_pow_mem h0 hne hN (fun q hq => hM q ?_) (S := B)
      (fun e e' he h1 h2 => ⟨h1.trans he.1, le_of_le_of_eq he.2 h2.symm⟩)
      fun q hq e he hek => ?_
    all_goals rw [Finsupp.support_filter, Finset.mem_filter] at hq
    · exact hq.1
    · exact ⟨he.trans hq.2, by rw [hek]; linarith [(hP' q hq.1).2 hq.2]⟩
  have hxC' : monomialSum z' (P'.filter fun r => ¬low r) * N ^ M ∈ monomialSpan z C := by
    refine monomialSum_mul_pow_mem h0 hne hN (fun q hq => hM q ?_) (S := C)
      (fun e e' he h1 _ => lt_of_lt_of_eq he h1.symm) fun q hq e he _ => ?_
    all_goals rw [Finsupp.support_filter, Finset.mem_filter] at hq
    · exact hq.1
    · exact lt_of_lt_of_eq (lt_of_le_of_ne (hP' q hq.1).1 (Ne.symm hq.2)) he.symm
  rw [← P.filter_add_filter_not low, ← P'.filter_add_filter_not low, map_add,
    map_add] at heq
  have hadd := congrArg (· * N ^ M) heq
  simp only [add_mul] at hadd
  have h1 : monomialSum z (P.filter low) * N ^ M = 0 := by
    refine Submodule.disjoint_def.1 (hz.disjoint_span_image (s := A) (t := B ∪ C)
      (Set.disjoint_left.2 fun e hA hBC => hBC.elim (fun hB => (not_le.2 hA.2) hB.2)
        fun hC => ne_of_gt hC hA.1)) _ hxA ?_
    rw [← add_sub_cancel_right (monomialSum z (P.filter low) * N ^ M)
      (monomialSum z (P.filter fun r => ¬low r) * N ^ M), hadd]
    exact Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.span_mono (Set.image_mono Set.subset_union_left) hxB)
      (Submodule.span_mono (Set.image_mono Set.subset_union_right) hxC'))
      (Submodule.span_mono (Set.image_mono Set.subset_union_right) hxC)
  have h2 : monomialSum z' (P'.filter low) * N ^ M = 0 := by
    refine Submodule.disjoint_def.1 (hz.disjoint_span_image (s := B) (t := C)
      (Set.disjoint_left.2 fun e hB hC => ne_of_gt hC hB.1)) _ hxB ?_
    rw [show monomialSum z' (P'.filter low) * N ^ M = monomialSum z (P.filter fun r => ¬low r) *
      N ^ M - monomialSum z' (P'.filter fun r => ¬low r) * N ^ M by
        rw [h1, zero_add] at hadd; rw [hadd]; ring]
    exact Submodule.sub_mem _ hxC hxC'
  have hP0 : P.filter low = 0 := linearIndependent_iff.1 hz _
    ((mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ hN))
  have hP0' : P'.filter low = 0 := linearIndependent_iff.1 hz' _
    ((mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hN))
  have e1 := congrArg (· r) hP0
  have e2 := congrArg (· r) hP0'
  simp only [Finsupp.filter_apply_pos low _ (show low r from hr), Finsupp.zero_apply] at e1 e2
  exact ⟨e1, e2⟩

/-- A combination of theta functions in the coordinates of the mutated seed. -/
theorem monomialSum_thetaCombination_mutation (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) {k : ex} (h0 : η k.1 k.1 = 0) (hz : ∀ s, z s ≠ 0)
    (hk : principalAMutation η k.1 z (.inl k.1) ≠ 0) (c : (J ⊕ J → ℤ) →₀ ℚ) :
    monomialSum z (thetaCombination η ex c) = monomialSum (principalAMutation η k.1 z)
      (thetaCombination (matrixMutation id η k.1) ex (c.mapDomain (thetaMutationEquiv h0))) := by
  have hfin' := hasFiniteThetas_mutation hη k hfin
  rw [monomialSum_thetaCombination hfin, monomialSum_thetaCombination hfin',
    Finsupp.linearCombination_mapDomain]
  exact congrArg (Finsupp.linearCombination ℚ · c)
    (funext fun g => thetaElement_mutation hη k hfin' hz hk g)

omit [Algebra ℚ F] in
/-- The labels of one layer that agree with one polynomial on the side without bends and with the
other, carried over, on the other side. -/
theorem exists_layer_correction (h0 : η k k = 0) (R R' : (J ⊕ J → ℤ) →₀ ℚ) (L : ℤ) :
    ∃ d : (J ⊕ J → ℤ) →₀ ℚ, (∀ q ∈ d.support, offCoefficientDegree ex k q = L) ∧
      (∀ q ∈ (d.mapDomain (thetaMutationEquiv h0)).support, offCoefficientDegree ex k q = L) ∧
      (∀ r, offCoefficientDegree ex k r = L → 0 ≤ r (.inl k) → d r = R r) ∧
      ∀ r, offCoefficientDegree ex k r = L → 0 < r (.inl k) →
        d.mapDomain (thetaMutationEquiv h0) r = R' r := by
  classical
  set τ := thetaMutationEquiv h0
  have hoff : ∀ r, offCoefficientDegree ex k (τ.symm r) = offCoefficientDegree ex k r := fun r => by
    conv_rhs => rw [← τ.apply_symm_apply r]
    exact (offCoefficientDegree_thetaMutation η k _).symm
  have hkneg : ∀ r, τ.symm r (.inl k) = -r (.inl k) := fun r => by
    simp [τ, thetaMutationEquiv]
  set d : (J ⊕ J → ℤ) →₀ ℚ :=
    (R.filter fun r => offCoefficientDegree ex k r = L ∧ 0 ≤ r (.inl k)) +
      (R'.filter fun r => offCoefficientDegree ex k r = L ∧ 0 < r (.inl k)).mapDomain τ.symm
  have hd : ∀ q ∈ d.support, offCoefficientDegree ex k q = L := fun q hq => by
    rcases Finset.mem_union.1 (Finsupp.support_add hq) with hq | hq
    · rw [Finsupp.support_filter, Finset.mem_filter] at hq
      exact hq.2.1
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
      rw [Finsupp.support_filter, Finset.mem_filter] at hr
      rw [hoff, hr.2.1]
  refine ⟨d, hd, fun q hq => ?_, fun r hr hrk => ?_, fun r hr hrk => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
    rw [thetaMutationEquiv_apply, offCoefficientDegree_thetaMutation, hd r hr]
  · rw [Finsupp.add_apply, Finsupp.filter_apply, if_pos ⟨hr, hrk⟩]
    conv_lhs => rw [← τ.symm_apply_apply r, Finsupp.mapDomain_apply τ.symm.injective]
    rw [τ.symm_apply_apply, Finsupp.filter_apply, if_neg, add_zero]
    intro h
    have h2 := hkneg (τ r)
    rw [τ.symm_apply_apply] at h2
    linarith [h.2]
  · conv_lhs => rw [← τ.apply_symm_apply r, Finsupp.mapDomain_apply τ.injective]
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply τ.symm.injective,
      Finsupp.filter_apply, Finsupp.filter_apply, if_neg, if_pos ⟨hr, hrk⟩, zero_add]
    exact fun h => by linarith [h.2, hkneg r]

/-- One layer more: forms of one element that vanish below a layer vanish in it too after the
same combination is taken away from both. -/
theorem exists_agree_layer (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (hfin : HasFiniteThetas η ex)
    {k : ex}
    (h0 : η k.1 k.1 = 0) (hz : LinearIndependent ℚ fun r : J ⊕ J → ℤ => ∏ s, z s ^ r s)
    (hz' : LinearIndependent ℚ fun r : J ⊕ J → ℤ => ∏ s, principalAMutation η k.1 z s ^ r s)
    {R R' : (J ⊕ J → ℤ) →₀ ℚ} {L : ℤ}
    (heq : monomialSum z R = monomialSum (principalAMutation η k.1 z) R')
    (hR : ∀ r, offCoefficientDegree ex k r < L → R r = 0)
    (hR' : ∀ r, offCoefficientDegree ex k r < L → R' r = 0) :
    ∃ d : (J ⊕ J → ℤ) →₀ ℚ,
      (∀ r, offCoefficientDegree ex k r ≤ L → (R - thetaCombination η ex d) r = 0) ∧
      ∀ r, offCoefficientDegree ex k r ≤ L → (R' - thetaCombination (matrixMutation id η k.1) ex
        (d.mapDomain (thetaMutationEquiv h0))) r = 0 := by
  obtain ⟨d, hd, hd', h1, h2⟩ := exists_layer_correction h0 R R' L
  have hη' := matrixMutation_skew_of_mem hη k
  have hfin' := hasFiniteThetas_mutation hη k hfin
  have hR1 : ∀ r, offCoefficientDegree ex k r ≤ L →
      (offCoefficientDegree ex k r = L → 0 ≤ r (.inl k.1)) →
      (R - thetaCombination η ex d) r = 0 := fun r hr hrk => by
    rw [Finsupp.sub_apply, thetaCombination_apply_layer hη hfin hd hr hrk]
    rcases hr.lt_or_eq with h | h
    · rw [hR r h, Finsupp.notMem_support_iff.1 fun hm => h.ne (hd r hm), sub_self]
    · rw [h1 r h (hrk h), sub_self]
  have hR2 : ∀ r, offCoefficientDegree ex k r ≤ L →
      (offCoefficientDegree ex k r = L → 0 < r (.inl k.1)) →
      (R' - thetaCombination (matrixMutation id η k.1) ex
        (d.mapDomain (thetaMutationEquiv h0))) r = 0 := fun r hr hrk => by
    rw [Finsupp.sub_apply, thetaCombination_apply_layer hη' hfin' hd' hr fun h => (hrk h).le]
    rcases hr.lt_or_eq with h | h
    · rw [hR' r h, Finsupp.notMem_support_iff.1 fun hm => h.ne (hd' r hm), sub_self]
    · rw [h2 r h (hrk h), sub_self]
  have key := fun r => layer_eq_zero (L := L) (r := r) h0 hz hz' (P := R - thetaCombination η ex d)
    (P' := R' - thetaCombination (matrixMutation id η k.1) ex (d.mapDomain (thetaMutationEquiv h0)))
    (by rw [map_sub, map_sub, heq, monomialSum_thetaCombination_mutation hη hfin h0
      (ne_zero_of_linearIndependent_prod_zpow hz)
      (ne_zero_of_linearIndependent_prod_zpow hz' _)])
    (fun r hr => by
      rw [Finsupp.mem_support_iff] at hr
      refine ⟨le_of_not_gt fun h => hr (hR1 r h.le fun e => absurd e h.ne), fun e => ?_⟩
      exact lt_of_not_ge fun h => hr (hR1 r e.le fun _ => h))
    fun r hr => by
      rw [Finsupp.mem_support_iff] at hr
      refine ⟨le_of_not_gt fun h => hr (hR2 r h.le fun e => absurd e h.ne), fun e => ?_⟩
      exact le_of_not_gt fun h => hr (hR2 r e.le fun _ => h)
  refine ⟨d, fun r hr => ?_, fun r hr => ?_⟩ <;> rcases hr.lt_or_eq with h | h
  · exact hR1 r h.le fun e => absurd e h.ne
  · exact (key r h).1
  · exact hR2 r h.le fun e => absurd e h.ne
  · exact (key r h).2

/-- **One expansion in adjacent seeds.** -/
theorem expansionCoeff_mutation (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (hfin : HasFiniteThetas η ex)
    (k : ex)
    (hz : LinearIndependent ℚ fun r : J ⊕ J → ℤ => ∏ s, z s ^ r s)
    (hz' : LinearIndependent ℚ fun r : J ⊕ J → ℤ => ∏ s, principalAMutation η k.1 z s ^ r s)
    {P P' : (J ⊕ J → ℤ) →₀ ℚ}
    (heq : monomialSum z P = monomialSum (principalAMutation η k.1 z) P') (q : J ⊕ J → ℤ) :
    expansionCoeff (matrixMutation id η k.1) ex P' (thetaMutation η k.1 q) =
      expansionCoeff η ex P q := by
  classical
  set η' := matrixMutation id η k.1
  have hη' := matrixMutation_skew_of_mem hη k
  have hfin' := hasFiniteThetas_mutation hη k hfin
  have h0 := apply_self_eq_zero_of_mem hη k
  set τ := thetaMutationEquiv h0
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ r ∈ P.support ∪ P'.support, b < offCoefficientDegree ex k r := by
    obtain ⟨b, hb⟩ := ((P.support ∪ P'.support).image (offCoefficientDegree ex k)).bddBelow
    exact ⟨b - 1, fun r hr => by
      linarith [hb (Finset.mem_coe.2 (Finset.mem_image_of_mem (offCoefficientDegree ex k) hr))]⟩
  suffices key : ∀ n : ℕ, ∃ c : (J ⊕ J → ℤ) →₀ ℚ,
      (∀ r, offCoefficientDegree ex k r ≤ b + n → (P - thetaCombination η ex c) r = 0) ∧
      ∀ r, offCoefficientDegree ex k r ≤ b + n →
        (P' - thetaCombination η' ex (c.mapDomain τ)) r = 0 by
    obtain ⟨c, hc, hc'⟩ := key (offCoefficientDegree ex k q - b).toNat
    have hq : offCoefficientDegree ex k q ≤ b + (offCoefficientDegree ex k q - b).toNat := by omega
    rw [← sub_add_cancel P (thetaCombination η ex c),
      ← sub_add_cancel P' (thetaCombination η' ex (c.mapDomain τ)), expansionCoeff_add hη hfin,
      expansionCoeff_add hη' hfin', expansionCoeff_eq_zero_of_layer hη hfin k hc hq,
      expansionCoeff_eq_zero_of_layer hη' hfin' k hc'
        (by rwa [offCoefficientDegree_thetaMutation]), ← thetaMutationEquiv_apply h0,
      Finsupp.mapDomain_apply τ.injective]
  intro n
  induction n with
  | zero =>
    refine ⟨0, fun r hr => ?_, fun r hr => ?_⟩ <;>
      simp only [Finsupp.mapDomain_zero, map_zero, sub_zero, ← Finsupp.notMem_support_iff] <;>
      intro h <;> have := hb r (Finset.mem_union.2 (by simp [h])) <;> rw [Nat.cast_zero] at hr <;>
      linarith
  | succ n ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    obtain ⟨d, hd, hd'⟩ := exists_agree_layer hη hfin h0 hz hz' (L := b + (n + 1 : ℕ))
      (R := P - thetaCombination η ex c) (R' := P' - thetaCombination η' ex (c.mapDomain τ))
      (by rw [map_sub, map_sub, heq, monomialSum_thetaCombination_mutation hη hfin h0
        (ne_zero_of_linearIndependent_prod_zpow hz)
        (ne_zero_of_linearIndependent_prod_zpow hz' _)])
      (fun r hr => hc r (by push_cast at hr; omega)) fun r hr => hc' r (by push_cast at hr; omega)
    refine ⟨c + d, fun r hr => ?_, fun r hr => ?_⟩
    · rw [map_add, ← sub_sub]
      exact hd r hr
    · rw [Finsupp.mapDomain_add, map_add, ← sub_sub]
      exact hd' r hr

end

end GarsideBaxter.DonaldsonThomas
