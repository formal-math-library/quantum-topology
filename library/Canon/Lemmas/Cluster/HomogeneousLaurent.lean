/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.GVector
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The g-vector of a homogeneous Laurent polynomial

The g-vector is unique, and a Laurent polynomial in the variables and the coefficients all whose
monomials have one degree has this degree as g-vector.

## Main definitions

* `Cluster.exponentWeight`: the degree of a Laurent monomial.

## Main statements

* `Cluster.IsGVector.unique`;
* `Cluster.isGVector_sum_prod_zpow`.
-/

noncomputable section

open MvPolynomial

namespace Cluster

variable {κ : Type*} [DecidableEq κ] {k : Type*} [CommRing k] [IsDomain k] {ε : Matrix κ κ ℤ}

/-- The g-vector of an element is unique. -/
theorem IsGVector.unique {z : FractionRing (MvPolynomial (κ ⊕ κ) k)} {g g' : κ → ℤ}
    (h : IsGVector ε z g) (h' : IsGVector ε z g') : g = g' := by
  obtain ⟨hz, P, Q, a, b, hQ, hPa, hQb, hPQ, rfl⟩ := h
  obtain ⟨-, P', Q', a', b', hQ', hPa', hQb', hPQ', rfl⟩ := h'
  have hinj := IsFractionRing.injective (MvPolynomial (κ ⊕ κ) k)
    (FractionRing (MvPolynomial (κ ⊕ κ) k))
  have hP : P ≠ 0 := fun hP => mul_ne_zero hz ((map_ne_zero_iff _ hinj).2 hQ)
    (by rw [hPQ, hP, map_zero])
  have he : P * Q' = P' * Q := hinj (by rw [map_mul, map_mul, ← hPQ, ← hPQ']; ring)
  exact sub_eq_sub_iff_add_eq_add.2 (IsWeightedHomogeneous.inj_right (he ▸ mul_ne_zero hP hQ')
    (he ▸ hPa.mul hQb') (hPa'.mul hQb))

variable [Fintype κ]

/-- The degree of the Laurent monomial with the exponent `p`. -/
def exponentWeight (ε : Matrix κ κ ℤ) (p : κ ⊕ κ → ℤ) : κ → ℤ :=
  ∑ l, p l • principalWeight ε l

/-- The degree in coordinates: that of the variables less that of the coefficients. -/
theorem exponentWeight_apply (ε : Matrix κ κ ℤ) (p : κ ⊕ κ → ℤ) (a : κ) :
    exponentWeight ε p a = p (Sum.inl a) - ∑ j, p (Sum.inr j) * ε j a := by
  simp [exponentWeight, Fintype.sum_sum_type, principalWeight, Finset.sum_apply, Pi.single_apply,
    sub_eq_add_neg, Finset.sum_neg_distrib]

/-- The degree is additive. -/
theorem exponentWeight_add (ε : Matrix κ κ ℤ) (p q : κ ⊕ κ → ℤ) :
    exponentWeight ε (p + q) = exponentWeight ε p + exponentWeight ε q := by
  simp [exponentWeight, add_smul, Finset.sum_add_distrib]

/-- A non-zero sum of Laurent monomials of one degree has this degree as g-vector. -/
theorem isGVector_sum_prod_zpow {α : Type*} (s : Finset α) (c : α → ℕ) (p : α → κ ⊕ κ → ℤ)
    {g : κ → ℤ} (hg : ∀ a ∈ s, exponentWeight ε (p a) = g)
    {z : FractionRing (MvPolynomial (κ ⊕ κ) k)} (hz : z ≠ 0)
    (hsum : z = ∑ a ∈ s, (c a : FractionRing (MvPolynomial (κ ⊕ κ) k)) *
      ∏ l, algebraMap (MvPolynomial (κ ⊕ κ) k) _ (X l) ^ p a l) :
    IsGVector ε z g := by
  classical
  set N : κ ⊕ κ → ℕ := fun l => s.sup fun a => (-p a l).toNat
  have hN : ∀ a ∈ s, ∀ l, 0 ≤ p a l + N l := fun a ha l => by
    have h : (-p a l).toNat ≤ N l := Finset.le_sup (f := fun a => (-p a l).toNat) ha
    omega
  set q : α → (κ ⊕ κ) →₀ ℕ := fun a => Finsupp.equivFunOnFinite.symm fun l => (p a l + N l).toNat
  set Nf : (κ ⊕ κ) →₀ ℕ := Finsupp.equivFunOnFinite.symm N
  have hmon : ∀ w : (κ ⊕ κ) →₀ ℕ, ∀ r : k, algebraMap (MvPolynomial (κ ⊕ κ) k)
      (FractionRing (MvPolynomial (κ ⊕ κ) k)) (monomial w r) =
        algebraMap _ _ (C r : MvPolynomial (κ ⊕ κ) k) *
          ∏ l, algebraMap (MvPolynomial (κ ⊕ κ) k) _ (X l) ^ w l := by
    intro w r
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ fun l => pow_zero _, map_prod]
    simp only [map_pow]
  have hweight : ∀ w : (κ ⊕ κ) →₀ ℕ, Finsupp.weight (principalWeight ε) w =
      exponentWeight ε fun l => (w l : ℤ) := fun w => by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun l => by simp), exponentWeight]
    exact Finset.sum_congr rfl fun l _ => (natCast_zsmul _ _).symm
  refine ⟨hz, ∑ a ∈ s, monomial (q a) (c a : k), monomial Nf 1,
    g + exponentWeight ε fun l => (N l : ℤ), exponentWeight ε fun l => (N l : ℤ),
    by simp, IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_, ?_, ?_,
    (add_sub_cancel_right _ _).symm⟩
  · refine isWeightedHomogeneous_monomial _ _ _ ?_
    rw [hweight, ← hg a ha, ← exponentWeight_add]
    congr 1
    funext l
    simp [q, Int.toNat_of_nonneg (hN a ha l)]
  · refine isWeightedHomogeneous_monomial _ _ _ ?_
    rw [hweight]
    rfl
  · rw [hsum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hmon, hmon, map_one, map_one, one_mul, map_natCast, map_natCast, mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ((map_ne_zero_iff _ (IsFractionRing.injective
      (MvPolynomial (κ ⊕ κ) k) _)).2 (X_ne_zero l))]
    simp [q, Nf, Int.toNat_of_nonneg (hN a ha l)]

end Cluster
