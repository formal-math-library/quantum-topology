import Canon.Lemmas.Cluster.SeedTorusPositive
import Canon.Lemmas.Cluster.CoordinateSeedFloor

/-!
# The mutation of seed `A`-tori is a positive birational isomorphism of the split torus

The formula of the mutation of seed `A`-tori in a direction `k`, the exchange relation, is
a monomial isomorphism of the split torus with the character lattice `ℤ^I` followed by the
multiplication of the characters by powers of a binomial, so it is the pullback of the
coordinates along a positive birational isomorphism of the torus.
-/

noncomputable section

open AlgebraicGeometry

namespace Cluster

namespace CoordinateSeed

section Lattice

variable {I : Type} [DecidableEq I]

/-- The monomial part of the mutation of seed `A`-tori in the direction `k`, for the exponents
`c j` of the coordinates in the monomial that replaces the coordinate at `k`: the involution of
the lattice `ℤ^I` that changes the sign of the coordinate at `k` and adds `c j` times that
coordinate to the coordinate at every other `j`. -/
def aMutationLatticeEquiv (k : I) (c : I → ℤ) : (I → ℤ) ≃+ (I → ℤ) where
  toFun v j := if j = k then -v k else v j + c j * v k
  invFun v j := if j = k then -v k else v j + c j * v k
  left_inv v := by
    funext j
    by_cases hj : j = k
    · simp [hj]
    · simp [hj]
  right_inv v := by
    funext j
    by_cases hj : j = k
    · simp [hj]
    · simp [hj]
  map_add' v w := by
    funext j
    by_cases hj : j = k
    · simp [hj]
      ring
    · simp [hj]
      ring

theorem aMutationLatticeEquiv_apply (k : I) (c : I → ℤ) (v : I → ℤ) (j : I) :
    aMutationLatticeEquiv k c v j = if j = k then -v k else v j + c j * v k :=
  rfl

/-- The monomial part of the mutation in the direction `k` fixes the basis vectors at the other
vertices. -/
theorem aMutationLatticeEquiv_single_of_ne (k : I) (c : I → ℤ) {i : I} (hi : i ≠ k) :
    aMutationLatticeEquiv k c (Pi.single i 1) = Pi.single i 1 := by
  funext j
  rw [aMutationLatticeEquiv_apply, Pi.single_eq_of_ne' hi]
  by_cases hj : j = k
  · rw [if_pos hj, hj, Pi.single_eq_of_ne' hi, neg_zero]
  · rw [if_neg hj, mul_zero, add_zero]

/-- The monomial part of the mutation in the direction `k` takes the basis vector at `k` to its
opposite plus the vector of the exponents, when the exponent at `k` is zero. -/
theorem aMutationLatticeEquiv_single_self (k : I) {c : I → ℤ} (hc : c k = 0) :
    aMutationLatticeEquiv k c (Pi.single k 1) = -Pi.single k 1 + c := by
  funext j
  rw [aMutationLatticeEquiv_apply, Pi.single_eq_same, Pi.add_apply, Pi.neg_apply]
  by_cases hj : j = k
  · rw [if_pos hj, hj, Pi.single_eq_same, hc, add_zero]
  · rw [if_neg hj, Pi.single_eq_of_ne hj, mul_one, neg_zero]

end Lattice

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The formula of the mutation of seed `A`-tori in the direction `k` is the pullback of the
coordinates along a positive birational isomorphism of the split torus. -/
theorem exists_positiveBirationalIso_aMutation (s : CoordinateSeed I) (k : I) :
    ∃ E : PositiveBirationalIso (positiveTorus I) (positiveTorus I), ∀ i : I,
      E.pullback (rationalCoordinate i) =
        IsSeedTorusMap.aMutation s k rationalCoordinate i := by
  -- the exponents of the two monomials of the exchange relation
  set c : I → ℤ := fun j => ((-⌊s.ε k j⌋).toNat : ℤ) with hc
  set m : I → ℤ := fun j => ⌊s.ε k j⌋ with hm
  have hck : c k = 0 := by
    simp [hc, floor_ε_self]
  let n : (I → ℤ) →+ ℤ :=
    { toFun := fun v => -v k
      map_zero' := by simp
      map_add' := fun v w => by simp; ring }
  have hnm : n m = 0 := by
    show -m k = 0
    simp [hm, floor_ε_self]
  obtain ⟨E, hE⟩ := exists_positiveBirationalIso_monomial_mul (aMutationLatticeEquiv k c) m n hnm
  refine ⟨E, fun i => ?_⟩
  rw [rationalCoordinate, hE]
  by_cases hi : i = k
  · subst hi
    have hcoord (j : I) : (rationalCoordinate j : (torusScheme ℚ (I → ℤ)).functionField) ≠ 0 :=
      rationalMonomial_ne_zero _
    have hn1 : n (aMutationLatticeEquiv i c (Pi.single i 1)) = 1 := by
      show -(aMutationLatticeEquiv i c (Pi.single i 1) i) = 1
      rw [aMutationLatticeEquiv_apply, if_pos rfl, Pi.single_eq_same, neg_neg]
    have hminus : rationalMonomial c =
        ∏ j, (rationalCoordinate j : (torusScheme ℚ (I → ℤ)).functionField) ^
          (-⌊s.ε i j⌋).toNat := by
      rw [rationalMonomial_eq_prod]
      exact Finset.prod_congr rfl fun j _ => zpow_natCast _ _
    have hplus : rationalMonomial c * rationalMonomial m =
        ∏ j, (rationalCoordinate j : (torusScheme ℚ (I → ℤ)).functionField) ^
          ⌊s.ε i j⌋.toNat := by
      rw [rationalMonomial_eq_prod c, rationalMonomial_eq_prod m, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_add₀ (hcoord j), ← zpow_natCast]
      congr 1
      show ((-⌊s.ε i j⌋).toNat : ℤ) + ⌊s.ε i j⌋ = (⌊s.ε i j⌋.toNat : ℤ)
      omega
    rw [hn1, zpow_one, aMutationLatticeEquiv_single_self i hck, rationalMonomial_add,
      rationalMonomial_neg, IsSeedTorusMap.aMutation, Function.update_self, mul_assoc, mul_add,
      mul_one, hplus, hminus, div_eq_inv_mul, add_comm]
    rfl
  · have hn0 : n (aMutationLatticeEquiv k c (Pi.single i 1)) = 0 := by
      show -(aMutationLatticeEquiv k c (Pi.single i 1) k) = 0
      rw [aMutationLatticeEquiv_single_of_ne k c hi, Pi.single_eq_of_ne' hi, neg_zero]
    rw [hn0, zpow_zero, mul_one, aMutationLatticeEquiv_single_of_ne k c hi,
      IsSeedTorusMap.aMutation, Function.update_of_ne hi]
    rfl

end CoordinateSeed

end Cluster
