import Canon.Cluster.FeedXVariety
import Canon.Lemmas.Cluster.FeedExamples
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The number `2` on a cluster `X`-variety of dimension one

The cluster `X`-variety of a feed with exchange matrix `0` is its first torus: the regular
functions are the Laurent polynomials with integer coefficients in the coordinates.  For a
feed on one index this is a torus of dimension one, and on it the regular function `2` is
irreducible: in the ring of Laurent polynomials with integer coefficients in one
indeterminate, one of two factors with product `2` is invertible.  On the cluster `A`-variety
of the feed of type `A₁` there is the factorisation `2 = A * (2 / A)` into functions that are
not invertible, so this tells the two varieties apart.

* `Cluster.RationalFeed.clusterXVariety.regularFunctions_eq_closure_of_ε_eq_zero`: the regular
  functions of the cluster `X`-variety of a feed with exchange matrix `0` are the Laurent
  polynomials.
* `Cluster.isUnit_or_isUnit_of_mul_eq_two`: in the ring of Laurent polynomials in one
  coordinate, a product equal to `2` has an invertible factor.
* `Cluster.isUnit_or_isUnit_of_mul_eq_two_clusterXVariety`: on the cluster `X`-variety of a feed
  on one index with exchange matrix `0`, a product equal to `2` has an invertible factor.
-/

namespace Cluster.RationalFeed.clusterXVariety

open ClusterTransformation

universe u

/-- For a feed with exchange matrix `0`, every feed equivalent to it has exchange matrix `0`,
and each of its cluster `X`-coordinates is `X_i` or `1 / X_i` for the corresponding index
`i`. -/
theorem coordinates_eq_of_ε_eq_zero {I : Type u} [Finite I] {f : RationalFeed I}
    (hf : f.ε = 0) {J : Type u} [Finite J] {g : RationalFeed J} (c : ClusterTransformation f g) :
    g.ε = 0 ∧ ∃ e : J ≃ I, ∀ j, coordinates coordinate c j = coordinate (e j) ∨
      coordinates coordinate c j = (coordinate (e j))⁻¹ := by
  induction c with
  | nil => exact ⟨hf, Equiv.refl I, fun j => Or.inl rfl⟩
  | mutate c k ih =>
    obtain ⟨hg, e, he⟩ := ih
    refine ⟨?_, e, fun j => ?_⟩
    · ext i j
      simp [mutation, mutationMatrix, hg]
    · by_cases hj : j = k
      · subst hj
        have hval : coordinates coordinate (mutate c j) j =
            (coordinates coordinate c j)⁻¹ := by
          change mutateX _ j (coordinates coordinate c) j = _
          simp [mutateX]
        rw [hval]
        rcases he j with h | h
        · exact Or.inr (congrArg Inv.inv h)
        · exact Or.inl (by rw [h, inv_inv])
      · have hval : coordinates coordinate (mutate c k) j = coordinates coordinate c j := by
          change mutateX _ k (coordinates coordinate c) j = _
          simp [mutateX, hj, hg]
        rw [hval]
        exact he j
  | relabel c σ h ih =>
    obtain ⟨hg, e, he⟩ := ih
    refine ⟨?_, σ.symm.trans e, fun j => he (σ.symm j)⟩
    ext i j
    have h1 := h.1 (σ.symm i) (σ.symm j)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    rw [h1, hg]
    rfl

/-- For a feed with exchange matrix `0` the regular functions of the cluster `X`-variety are
the Laurent polynomials with integer coefficients in the coordinates `X_i` of the first
torus. -/
theorem regularFunctions_eq_closure_of_ε_eq_zero {I : Type u} [Finite I] (f : RationalFeed I)
    (hf : f.ε = 0) : regularFunctions f = Subring.closure (Set.range (coordinate : I → _) ∪
      Set.range fun i : I => (coordinate i)⁻¹) := by
  have hle : regularFunctions f ≤ Subring.closure
      (Set.range (coordinates coordinate (nil : ClusterTransformation f f)) ∪
        Set.range fun j => (coordinates coordinate (nil : ClusterTransformation f f) j)⁻¹) :=
    iInf_le_of_le I (iInf_le_of_le ‹Finite I› (iInf_le_of_le f (iInf_le _ nil)))
  refine le_antisymm hle fun z hz => ?_
  simp only [regularFunctions, Subring.mem_iInf]
  intro J _ g c
  obtain ⟨-, e, he⟩ := coordinates_eq_of_ε_eq_zero hf c
  refine Subring.closure_le.2 ?_ hz
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · rcases he (e.symm i) with h | h <;> rw [Equiv.apply_symm_apply] at h
    · exact Subring.subset_closure (Or.inl ⟨_, h⟩)
    · exact Subring.subset_closure
        (Or.inr ⟨e.symm i, (congrArg Inv.inv h).trans (inv_inv _)⟩)
  · rcases he (e.symm i) with h | h <;> rw [Equiv.apply_symm_apply] at h
    · exact Subring.subset_closure (Or.inr ⟨e.symm i, congrArg Inv.inv h⟩)
    · exact Subring.subset_closure (Or.inl ⟨_, h⟩)

end Cluster.RationalFeed.clusterXVariety

namespace Cluster

open MvPolynomial AlgebraicGeometry CategoryTheory RationalFeed

/-- If the product of two polynomials with integer coefficients in one indeterminate is twice a
power of the indeterminate, one of the two is a power of the indeterminate up to sign. -/
theorem exists_eq_X_pow_of_mul_eq_two_mul_X_pow (N : ℕ) (p q : MvPolynomial (Fin 1) ℤ)
    (h : p * q = 2 * X 0 ^ N) :
    (∃ i : ℕ, p = X 0 ^ i ∨ p = -X 0 ^ i) ∨ ∃ i : ℕ, q = X 0 ^ i ∨ q = -X 0 ^ i := by
  have key : ∀ r s : MvPolynomial (Fin 1) ℤ, r * s = 1 → ∃ i : ℕ, s = X 0 ^ i ∨ s = -X 0 ^ i := by
    intro r s hrs
    have hu : IsUnit s := IsUnit.of_mul_eq_one r (by rw [mul_comm]; exact hrs)
    obtain ⟨c, hc, rfl⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    rcases Int.isUnit_iff.1 hc with rfl | rfl
    · exact ⟨0, Or.inl (by simp)⟩
    · exact ⟨0, Or.inr (by simp)⟩
  induction N generalizing p q with
  | zero =>
    rw [pow_zero, mul_one] at h
    have h2 : Prime (2 : MvPolynomial (Fin 1) ℤ) := by
      have e : (2 : MvPolynomial (Fin 1) ℤ) = C 2 := (map_ofNat C 2).symm
      rw [e]
      exact (prime_C_iff (Fin 1)).2 Int.prime_two
    have hd : (2 : MvPolynomial (Fin 1) ℤ) ∣ p * q := ⟨1, by rw [h, mul_one]⟩
    rcases h2.dvd_or_dvd hd with ⟨p', rfl⟩ | ⟨q', rfl⟩
    · refine Or.inr (key p' q (mul_left_cancel₀ h2.ne_zero ?_))
      rw [← mul_assoc, h, mul_one]
    · refine Or.inl (key q' p (mul_left_cancel₀ h2.ne_zero ?_))
      rw [mul_comm q' p, mul_left_comm, h, mul_one]
  | succ N ih =>
    have hX : Prime (X 0 : MvPolynomial (Fin 1) ℤ) := X_prime
    have hd : (X 0 : MvPolynomial (Fin 1) ℤ) ∣ p * q := ⟨2 * X 0 ^ N, by rw [h]; ring⟩
    rcases hX.dvd_or_dvd hd with ⟨p', rfl⟩ | ⟨q', rfl⟩
    · have h1 : p' * q = 2 * X 0 ^ N := mul_left_cancel₀ hX.ne_zero (by rw [← mul_assoc, h]; ring)
      rcases ih p' q h1 with ⟨i, hi⟩ | hq
      · refine Or.inl ⟨i + 1, ?_⟩
        rcases hi with rfl | rfl
        · exact Or.inl (by ring)
        · exact Or.inr (by ring)
      · exact Or.inr hq
    · have h1 : p * q' = 2 * X 0 ^ N :=
        mul_left_cancel₀ hX.ne_zero (by rw [mul_left_comm, h]; ring)
      rcases ih p q' h1 with hp | ⟨i, hi⟩
      · exact Or.inl hp
      · refine Or.inr ⟨i + 1, ?_⟩
        rcases hi with rfl | rfl
        · exact Or.inl (by ring)
        · exact Or.inr (by ring)

/-- The ring of Laurent polynomials with integer coefficients in one coordinate, in the field of
rational functions. -/
noncomputable abbrev laurentOne : Subring (FractionRing (MvPolynomial (Fin 1) ℤ)) :=
  Subring.closure (Set.range (coordinate : Fin 1 → FractionRing (MvPolynomial (Fin 1) ℤ)) ∪
    Set.range fun i : Fin 1 => (coordinate i)⁻¹)

/-- A Laurent polynomial in one coordinate that becomes a power of the coordinate up to sign
after multiplication by a power of the coordinate is invertible. -/
theorem isUnit_laurentOne_of_mul_pow (a : laurentOne) (n i : ℕ)
    (h : (a : FractionRing (MvPolynomial (Fin 1) ℤ)) * coordinate 0 ^ n = coordinate 0 ^ i ∨
      (a : FractionRing (MvPolynomial (Fin 1) ℤ)) * coordinate 0 ^ n = -coordinate 0 ^ i) :
    IsUnit a := by
  have hA : coordinate (0 : Fin 1) ≠ 0 := algebraMap_X_ne_zero 0
  have hA1 : coordinate (0 : Fin 1) ∈ laurentOne := Subring.subset_closure (Or.inl ⟨0, rfl⟩)
  have hA2 : (coordinate (0 : Fin 1))⁻¹ ∈ laurentOne := Subring.subset_closure (Or.inr ⟨0, rfl⟩)
  rcases h with h | h
  · refine IsUnit.of_mul_eq_one
      ⟨coordinate 0 ^ n * (coordinate 0)⁻¹ ^ i, mul_mem (pow_mem hA1 n) (pow_mem hA2 i)⟩
      (Subtype.ext ?_)
    rw [Subring.coe_mul, Subring.coe_one, ← mul_assoc, h, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero i hA)]
  · refine IsUnit.of_mul_eq_one
      ⟨-(coordinate 0 ^ n * (coordinate 0)⁻¹ ^ i),
        neg_mem (mul_mem (pow_mem hA1 n) (pow_mem hA2 i))⟩ (Subtype.ext ?_)
    rw [Subring.coe_mul, Subring.coe_one, mul_neg, ← mul_assoc, h, inv_pow, neg_mul, neg_neg,
      mul_inv_cancel₀ (pow_ne_zero i hA)]

/-- In the ring of Laurent polynomials with integer coefficients in one coordinate, `2` is
irreducible: one of two factors with product `2` is invertible. -/
theorem isUnit_or_isUnit_of_mul_eq_two (a b : laurentOne) (h : a * b = 2) :
    IsUnit a ∨ IsUnit b := by
  obtain ⟨n, p, hp⟩ := exists_mul_pow_eq_algebraMap_of_mem_closure a.2
  obtain ⟨m, q, hq⟩ := exists_mul_pow_eq_algebraMap_of_mem_closure b.2
  rw [Fin.prod_univ_one] at hp hq
  have hab : (a : FractionRing (MvPolynomial (Fin 1) ℤ)) * b = 2 := by
    rw [← Subring.coe_mul, h]
    rfl
  have hpq : p * q = 2 * X 0 ^ (n + m) := by
    apply IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
    rw [map_mul, ← hp, ← hq, map_mul, map_ofNat, map_pow, ← hab]
    ring
  rcases exists_eq_X_pow_of_mul_eq_two_mul_X_pow (n + m) p q hpq with ⟨i, hi⟩ | ⟨i, hi⟩
  · refine Or.inl (isUnit_laurentOne_of_mul_pow a n i ?_)
    rcases hi with rfl | rfl
    · exact Or.inl (by rw [hp, map_pow])
    · exact Or.inr (by rw [hp, map_neg, map_pow])
  · refine Or.inr (isUnit_laurentOne_of_mul_pow b m i ?_)
    rcases hi with rfl | rfl
    · exact Or.inl (by rw [hq, map_pow])
    · exact Or.inr (by rw [hq, map_neg, map_pow])

/-- On the cluster `X`-variety of a feed on one index with exchange matrix `0`, a torus of
dimension one, the regular function `2` is irreducible: one of two regular functions with
product `2` is invertible. -/
theorem isUnit_or_isUnit_of_mul_eq_two_clusterXVariety (f : RationalFeed (Fin 1)) (hf : f.ε = 0)
    (a b : Γ(clusterXVariety f, ⊤)) (h : a * b = 2) : IsUnit a ∨ IsUnit b := by
  let e : Γ(clusterXVariety f, ⊤) ≃+* laurentOne :=
    (Scheme.ΓSpecIso
        (CommRingCat.of (clusterXVariety.regularFunctions f))).commRingCatIsoToRingEquiv.trans
      (RingEquiv.subringCongr (clusterXVariety.regularFunctions_eq_closure_of_ε_eq_zero f hf))
  have h1 : e a * e b = 2 := by rw [← map_mul, h, map_ofNat]
  rcases isUnit_or_isUnit_of_mul_eq_two (e a) (e b) h1 with h2 | h2
  · exact Or.inl ((MulEquiv.isUnit_map e).1 h2)
  · exact Or.inr ((MulEquiv.isUnit_map e).1 h2)

end Cluster
