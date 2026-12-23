import Canon.Algebra.Polynomial.Content
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.LinearCombination

noncomputable section

open Polynomial

namespace PolynomialContentSanity

/-- The coefficientwise extension `ρ[X]` of a ring homomorphism `ρ : R → S` sends the constant
`a` to the constant `ρ(a)` and the indeterminate `X` to `X`.
Catalogue: nt-con-polynomial-ring-functor-applied-to-a-ring-homomorphism. -/
theorem mapRingHom_C_X {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (a : R) :
    mapRingHom ρ (C a) = C (ρ a) ∧ mapRingHom ρ (X : R[X]) = X :=
  ⟨by rw [coe_mapRingHom, map_C], by rw [coe_mapRingHom, map_X]⟩

/-- Degenerate case: the coefficientwise extension of the identity of `R` is the identity of
`R[X]`.
Catalogue: nt-con-polynomial-ring-functor-applied-to-a-ring-homomorphism. -/
theorem mapRingHom_id {R : Type*} [CommRing R] : mapRingHom (RingHom.id R) = RingHom.id R[X] :=
  RingHom.ext fun _ => map_id

/-- `ρ[X]` acts coefficientwise: the `n`-th coefficient of `ρ[X](f)` is `ρ` of the `n`-th
coefficient of `f`, i.e. `Σ aᵢ Xⁱ ↦ Σ ρ(aᵢ) Xⁱ`.
Catalogue: nt-con-polynomial-ring-functor-applied-to-a-ring-homomorphism. -/
theorem coeff_mapRingHom {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (f : R[X])
    (n : ℕ) : (mapRingHom ρ f).coeff n = ρ (f.coeff n) := by
  rw [coe_mapRingHom, coeff_map]

private lemma two_mul_shoup :
    (C 4 * X ^ 2 + C 6 * X + C 20 : ℤ[X]) = C 2 * (C 2 * X ^ 2 + C 3 * X + C 10) := by
  simp only [mul_add, ← mul_assoc, ← C_mul]
  norm_num

private lemma isPrimitive_shoup : (C 2 * X ^ 2 + C 3 * X + C 10 : ℤ[X]).IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h1 := hr 1
  have h2 := hr 2
  simp only [eq_intCast, Int.cast_ofNat, coeff_add, coeff_ofNat_mul, coeff_X_pow,
    OfNat.one_ne_ofNat, ↓reduceIte, mul_zero, coeff_X, mul_one, zero_add, coeff_ofNat_succ,
    add_zero] at h1 h2
  have h := dvd_sub h1 h2
  norm_num at h
  exact isUnit_of_dvd_one h

/-- Shoup's Example 16.25: `4X² + 6X + 20 ∈ ℤ[X]` is not primitive and has content `2`, and
`2X² + 3X + 10` is primitive.
Catalogue: nt-def-primitive-polynomial-2. -/
theorem isPrimitive_test :
    ¬ (C 4 * X ^ 2 + C 6 * X + C 20 : ℤ[X]).IsPrimitive ∧
      (C 2 * X ^ 2 + C 3 * X + C 10 : ℤ[X]).IsPrimitive ∧
      (C 4 * X ^ 2 + C 6 * X + C 20 : ℤ[X]).content = 2 := by
  refine ⟨fun hp => ?_, isPrimitive_shoup, ?_⟩
  · have h := hp 2 ⟨_, two_mul_shoup⟩
    rw [Int.isUnit_iff] at h
    omega
  · rw [two_mul_shoup, content_C_mul, isPrimitive_shoup.content_eq_one, mul_one]
    exact Int.normalize_of_nonneg (by norm_num)

/-- Degenerate case: over a nontrivial ring the zero polynomial is not primitive (`C 0 ∣ 0` and
`0` is not a unit), so Shoup's clause `f ≠ 0` is automatic.
Catalogue: nt-def-primitive-polynomial-2. -/
theorem not_isPrimitive_zero {D : Type*} [CommRing D] [Nontrivial D] :
    ¬ (0 : D[X]).IsPrimitive :=
  fun h => not_isUnit_zero (h 0 (dvd_zero _))

/-- Agreement with Shoup's wording over an integral domain `D`: `f` is primitive iff `f ≠ 0` and
the only elements of `D` dividing `f` are units.
Catalogue: nt-def-primitive-polynomial-2. -/
theorem isPrimitive_iff_shoup {D : Type*} [CommRing D] [IsDomain D] (f : D[X]) :
    f.IsPrimitive ↔ f ≠ 0 ∧ ∀ r, C r ∣ f → IsUnit r :=
  ⟨fun h => ⟨h.ne_zero, h⟩, fun h => h.2⟩

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- Two solutions of `g z ≡ h (mod f)` of degree `< deg f` agree when `gcd(g, f) = 1`. -/
private lemma eq_of_dvd_of_degree_lt {g h f z w : F[X]} (hgf : IsCoprime g f)
    (hz : f ∣ g * z - h) (hw : f ∣ g * w - h) (hzd : z.degree < f.degree)
    (hwd : w.degree < f.degree) : z = w := by
  have h1 : f ∣ g * (z - w) := by
    have := dvd_sub hz hw
    rwa [show g * z - h - (g * w - h) = g * (z - w) by ring] at this
  have h2 := hgf.symm.dvd_of_dvd_mul_left h1
  exact sub_eq_zero.mp
    (eq_zero_of_dvd_of_degree_lt h2 ((degree_sub_le z w).trans_lt (max_lt hzd hwd)))

/-- If `s = h / g` with `g ≠ 0`, `f ≠ 0` and `gcd(g, f) = 1`, then `g · (s mod f) ≡ h (mod f)`
and `deg (s mod f) < deg f`, for any representation `(h, g)` of `s`.
Catalogue: nt-not-s-mod-f-for-a-rational-function-s. -/
theorem modPoly_spec {g h f : F[X]} (hg : g ≠ 0) (hf : f ≠ 0) (hgf : IsCoprime g f) :
    f ∣ g * RatFunc.modPoly (algebraMap F[X] (RatFunc F) h / algebraMap F[X] (RatFunc F) g) f - h ∧
      (RatFunc.modPoly (algebraMap F[X] (RatFunc F) h / algebraMap F[X] (RatFunc F) g) f).degree
        < f.degree := by
  set s := algebraMap F[X] (RatFunc F) h / algebraMap F[X] (RatFunc F) g
  refine ⟨?_, by rw [RatFunc.modPoly]; exact degree_mod_lt _ hf⟩
  obtain ⟨e, he⟩ : s.denom ∣ g := RatFunc.denom_div_dvd h g
  set d := s.denom
  set n := s.num
  have hd0 : d ≠ 0 := RatFunc.denom_ne_zero s
  have hcross : n * g = h * d := by
    apply RatFunc.algebraMap_injective F
    have key := RatFunc.num_div_denom s
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hd0) (RatFunc.algebraMap_ne_zero hg)] at key
    rw [map_mul, map_mul, key]
  have hh : h = n * e := by
    apply mul_right_cancel₀ hd0
    rw [← hcross, he]
    ring
  have hcop : IsCoprime d f := by
    rw [he] at hgf
    exact hgf.of_mul_left_left
  have hG := EuclideanDomain.gcd_eq_gcd_ab d f
  have hu : IsUnit (EuclideanDomain.gcd d f) :=
    hcop.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left d f) (EuclideanDomain.gcd_dvd_right d f)
  obtain ⟨c, hc, hcG⟩ := Polynomial.isUnit_iff.mp hu
  have hcc : C c * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc.ne_zero, C_1]
  have hm := EuclideanDomain.mod_add_div (n * EuclideanDomain.gcdA d f * C c⁻¹) f
  have hmod : s.modPoly f = (n * EuclideanDomain.gcdA d f * C c⁻¹) % f := by
    rw [RatFunc.modPoly, ← hcG, leadingCoeff_C]
  have hk : d * s.modPoly f - n = f * (-(n * EuclideanDomain.gcdB d f * C c⁻¹) -
      d * ((n * EuclideanDomain.gcdA d f * C c⁻¹) / f)) := by
    rw [hmod]
    linear_combination d * hm - (n * C c⁻¹) * hG - (n * C c⁻¹) * hcG + n * hcc
  exact ⟨e * (-(n * EuclideanDomain.gcdB d f * C c⁻¹) -
      d * ((n * EuclideanDomain.gcdA d f * C c⁻¹) / f)),
    by linear_combination e * hk + s.modPoly f * he - hh⟩

/-- On a polynomial `p`, `s mod f` is the polynomial remainder `p % f`, for every `f` (for
`f = 0` it is `p`).
Catalogue: nt-not-s-mod-f-for-a-rational-function-s. -/
theorem modPoly_algebraMap (p f : F[X]) :
    RatFunc.modPoly (algebraMap F[X] (RatFunc F) p) f = p % f := by
  have hA : EuclideanDomain.gcdA (1 : F[X]) f = 1 := by
    rw [EuclideanDomain.gcdA, EuclideanDomain.xgcd, EuclideanDomain.xgcdAux_rec one_ne_zero,
      EuclideanDomain.mod_one, EuclideanDomain.xgcd_zero_left]
  rw [RatFunc.modPoly, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, hA,
    EuclideanDomain.gcd_one_left, leadingCoeff_one, inv_one, C_1, mul_one, mul_one]

/-- Over `ℚ`, `X⁻¹ mod (X + 2) = −1/2`: `X · (−1/2) ≡ 1 (mod X + 2)`. Here the Euclidean
gcd of `X` and `X + 2` is the constant `2`, so the Bézout coefficient must be normalised.
Catalogue: nt-not-s-mod-f-for-a-rational-function-s. -/
theorem modPoly_X_inv : RatFunc.modPoly (RatFunc.X⁻¹ : RatFunc ℚ) (X + C 2) = -C (1 / 2) := by
  have hX : (RatFunc.X⁻¹ : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) 1 / algebraMap ℚ[X] (RatFunc ℚ) X := by
    rw [map_one, RatFunc.algebraMap_X, one_div]
  have hf : (X + C 2 : ℚ[X]) ≠ 0 := X_add_C_ne_zero 2
  have half : C (1 / 2 : ℚ) * C 2 = 1 := by rw [← C_mul]; norm_num
  have hcop : IsCoprime (X : ℚ[X]) (X + C 2) := ⟨-C (1 / 2), C (1 / 2), by linear_combination half⟩
  have spec := modPoly_spec (h := (1 : ℚ[X])) X_ne_zero hf hcop
  rw [← hX] at spec
  refine eq_of_dvd_of_degree_lt hcop spec.1 ⟨-C (1 / 2), by linear_combination half⟩ spec.2 ?_
  rw [degree_neg, degree_C (by norm_num), degree_X_add_C]
  exact WithBot.coe_lt_coe.mpr zero_lt_one

end PolynomialContentSanity
