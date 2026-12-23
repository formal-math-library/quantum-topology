import Canon.Lemmas.ComplementaryLemmas.FermatCubic.Descent
import Canon.Lemmas.FurtherNotions.EllipticCurve.Integral

/-!
# The elliptic curve `x³ + y³ + z³ = 0` over regular local rings of dimension two

The Fermat cubic has the Weierstrass equation `Y² Z - 9 Y Z² = X³ - 27 Z³`, by the linear change of
coordinates `(x, y, z) = (9 Z - Y, Y, -3 X)`. Its points with values in the field of fractions of a
regular local ring of dimension at most two have values in the ring.

## Main definitions

* `ComplementaryLemmas.fermatCubic`: the Weierstrass equation of the Fermat cubic.

## Main results

* `ComplementaryLemmas.exists_extension_fermatCubic`.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry IsLocalRing
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective
open FurtherNotions.WeierstrassScheme

universe u

noncomputable section

namespace ComplementaryLemmas

/-- The Weierstrass equation `Y² Z - 9 Y Z² = X³ - 27 Z³` of the Fermat cubic. -/
def fermatCubic (R : Type*) [CommRing R] : Projective R := ⟨0, 0, -9, 0, -27⟩

theorem fermatCubic_discriminant (R : Type*) [CommRing R] : (fermatCubic R).Δ = -(3 : R) ^ 9 := by
  simp only [fermatCubic, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- The Fermat cubic is an elliptic curve if `3` is invertible. -/
theorem isElliptic_fermatCubic {R : Type*} [CommRing R] (h3 : IsUnit (3 : R)) :
    (fermatCubic R).IsElliptic :=
  ⟨by rw [fermatCubic_discriminant]; exact (h3.pow 9).neg⟩

/-- Finitely many elements of the field of fractions of a factorial ring, not all zero, can be
rescaled to elements of the ring without common factor. -/
theorem exists_coprime_multiple (O : Type*) {K : Type*} [CommRing O] [IsDomain O]
    [UniqueFactorizationMonoid O] [Field K] [Algebra O K] [IsFractionRing O K] {ι : Type*}
    [Finite ι] (P : ι → K) (hP : P ≠ 0) :
    ∃ (c : K) (Q : ι → O), c ≠ 0 ∧ (∀ d, (∀ i, d ∣ Q i) → IsUnit d) ∧
      c • P = algebraMap O K ∘ Q := by
  classical
  cases nonempty_fintype ι
  let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := O)
  let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid O
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) P
  choose F hF using hb
  have hb0 : algebraMap O K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.univ_nonempty_iff, not_nonempty_iff] at h
    exact hP (Subsingleton.elim _ _)
  obtain ⟨Q, hQ, hQ1⟩ := Finset.extract_gcd F hne
  let g := Finset.univ.gcd F
  have hg : g ≠ 0 := by
    intro h
    refine hP (funext fun i => ?_)
    have h1 : F i = 0 := by
      rw [hQ i (Finset.mem_univ i)]
      exact (congrArg (· * Q i) h).trans (zero_mul _)
    have h2 := hF i
    rw [h1, map_zero, Algebra.smul_def] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left hb0
  have hgK : algebraMap O K g ≠ 0 := by
    simpa using hg
  refine ⟨(algebraMap O K g)⁻¹ * algebraMap O K b, Q, mul_ne_zero (inv_ne_zero hgK) hb0,
    fun d hd => ?_, funext fun i => ?_⟩
  · exact isUnit_of_dvd_one (hQ1 ▸ Finset.dvd_gcd fun i _ => hd i)
  · rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Algebra.smul_def, ← hF, hQ i (Finset.mem_univ i),
      map_mul, ← mul_assoc, inv_mul_cancel₀ hgK, one_mul]
    rfl

section

variable {R O : Type*} [CommRing R] [CommRing O] [Algebra R O] {Q : Fin 3 → O}

/-- The linear change of coordinates from the Weierstrass equation to the equation
`x³ + y³ + z³ = 0`. -/
theorem cubic_of_equation (hQ : ((fermatCubic R)⁄O).Equation Q) :
    (9 * Q 2 - Q 1) ^ 3 + Q 1 ^ 3 + (-(3 * Q 0)) ^ 3 = 0 := by
  have hQ' := (equation_algebra_iff _ _).1 hQ
  simp only [fermatCubic, map_zero, map_neg, map_ofNat] at hQ'
  linear_combination 27 * hQ'

/-- A common factor of the new coordinates divides the old ones. -/
theorem dvd_coord (h3 : IsUnit (3 : O)) {d : O} (h0 : d ∣ 9 * Q 2 - Q 1) (h1 : d ∣ Q 1)
    (h2 : d ∣ -(3 * Q 0)) : ∀ i, d ∣ Q i
  | 0 => h3.dvd_mul_left.1 (dvd_neg.1 h2)
  | 1 => h1
  | 2 => by
    have h9 : IsUnit (9 : O) := by
      rw [show (9 : O) = 3 ^ 2 by norm_num]
      exact h3.pow 2
    exact h9.dvd_mul_left.1 ((dvd_sub_left h1).1 h0)

end

section

variable {R : Type u} [CommRing R] {O K : Type u} [CommRing O] [IsRegularLocalRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] [Algebra R O] [Algebra R K] [IsScalarTower R O K]

/-- A solution without common factor of the equation of the Fermat cubic in a regular local ring of
dimension at most two has an invertible coordinate. -/
theorem exists_isUnit_of_fermatCubic (h3 : IsUnit (3 : R)) (hdim : ringKrullDim O ≤ 2)
    {Q : Fin 3 → O} (hQ : ((fermatCubic R)⁄O).Equation Q) (hd : ∀ d, (∀ i, d ∣ Q i) → IsUnit d) :
    ∃ j, IsUnit (Q j) := by
  have h3' : IsUnit (3 : O) := map_ofNat (algebraMap R O) 3 ▸ h3.map (algebraMap R O)
  rcases isUnit_or_of_cubic O h3' hdim (cubic_of_equation hQ)
    fun d h0 h1 h2 => hd d (dvd_coord h3' h0 h1 h2) with h | h | h
  · by_contra! hcon
    refine (mem_maximalIdeal _).1 (sub_mem (Ideal.mul_mem_left _ 9 ?_) ?_) h
    exacts [(mem_maximalIdeal _).2 (hcon 2), (mem_maximalIdeal _).2 (hcon 1)]
  · exact ⟨1, h⟩
  · exact ⟨0, isUnit_of_mul_isUnit_right (by simpa using h.neg)⟩

/-- **Points of the Fermat cubic with values in the field of fractions** of a regular local ring of
dimension at most two have values in the ring. -/
theorem exists_extension_fermatCubic (h3 : IsUnit (3 : R)) (hdim : ringKrullDim O ≤ 2)
    (p : Spec (.of K) ⟶ scheme (fermatCubic R))
    (hp : p ≫ structureMap (fermatCubic R) = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    ∃ l : Spec (.of O) ⟶ scheme (fermatCubic R),
      Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ l = p ∧
      l ≫ structureMap (fermatCubic R) = Spec.map (CommRingCat.ofHom (algebraMap R O)) := by
  have : IsRegularRing O := IsRegularLocalRing.isRegularRing O
  have : IsDomain O := IsRegularLocalRing.isDomain O
  have : UniqueFactorizationMonoid O := IsRegularLocalRing.uniqueFactorizationMonoid O
  obtain ⟨i, P, hi, hP⟩ := exists_hasCoord_of_isLocalRing hp
  have h0 : P ≠ 0 := fun h => zero_ne_one ((congrFun h i.succ).symm.trans hi)
  obtain ⟨c, Q, hc, hd, hQ⟩ := exists_coprime_multiple O P h0
  have hcP := hP.smul hc.isUnit
  rw [hQ] at hcP
  have hQe : ((fermatCubic R)⁄O).Equation Q :=
    (Projective.baseChange_equation (f := IsScalarTower.toAlgHom R O K) (fermatCubic R)
      (FaithfulSMul.algebraMap_injective O K) Q).1 hcP.equation
  obtain ⟨j, hj⟩ := exists_isUnit_of_fermatCubic h3 hdim hQe hd
  obtain ⟨i, hi⟩ := exists_isUnit_of_equation hQe hj
  obtain ⟨l, hl⟩ := exists_hasCoord hQe hi
  exact ⟨l, (hl.map (IsScalarTower.toAlgHom R O K)).unique hcP, hl.comp_structureMap⟩

end

end ComplementaryLemmas
