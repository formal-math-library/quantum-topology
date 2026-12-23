import Canon.Lemmas.ComplementaryLemmas.FermatCubic.Extension
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.NumberTheory.FLT.Polynomial

/-!
# There is no rational curve on the Fermat cubic

Over a field in which `3` is invertible, every morphism from a nonempty open subset of the affine
line to the elliptic curve `x³ + y³ + z³ = 0` is constant. By Fermat's last theorem for polynomials,
the points of the curve with coordinates in the field of rational functions are constant.

## Main results

* `ComplementaryLemmas.exists_eq_comp_fermatCubic`: such a morphism factors through the base field.
* `ComplementaryLemmas.subsingleton_range_fermatCubic`: its image has at most one point.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective
open FurtherNotions.WeierstrassScheme

universe u

noncomputable section

namespace ComplementaryLemmas

section Polynomial

variable {k : Type*} [Field k]

theorem isUnit_of_add_cube_eq_zero {x y z : Polynomial k} (hx : x = 0) (h : y ^ 3 + z ^ 3 = 0)
    (hd : ∀ d, d ∣ x → d ∣ y → d ∣ z → IsUnit d) : IsUnit y ∧ IsUnit z := by
  subst hx
  have h1 : y ∣ z := (IsIntegrallyClosed.pow_dvd_pow_iff three_ne_zero).1
    ⟨-1, by linear_combination h⟩
  have h2 : z ∣ y := (IsIntegrallyClosed.pow_dvd_pow_iff three_ne_zero).1
    ⟨-1, by linear_combination h⟩
  exact ⟨hd y (dvd_zero y) dvd_rfl h1, hd z (dvd_zero z) h2 dvd_rfl⟩

/-- Polynomials in one variable without common factor that satisfy the equation of the Fermat cubic
are constant. -/
theorem natDegree_eq_zero_of_cubic (h3 : (3 : k) ≠ 0) {x y z : Polynomial k}
    (h : x ^ 3 + y ^ 3 + z ^ 3 = 0) (hd : ∀ d, d ∣ x → d ∣ y → d ∣ z → IsUnit d) :
    x.natDegree = 0 ∧ y.natDegree = 0 ∧ z.natDegree = 0 := by
  by_cases hx : x = 0
  · obtain ⟨h1, h2⟩ := isUnit_of_add_cube_eq_zero hx (by simpa [hx] using h) hd
    exact ⟨by simp [hx], Polynomial.natDegree_eq_zero_of_isUnit h1,
      Polynomial.natDegree_eq_zero_of_isUnit h2⟩
  by_cases hy : y = 0
  · obtain ⟨h1, h2⟩ := isUnit_of_add_cube_eq_zero hy (y := x) (z := z) (by simpa [hy] using h)
      fun d h0 h1 h2 => hd d h1 h0 h2
    exact ⟨Polynomial.natDegree_eq_zero_of_isUnit h1, by simp [hy],
      Polynomial.natDegree_eq_zero_of_isUnit h2⟩
  by_cases hz : z = 0
  · obtain ⟨h1, h2⟩ := isUnit_of_add_cube_eq_zero hz (y := x) (z := y) (by simpa [hz] using h)
      fun d h0 h1 h2 => hd d h1 h2 h0
    exact ⟨Polynomial.natDegree_eq_zero_of_isUnit h1, Polynomial.natDegree_eq_zero_of_isUnit h2,
      by simp [hz]⟩
  have hcop : IsCoprime x y := IsRelPrime.isCoprime fun d h0 h1 => hd d h0 h1 <|
    (IsIntegrallyClosed.pow_dvd_pow_iff three_ne_zero).1 <| by
      rw [show z ^ 3 = -(x ^ 3 + y ^ 3) by linear_combination h, dvd_neg]
      exact dvd_add (pow_dvd_pow_of_dvd h0 3) (pow_dvd_pow_of_dvd h1 3)
  have := Polynomial.flt (le_refl 3) (mod_cast h3) hx hy (neg_ne_zero.2 hz) hcop
    (by linear_combination h)
  rwa [Polynomial.natDegree_neg] at this

end Polynomial

variable {k : Type u} [Field k]

/-- The points of the Fermat cubic with coordinates in the field of rational functions in one
variable are constant. -/
theorem exists_eq_comp_of_fractionRing (h3 : (3 : k) ≠ 0) {A K : Type u} [CommRing A] [Algebra k A]
    (e : A ≃ₐ[k] Polynomial k) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K]
    [IsScalarTower k A K] (p : Spec (.of K) ⟶ scheme (fermatCubic k))
    (hp : p ≫ structureMap (fermatCubic k) = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    ∃ l : Spec (.of k) ⟶ scheme (fermatCubic k),
      l ≫ structureMap (fermatCubic k) = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ l = p := by
  have : IsDomain A := e.toMulEquiv.isDomain
  have : UniqueFactorizationMonoid A := e.toMulEquiv.symm.uniqueFactorizationMonoid inferInstance
  obtain ⟨i, P, hi, hP⟩ := exists_hasCoord_of_isLocalRing hp
  have h0 : P ≠ 0 := fun h => zero_ne_one ((congrFun h i.succ).symm.trans hi)
  obtain ⟨c, Q, hc, hd, hQ⟩ := exists_coprime_multiple A P h0
  have hcP := hP.smul hc.isUnit
  rw [hQ] at hcP
  have hQe : ((fermatCubic k)⁄A).Equation Q :=
    (Projective.baseChange_equation (f := IsScalarTower.toAlgHom k A K) (fermatCubic k)
      (FaithfulSMul.algebraMap_injective A K) Q).1 hcP.equation
  have h3A : IsUnit (3 : A) := map_ofNat (algebraMap k A) 3 ▸ h3.isUnit.map (algebraMap k A)
  have hcub := congrArg e (cubic_of_equation hQe)
  simp only [map_add, map_pow, map_zero] at hcub
  obtain ⟨h1, h2, h3'⟩ := natDegree_eq_zero_of_cubic h3 hcub fun d h0 h1 h2 => by
    obtain ⟨d, rfl⟩ := e.surjective d
    rw [map_dvd_iff] at h0 h1 h2
    exact (hd d (dvd_coord h3A h0 h1 h2)).map e
  have key (x : A) (hx : (e x).natDegree = 0) : ∃ a : k, algebraMap k A a = x := by
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.1 hx
    exact ⟨a, e.injective (by rw [← ha, e.commutes]; rfl)⟩
  obtain ⟨a, ha⟩ := key _ h1
  obtain ⟨b, hb⟩ := key _ h2
  obtain ⟨d, hd'⟩ := key _ h3'
  have h3k : (3 : k) * 3⁻¹ = 1 := mul_inv_cancel₀ h3
  have h3a : (3 : A) * algebraMap k A 3⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap k A) 3, ← map_mul, h3k, map_one]
  have hq : Q = algebraMap k A ∘ ![-(3⁻¹ * d), b, 3⁻¹ * 3⁻¹ * (a + b)] := by
    funext i
    match i with
    | 0 =>
      simp only [Function.comp_apply, Matrix.cons_val_zero, map_neg, map_mul, hd']
      linear_combination -Q 0 * h3a
    | 1 => exact hb.symm
    | 2 =>
      simp only [Function.comp_apply, Matrix.cons_val, map_mul, map_add, ha, hb]
      linear_combination -Q 2 * (3 * algebraMap k A 3⁻¹ + 1) * h3a
  have hqe : ((fermatCubic k)⁄k).Equation ![-(3⁻¹ * d), b, 3⁻¹ * 3⁻¹ * (a + b)] :=
    (Projective.baseChange_equation (f := Algebra.ofId k A) (fermatCubic k)
      (FaithfulSMul.algebraMap_injective k A) _).1 (hq ▸ hQe)
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (![-(3⁻¹ * d), b, 3⁻¹ * 3⁻¹ * (a + b)] j) := by
    by_contra! h
    refine not_isUnit_zero (hd 0 fun i => ?_)
    rw [hq, Function.comp_apply, not_not.1 fun h' => h i (Ne.isUnit h'), map_zero]
  obtain ⟨i, hi⟩ := exists_isUnit_of_equation hqe hj
  obtain ⟨l, hl⟩ := exists_hasCoord hqe hi
  refine ⟨l, by simpa using hl.comp_structureMap, ?_⟩
  refine (hl.map (Algebra.ofId k K)).unique ?_
  rw [hq, ← Function.comp_assoc, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq] at hcP
  exact hcP

/-- The Fermat cubic has the two rational points `(0 : 1 : 0)` and `(3 : 0 : 1)`. -/
theorem nontrivial_fermatCubic : Nontrivial (scheme (fermatCubic k)) := by
  obtain ⟨p, hp⟩ := exists_hasCoord (W := fermatCubic k) (B := k) (P := ![0, 1, 0]) (i := 0)
    ((equation_algebra_iff _ _).2 (by simp)) isUnit_one
  obtain ⟨q, hq⟩ := exists_hasCoord (W := fermatCubic k) (B := k) (P := ![3, 0, 1]) (i := 1)
    ((equation_algebra_iff _ _).2 (by simp [fermatCubic]; norm_num)) isUnit_one
  let x : Spec (.of k) := Classical.arbitrary _
  refine ⟨p x, q x, fun h => ?_⟩
  have h1 := (mem_range_chart_iff hq x (i := 1)).2 (by simp)
  rw [← h, mem_range_chart_iff hp x] at h1
  exact h1 (by simp)

/-- **There is no rational curve on the Fermat cubic.** A morphism over a field in which `3` is
invertible from a nonempty open subset of the affine line to the Fermat cubic factors through a
rational point. -/
theorem exists_eq_comp_fermatCubic (h3 : (3 : k) ≠ 0)
    (O : (𝔸(ULift.{u} (Fin 1); Spec (.of k))).Opens) [Nonempty O]
    (h : O.toScheme ⟶ scheme (fermatCubic k))
    (hh : h ≫ structureMap (fermatCubic k) = O.ι ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ _) :
    ∃ l : Spec (.of k) ⟶ scheme (fermatCubic k), l ≫ structureMap (fermatCubic k) = 𝟙 _ ∧
      h = (O.ι ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ _) ≫ l := by
  let A := MvPolynomial (ULift.{u} (Fin 1)) k
  let K := FractionRing A
  let j : Spec (.of K) ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) :=
    Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ (AffineSpace.SpecIso _ (.of k)).inv
  have hjk : j ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ _ =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hdom : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A K))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap A K)).2 (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective A K)]
      exact bot_le)⟩
  have hj : IsDominant j := inferInstance
  have hrange : Set.range j ⊆ Set.range O.ι := by
    obtain ⟨y, hy, x, rfl⟩ := hj.denseRange.inter_open_nonempty O O.2
      (Set.nonempty_coe_sort.1 ‹_›)
    rintro _ ⟨x', rfl⟩
    rw [Subsingleton.elim x' x, Scheme.Opens.range_ι]
    exact hy
  let i := IsOpenImmersion.lift O.ι j hrange
  have hi : i ≫ O.ι = j := IsOpenImmersion.lift_fac _ _ _
  have : IsDominant (i ≫ O.ι) := hi ▸ hj
  have : IsDominant i := IsDominant.of_comp_of_isOpenImmersion i O.ι
  obtain ⟨l, hl1, hl2⟩ := exists_eq_comp_of_fractionRing (A := A) (K := K) h3
    (MvPolynomial.uniqueAlgEquiv k _) (i ≫ h)
    (by rw [Category.assoc, hh, ← Category.assoc, hi, hjk])
  refine ⟨l, hl1, ext_of_isDominant_of_isSeparated (structureMap (fermatCubic k)) ?_ i ?_⟩
  · rw [Category.assoc, hl1, Category.comp_id, hh]
  · rw [← hl2, ← hjk, ← hi]
    simp only [Category.assoc]

/-- A morphism over a field in which `3` is invertible from an open subset of the affine line to the
Fermat cubic has at most one point in its image. -/
theorem subsingleton_range_fermatCubic (h3 : (3 : k) ≠ 0)
    (O : (𝔸(ULift.{u} (Fin 1); Spec (.of k))).Opens) (h : O.toScheme ⟶ scheme (fermatCubic k))
    (hh : h ≫ structureMap (fermatCubic k) = O.ι ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ _) :
    (Set.range h).Subsingleton := by
  cases isEmpty_or_nonempty O
  · rintro _ ⟨x, -⟩
    exact isEmptyElim x
  · obtain ⟨l, -, hl⟩ := exists_eq_comp_fermatCubic h3 O h hh
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hl, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact congrArg l (Subsingleton.elim _ _)

end ComplementaryLemmas
