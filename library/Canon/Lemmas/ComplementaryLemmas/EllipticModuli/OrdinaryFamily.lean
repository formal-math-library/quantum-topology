import Canon.Lemmas.ComplementaryLemmas.EllipticModuli.LocalizedFamily
import Canon.Lemmas.ComplementaryLemmas.EllipticModuli.Ordinary

/-!
# Families of elliptic curves at the prime two

An elliptic curve in Weierstrass form has ordinary members in characteristic two if and only if the
coefficient `a₁` is not zero there.  So the family `y² + 3bxy + y = x³`, which is étale over the
moduli stack, is ordinary where `b` is invertible, and its member with `b = 0` is supersingular.

## Main results

* `ComplementaryLemmas.EllipticModuli.isOrdinary_two_iff_of_hom`: the criterion for members of a family.
* `ComplementaryLemmas.EllipticModuli.exists_ordinary_family`,
  `ComplementaryLemmas.EllipticModuli.exists_supersingular_family`: the families over `ℤ_(2)`-algebras.
-/

universe u

open CategoryTheory hiding Projective
open AlgebraicGeometry AlgebraicGeometry.EllipticCurve
open FurtherNotions.WeierstrassScheme
open WeierstrassCurve (Projective)
open WeierstrassCurve.Projective

namespace ComplementaryLemmas.EllipticModuli

variable {R : Type u} [CommRing R] {W : Projective R} [W.IsElliptic]

/-- A curve that maps to an elliptic curve in Weierstrass form is given by the same equation. -/
theorem nonempty_iso_of_hom {Y : Total.{u}} (f : Y ⟶ total W) :
    letI : Algebra R Y.R := f.ring.hom.toAlgebra
    Nonempty (Y.E.obj ≅ Under.mk (zeroSection (W⁄Y.R))) := by
  let : Algebra R Y.R := f.ring.hom.toAlgebra
  obtain ⟨k, ⟨hk, -⟩, -⟩ := Total.existsUnique_hom (totalBaseChange W Y.R) f (𝟙 Y.R)
    (Category.comp_id _)
  have : IsIso k.ring := hk ▸ inferInstanceAs (IsIso (𝟙 Y.R))
  have h₁ : Spec.map k.ring = 𝟙 (Spec Y.R) := (congrArg Spec.map hk).trans (Spec.map_id _)
  let m : Y.E.obj.right.left ⟶ (curve (W⁄Y.R)).left := k.map
  have : IsIso m := k.isPullback.isIso_fst_of_isIso
  let i : Y.E.obj.right ≅ curve (W⁄Y.R) := Over.isoMk (asIso m)
    (k.isPullback.w.trans ((congrArg _ h₁).trans (Category.comp_id _)))
  have hi : Y.E.obj.hom.left ≫ m = (zeroSection (W⁄Y.R)).left :=
    k.zero_comp.trans ((congrArg (· ≫ _) h₁).trans (Category.id_comp _))
  exact ⟨Under.isoMk i (Over.OverMorphism.ext hi)⟩

/-- A member in characteristic two of an elliptic curve in Weierstrass form is ordinary if and only
if the coefficient `a₁` is not zero in it. -/
theorem isOrdinary_two_iff_of_hom {Y : Total.{u}} (f : Y ⟶ total W) (hY : IsField Y.R)
    (h2 : CharP Y.R 2) : Y.E.IsOrdinary 2 ↔ f.ring.hom W.a₁ ≠ 0 := by
  let : Algebra R Y.R := f.ring.hom.toAlgebra
  obtain ⟨e⟩ := nonempty_iso_of_hom f
  have hW : (W⁄Y.R).IsElliptic := inferInstance
  exact @isOrdinary_two_iff Y.R hY.toField (W⁄Y.R) hW Y.E e h2

open FurtherNotions.WeierstrassScheme.Deuring

/-- **A family of ordinary elliptic curves that is étale over the moduli stack.**  Let `A` be the
localization of the integers at the prime two.  The pullback of the family `y² + 3bxy + y = x³` to
`A[b][1 / b(b³ - 1)]` is an elliptic curve over a finitely presented algebra over `A` that extends
uniquely to square-zero extensions.  In its ring `2` is neither nilpotent nor invertible, and its
members in characteristic two are ordinary. -/
theorem exists_ordinary_family (A : Type) [CommRing A] [(Ideal.span {((2 : ℕ) : ℤ)}).IsPrime]
    [IsLocalization.AtPrime A (Ideal.span {((2 : ℕ) : ℤ)})] :
    ∃ (Y : Total.{0}) (_ : Algebra A Y.R), Algebra.FinitePresentation A Y.R ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → IsUnit (ℓ : Y.R)) ∧ ¬ IsNilpotent ((2 : ℕ) : Y.R) ∧
      ¬ IsUnit ((2 : ℕ) : Y.R) ∧
      (∀ ⦃C B : Total.{0}⦄ (q : B ⟶ C), Function.Surjective q.ring.hom →
        RingHom.ker q.ring.hom ^ 2 = ⊥ → ∀ g : B ⟶ Y, ∃! h : C ⟶ Y, q ≫ h = g) ∧
      ∀ (Z : Total.{0}) (_ : Z ⟶ Y), IsField Z.R → CharP Z.R 2 → Z.E.IsOrdinary 2 := by
  let P' := Localization.Away parameter
  obtain ⟨E, f, hf⟩ := Total.exists_baseChange (total family)
    (CommRingCat.ofHom (algebraMap ParameterRing P'))
  have hE : IsEtaleClassified (⟨.of P', E⟩ : Total.{0}) :=
    isEtaleClassified_family.of_etale f (by
      rw [hf]
      exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway parameter))
  have key (K : Type) [Field K] (b : K) (hb : 3 * b * (b ^ 3 - 1) ≠ 0) : Nonempty (P' →+* K) := by
    obtain ⟨φ, hφ⟩ := exists_parameter_eq b (IsUnit.mk0 _ fun h => hb (by linear_combination b * h))
    exact ⟨IsLocalization.Away.lift (g := φ) parameter
      (hφ ▸ IsUnit.mk0 _ fun h => hb (by rw [h]; ring))⟩
  let K := FractionRing (Polynomial (ZMod 2))
  have hX : algebraMap (Polynomial (ZMod 2)) K (.X * (.X ^ 3 - .C 1)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod 2)) K)).2
      (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_pow_sub_C_ne_zero three_pos 1))
  have h3 : (3 : K) = 1 := by linear_combination (CharTwo.two_eq_zero : (2 : K) = 0)
  obtain ⟨Y, g, _, h₁, h₂, h₃, h₄, h₅⟩ := exists_atPrime hE (p := 2) A
  obtain ⟨φ⟩ := h₃ (key ℚ 2 (by norm_num))
  obtain ⟨ψ⟩ := h₄ K (key K (algebraMap (Polynomial (ZMod 2)) K .X) (by simpa [h3] using hX))
  obtain ⟨h₆, h₇⟩ := not_isNilpotent_and_not_isUnit φ ψ
  refine ⟨Y, ‹_›, h₁, h₂, h₆, h₇, h₅, fun Z k hZ hc => ?_⟩
  rw [isOrdinary_two_iff_of_hom (k ≫ g ≫ f) hZ hc]
  have hu : IsUnit (f.ring.hom family.a₁) := by
    rw [hf]
    have h₁ := (isUnit_of_mul_isUnit_left isUnit_parameter).map (algebraMap ParameterRing P')
    have h₂ := IsLocalization.Away.algebraMap_isUnit (S := P') parameter
    exact (map_mul (algebraMap ParameterRing P') 3 parameter).symm ▸ h₁.mul h₂
  have := hZ.nontrivial
  exact (hu.map (k.ring.hom.comp g.ring.hom)).ne_zero

/-- **A family with a supersingular member.**  Let `A` be the localization of the integers at the
prime two.  The pullback of the family `y² + 3bxy + y = x³` to `A[b][1 / (b³ - 1)]` extends uniquely
to square-zero extensions, but its member `y² + y = x³` in characteristic two is not ordinary. -/
theorem exists_supersingular_family (A : Type) [CommRing A] [(Ideal.span {((2 : ℕ) : ℤ)}).IsPrime]
    [IsLocalization.AtPrime A (Ideal.span {((2 : ℕ) : ℤ)})] :
    ∃ (Y : Total.{0}) (_ : Algebra A Y.R), Algebra.FinitePresentation A Y.R ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → IsUnit (ℓ : Y.R)) ∧
      (∀ ⦃C B : Total.{0}⦄ (q : B ⟶ C), Function.Surjective q.ring.hom →
        RingHom.ker q.ring.hom ^ 2 = ⊥ → ∀ g : B ⟶ Y, ∃! h : C ⟶ Y, q ≫ h = g) ∧
      ∃ (Z : Total.{0}) (_ : Z ⟶ Y), IsField Z.R ∧ CharP Z.R 2 ∧ ¬ Z.E.IsOrdinary 2 := by
  obtain ⟨Y, f, _, h₁, h₂, -, h₃, h₄⟩ := exists_atPrime isEtaleClassified_family (p := 2) A
  obtain ⟨φ, -⟩ := exists_parameter_eq (0 : ZMod 2) (by decide)
  obtain ⟨ψ⟩ := h₃ (ZMod 2) ⟨φ⟩
  obtain ⟨E, g, hg⟩ := Total.exists_baseChange Y (CommRingCat.ofHom ψ)
  have hF : IsField (ZMod 2) := Field.toIsField _
  have hc : CharP (ZMod 2) 2 := inferInstance
  refine ⟨Y, ‹_›, h₁, h₂, h₄, ⟨.of (ZMod 2), E⟩, g, hF, hc, ?_⟩
  rw [isOrdinary_two_iff_of_hom (g ≫ f) hF hc, not_not]
  let χ : ParameterRing →+* ZMod 2 := (g ≫ f).ring.hom
  have hu : χ (3 * (parameter ^ 3 - 1)) ≠ 0 := (isUnit_parameter.map χ).ne_zero
  change χ (3 * parameter) = 0
  rw [map_mul, map_ofNat] at hu ⊢
  rw [map_sub, map_pow, map_one] at hu
  generalize χ parameter = b at hu ⊢
  revert b
  decide

end ComplementaryLemmas.EllipticModuli
