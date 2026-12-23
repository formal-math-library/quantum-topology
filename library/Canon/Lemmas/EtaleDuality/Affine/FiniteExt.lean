import Canon.Lemmas.EtaleDuality.Affine.FiniteHom
import Canon.Lemmas.EtaleDuality.Noetherian.CoefficientExt

/-!
# Extensions of étale sheaves with torsion coefficients on affine schemes

Let `X` be an affine scheme of finite type over an algebraically closed field in which the prime `ℓ`
is invertible, and `R` a finite commutative ring in which `ℓ` is nilpotent. The noetherian étale
sheaves of `R`-modules on `X` have finitely many extensions by each other.
-/

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace EtaleDuality

/-- **Finiteness of extensions with torsion coefficients**: the groups of extensions of noetherian
étale sheaves of `R`-modules on an affine scheme of finite type over an algebraically closed field
are finite, for a finite commutative ring `R` in which a prime that is invertible in the field is
nilpotent. -/
theorem finite_ext_of_pow_eq_zero {F : Type} [Field F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : (ℓ : F) ≠ 0) {X : Scheme.{0}} [IsAffine X] (s : X ⟶ Spec (.of F)) [LocallyOfFiniteType s]
    {R : Type} [CommRing R] [Finite R] {m : ℕ} (hR : (ℓ : R) ^ m = 0)
    (V W : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) [IsNoetherianObject V]
    [IsNoetherianObject W] (n : ℕ) : Finite (Abelian.Ext V W n) := by
  have := LocallyOfFiniteType.isLocallyNoetherian s
  exact finite_ext_of_zmod hR (fun V W _ _ n ↦ finite_ext hℓ s V W n) V W n

end EtaleDuality
