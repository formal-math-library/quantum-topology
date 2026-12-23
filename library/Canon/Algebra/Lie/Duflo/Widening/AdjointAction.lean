import Canon.Algebra.Lie.Duflo
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Tactic.FinCases

namespace DufloWideningAdjoint

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The derivation extending `f` takes the value `f m` on the generator `m`.


See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.6, unnumbered.
Catalogue: qt-con-adjoint-action-of-a-lie-algebra-on-its-symmetric-and-univers. -/
theorem mkDerivationEquiv_apply_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] SymmetricAlgebra R M) (m : M) :
    SymmetricAlgebra.mkDerivationEquiv f (SymmetricAlgebra.ι R M m) = f m :=
  LinearMap.congr_fun (SymmetricAlgebra.mkDerivationEquiv.symm_apply_apply f) m

/-- The adjoint action on `S(g)` extends the adjoint representation, `ad_x(y) = [x, y]`.


See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.6, unnumbered.
Catalogue: qt-con-adjoint-action-of-a-lie-algebra-on-its-symmetric-and-univers. -/
theorem adSymmetricAlgebra_ι {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (x y : L) :
    LieAlgebra.adSymmetricAlgebra x (SymmetricAlgebra.ι R L y) =
      SymmetricAlgebra.ι R L ⁅x, y⁆ := by
  simp [LieAlgebra.adSymmetricAlgebra, mkDerivationEquiv_apply_ι]

/-- The adjoint action on `U(g)` extends the adjoint representation, `ad_x(y) = [x, y]`.


See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.6, unnumbered.
Catalogue: qt-con-adjoint-action-of-a-lie-algebra-on-its-symmetric-and-univers. -/
theorem adUniversalEnvelopingAlgebra_ι {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) :
    LieAlgebra.adUniversalEnvelopingAlgebra x (UniversalEnvelopingAlgebra.ι R y) =
      UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ := by
  simp [LieAlgebra.adUniversalEnvelopingAlgebra]

/-- Over the ring `ℤ`, on `S(sl₂(ℤ))`, the Euler derivation (the derivation that
`mkDerivationEquiv` extends from the inclusion `ι`) sends `e²` to `2 e²`, where `e = E₀₁`.

See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.6, unnumbered.
Catalogue: qt-con-adjoint-action-of-a-lie-algebra-on-its-symmetric-and-univers. -/
theorem mkDerivationEquiv_int_sl_two :
    SymmetricAlgebra.mkDerivationEquiv
        (SymmetricAlgebra.ι ℤ (LieAlgebra.SpecialLinear.sl (Fin 2) ℤ))
        (SymmetricAlgebra.ι ℤ _ (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1) ^ 2) =
      (2 : ℤ) • SymmetricAlgebra.ι ℤ _
        (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1) ^ 2 := by
  rw [Derivation.leibniz_pow, mkDerivationEquiv_apply_ι, Nat.add_one_sub_one, pow_one,
    smul_eq_mul, ← pow_two, two_smul, two_smul]

/-- Over the ring `ℤ`, on `sl₂(ℤ)`, `h = E₀₀ - E₁₁` acts on the generator `e = E₀₁` of `S(sl₂(ℤ))`
by `ad_h(e) = [h, e] = 2e`.

See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.6, unnumbered.
Catalogue: qt-con-adjoint-action-of-a-lie-algebra-on-its-symmetric-and-univers. -/
theorem adSymmetricAlgebra_int_sl_two :
    LieAlgebra.adSymmetricAlgebra (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℤ))
        (SymmetricAlgebra.ι ℤ _ (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1)) =
      SymmetricAlgebra.ι ℤ _ (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 2) := by
  rw [adSymmetricAlgebra_ι]
  congr 1
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single_apply]

/-- Over the ring `ℤ`, on `sl₂(ℤ)`, `h = E₀₀ - E₁₁` acts on the generator `e = E₀₁` of `U(sl₂(ℤ))`
by `ad_h(e) = he - eh = 2e`.

See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.6, unnumbered.
Catalogue: qt-con-adjoint-action-of-a-lie-algebra-on-its-symmetric-and-univers. -/
theorem adUniversalEnvelopingAlgebra_int_sl_two :
    LieAlgebra.adUniversalEnvelopingAlgebra
        (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℤ))
        (UniversalEnvelopingAlgebra.ι ℤ
          (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1)) =
      UniversalEnvelopingAlgebra.ι ℤ
        (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 2) := by
  rw [adUniversalEnvelopingAlgebra_ι]
  congr 1
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single_apply]

/-- The ring `ℤ` of the three `_int_sl_two` theorems is not a field, so it is not the source's
field `ℂ`: the assumption of a Lie algebra over `ℂ` (§A.1.1)
fails for `sl₂(ℤ)` over `ℤ`.

See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.6,
unnumbered.
Catalogue: qt-con-adjoint-action-of-a-lie-algebra-on-its-symmetric-and-univers. -/
theorem int_not_isField : ¬ IsField ℤ :=
  Int.not_isField

end DufloWideningAdjoint
