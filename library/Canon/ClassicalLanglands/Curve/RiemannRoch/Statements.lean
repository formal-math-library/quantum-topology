import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.ClassicalLanglands.Curve.CupProduct
import Canon.ClassicalLanglands.Curve.Evaluation
import Canon.ClassicalLanglands.Curve.RationalSection
import Canon.ClassicalLanglands.Curve.RiemannRoch
import Mathlib.Algebra.CharZero.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Riemann–Roch, Serre duality and theta characteristics

The Riemann–Roch formula for vector bundles on a smooth projective connected curve, Serre duality
by cup product into the canonical bundle, and the number of theta characteristics.
-/

universe w w' u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

/-- Let `f : X ⟶ Spec k` be a smooth projective connected curve over an algebraically closed field
of characteristic zero, `ω` its canonical bundle and `g = dim H¹(X, O_X)`.

* For a vector bundle `E` of rank `r` the spaces `H⁰(X, E)` and `H¹(X, E)` are
  finite-dimensional, `det E` has a non-zero rational section, and for every such section `s`
  one has `χ(E) = deg (div s) + r (1 - g)`.
* There is an isomorphism `e : H¹(X, ω) ≅ k` such that for every vector bundle `E` the cup
  product, followed by evaluation and `e`, gives perfect pairings
  `H⁰(X, E) × H¹(X, E^∨ ⊗ ω) → k` and `H¹(X, E) × H⁰(X, E^∨ ⊗ ω) → k`.
* There are exactly `2 ^ (2 * g)` isomorphism classes of line bundles `L` with `L ⊗ L ≅ ω`.

The divisor of a rational section is defined for integral locally Noetherian schemes; that `X` is
one is proved from the curve hypothesis and is not assumed.

Catalogue: qt-thm-w-gl-riemann-roch-duality-and-theta-characteristics
First proved or stated (we believe): Weil (1938), Généralisation des fonctions abéliennes; Serre (1955), Un théorème de dualité.
See more: Stacks Project, Tag 0BS6 and Tag 0FVU; Mumford, Theta characteristics of an algebraic curve;
Bauer, Characteristic classes in topology, geometry, and algebra, Theorem 7.5.3 -/
theorem riemannRoch_serreDuality_thetaCharacteristics {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]
    [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] :
    haveI : IsIntegral X := StatementNotions.isIntegral_of_curve f
    haveI : IsLocallyNoetherian X := StatementNotions.isLocallyNoetherian_of_curve f
    (∀ (r : ℕ) (E : X.Modules), IsLocallyFreeOfRank r E →
      Module.Finite k (cohomologyModule f E 0) ∧ Module.Finite k (cohomologyModule f E 1) ∧
      (∃ (U : X.Opens) (s : Γ(det E r, U)), s ≠ 0) ∧
      ∀ (U : X.Opens) (s : Γ(det E r, U)), s ≠ 0 →
        (Module.finrank k (cohomologyModule f E 0) : ℤ) - Module.finrank k (cohomologyModule f E 1) =
          (det E r).sectionDegree f s +
            r * (1 - (Module.finrank k
              (cohomologyModule f (SheafOfModules.unit X.ringCatSheaf) 1) : ℤ))) ∧
    (∃ e : cohomologyModule f (canonicalBundle f) 1 ≃ₗ[k] k,
      ∀ (r : ℕ) (E : X.Modules), IsLocallyFreeOfRank r E →
        (∃ B : cohomologyModule f E 0 →ₗ[k]
            cohomologyModule f (tensorObj (dual E) (canonicalBundle f)) 1 →ₗ[k] k,
          B.IsPerfPair ∧ ∀ a b,
            B a b = e ((cohomologyFunctor f 1).map (dualEvalTwist E (canonicalBundle f))
              (cupLeft f a (tensorObj (dual E) (canonicalBundle f)) 1 b))) ∧
        (∃ B : cohomologyModule f E 1 →ₗ[k]
            cohomologyModule f (tensorObj (dual E) (canonicalBundle f)) 0 →ₗ[k] k,
          B.IsPerfPair ∧ ∀ a b,
            B a b = e ((cohomologyFunctor f 1).map (dualEvalTwist E (canonicalBundle f))
              (cupRight f E b 1 a)))) ∧
    (∃ L : Fin (2 ^ (2 * Module.finrank k (cohomologyModule f (SheafOfModules.unit X.ringCatSheaf) 1))) →
        X.Modules,
      (∀ i, IsLocallyFreeOfRank 1 (L i) ∧
        Nonempty (tensorObj (L i) (L i) ≅ canonicalBundle f)) ∧
      (∀ i j, Nonempty (L i ≅ L j) → i = j) ∧
      ∀ M : X.Modules, IsLocallyFreeOfRank 1 M →
        Nonempty (tensorObj M M ≅ canonicalBundle f) → ∃ i, Nonempty (M ≅ L i)) := sorry

end AlgebraicGeometry.Scheme.Modules
