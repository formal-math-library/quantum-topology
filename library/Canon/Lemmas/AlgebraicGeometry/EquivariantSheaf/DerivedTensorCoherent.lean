/-
Derived tensor products of bounded coherent objects.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedExternalProductCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackCoherent
import Canon.Lemmas.RingTheory.PolynomialLocalization

/-!
# Derived tensor products keep bounded coherent cohomology

The derived tensor product is the derived pullback along the diagonal of the external product.  If
the rings of the charts are principal localisations of polynomial rings in `d` variables, those of
the square are such in `2 d` variables, so both steps keep bounded coherent cohomology.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isBoundedCoherent_derivedTensor`
-/

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The rings of a product have the dimensions added. -/
theorem isPolynomialLocalization_prod {d e : ℕ}
    (hX : ∀ U, Algebra.IsPolynomialLocalization ℂ (X.ring U) d)
    (hY : ∀ U, Algebra.IsPolynomialLocalization ℂ (Y.ring U) e) (U : P × Q) :
    Algebra.IsPolynomialLocalization ℂ ((X.prod Y).ring U) (d + e) :=
  (hX U.1).tensor (hY U.2)

/-- Derived pullback to a diagram keeps bounded coherent cohomology, the rings of the target being
principal localisations of polynomial rings. -/
theorem isBoundedCoherent_derivedPullback_of_isPolynomialLocalization (φ : Map X Y)
    [IsLocalizing X] [IsLocalizing Y] {d : ℕ}
    (hY : ∀ V, Algebra.IsPolynomialLocalization ℂ (Y.ring V) d)
    {A : DerivedCategory Y.Modules} (hA : isBoundedCoherent Y A) :
    isBoundedCoherent X ((derivedPullback φ).obj A) :=
  isBoundedCoherent_derivedPullback φ d (fun V N _ => (hY V).hasProjectiveDimensionLE N) hA

/-- **The derived tensor product keeps bounded coherent cohomology.** -/
theorem isBoundedCoherent_derivedTensor [IsLocalizing X] {d : ℕ}
    (hX : ∀ U, Algebra.IsPolynomialLocalization ℂ (X.ring U) d)
    {A B : DerivedCategory X.Modules} (hA : isBoundedCoherent X A) (hB : isBoundedCoherent X B) :
    isBoundedCoherent X (((derivedTensor X).obj A).obj B) :=
  isBoundedCoherent_derivedPullback_of_isPolynomialLocalization (Map.diagonal X)
    (isPolynomialLocalization_prod hX hX) (isBoundedCoherent_derivedExternalProduct hA hB)

end AlgebraicGeometry.GradedRingDiagram
