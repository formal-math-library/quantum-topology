import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.WeilPairing.Natural
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Defs

/-!
# The determinant of cohomology and the Weil pairing: statement
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

open DetCohomology Scheme.Modules

/-- The determinant of cohomology `D(E)` of vector bundles on `X × S`, for a smooth projective
connected curve `X`, is a line bundle on `S`. It commutes with base change in `S`; it is
multiplicative in short exact sequences of vector bundles; `D(E) ≅ D(E^∨ ⊗ ω)`; and
`D(E ⊗ L) ⊗ D(O)^r ≅ D(E) ⊗ D(L)^r ⊗ W(det E, L)` for `E` of rank `r` and `L` a line bundle,
all naturally in isomorphisms of the bundles and in `S`.

Catalogue: qt-thm-w-gl-determinant-of-cohomology-and-weil-pairing
First proved or stated (we believe): Knudsen–Mumford (1976), The projectivity of the moduli space of stable curves I; Deligne (1987), Le déterminant de la cohomologie. -/
theorem detCohomology_weilPairing {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] :
    (∀ (S : Over (Spec (.of k))) (E : (Limits.pullback f S.hom).Modules), E.IsVectorBundle →
      IsInvertible (detCohomology f S E)) ∧
    (∀ (S S' : Over (Spec (.of k))) (φ : S' ⟶ S) (E : (Limits.pullback f S.hom).Modules),
      E.IsVectorBundle → ∃! β : (pullback φ.left).obj (detCohomology f S E) ≅ detCohomology f S'
          ((pullback (Limits.pullback.lift (Limits.pullback.fst f S'.hom)
            (Limits.pullback.snd f S'.hom ≫ φ.left)
            (by rw [Category.assoc, Over.w φ]; exact Limits.pullback.condition))).obj E),
        IsDetBaseChange φ E β.hom) ∧
    (∃ μ, IsNaturalMultiplicativity f μ) ∧
    (∃ ν, IsNaturalDuality f (Scheme.canonicalBundle f) ν) ∧
    (∃ τ, IsNaturalTwist f τ) := sorry

end AlgebraicGeometry
