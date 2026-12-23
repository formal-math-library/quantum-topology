import Canon.DerivedGeometry.Derivation
import Canon.DerivedGeometry.EtaleAlgebras
import Canon.DerivedGeometry.ProjectiveModule
import Canon.InfinityCat.Equivalence

/-!
# Étale and smooth algebras over animated algebras

Étale algebras over an animated algebra are those over its `π₀`, and étale and smooth maps are
recognised by the cotangent complex.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace DerivedGeometry

/-- Étale and smooth algebras. Over a field `k` of characteristic zero: for every animated
`k`-algebra `A`, taking `π₀` is an equivalence from the infinity-category of étale algebras over
`A` to the category of étale algebras over `π₀ A`; and for a map `f : A → B` with `π₀ B`
finitely presented over `π₀ A`, `f` is étale if and only if its cotangent complex `L_{B/A}` is
zero, and smooth if and only if `L_{B/A}` is a finitely generated projective `B`-module.

First proved or stated (we believe): Lurie (2004), Derived Algebraic Geometry (thesis); Toën–Vezzosi (2008), Homotopical Algebraic Geometry II.
See more: lurie-ha p.1374
Catalogue: qt-thm-w-gl-etale-algebras-lift-from-pi-zero
Convention: "L_{B/A} has a property" says that some derivation exhibiting a cotangent complex of f has a module with that property; cotangent complexes are unique up to equivalence. -/
theorem etale_algebras_lift_from_piZero (k : Type u) [Field k] [CharZero k] :
    (∀ A : (animatedAlgebras k) _⦋0⦌,
      InfinityCat.IsEquivalence (animatedAlgebras.piZeroEtale A)) ∧
    ∀ f : (animatedAlgebraMaps k) _⦋0⦌,
      animatedAlgebras.IsPiZeroFinitePresentation (SSet.yonedaEquiv (SSet.homOfVertex f)) →
        (animatedAlgebras.IsEtale (SSet.yonedaEquiv (SSet.homOfVertex f)) ↔
          ∃ d : (derivationsOf f) _⦋0⦌, IsCotangentComplex f d ∧
            animatedModules.IsZero (derivationsOf.pair d)) ∧
        (animatedAlgebras.IsSmooth (SSet.yonedaEquiv (SSet.homOfVertex f)) ↔
          ∃ d : (derivationsOf f) _⦋0⦌, IsCotangentComplex f d ∧
            animatedModules.IsFiniteProjective (derivationsOf.pair d)) := sorry

end DerivedGeometry
