import Canon.AlgebraicGeometry.Variety.RationalMap
import Mathlib.AlgebraicGeometry.Geometrically.Integral

universe u

open CategoryTheory AlgebraicGeometry

/-- A field `k` is *pseudo-algebraically closed* (PAC) if every geometrically integral variety
over `k` has a `k`-point: for every algebraic variety `f : X ⟶ Spec k` (a separated `k`-scheme
of finite type, `IsAlgebraicVariety f`) such that `X ×_k Spec K` is integral for every field `K`
over `k` (`GeometricallyIntegral f`), there is a section `x : Spec k ⟶ X` of `f`, i.e.
`x ≫ f = 𝟙`.

Algebraically closed fields, and more generally separably closed fields, are PAC; finite fields,
number fields, ℝ and non-archimedean local fields are not.

Original citation: Poonen, Rational Points on Varieties.
See more: Fehm and Javanpeykar, Hilbert properties of varieties, arXiv:2511.18431, Remark 1.12; Clark,
Noncommutative Algebra.
Catalogue: nt-def-pseudo-algebraically-closed-field. -/
class IsPseudoAlgebraicallyClosed (k : Type u) [Field k] : Prop where
  /-- Every geometrically integral variety over `k` has a `k`-point, i.e. its structure morphism
  `f : X ⟶ Spec k` has a section.

  Original citation: Poonen, Rational Points on Varieties.
  See more: Fehm and Javanpeykar, Hilbert properties of varieties, arXiv:2511.18431, Remark 1.12;
  Clark, Noncommutative Algebra.
  Catalogue: nt-def-pseudo-algebraically-closed-field. -/
  exists_section : ∀ ⦃X : Scheme.{u}⦄ (f : X ⟶ Spec (.of k)) [IsAlgebraicVariety f]
    [GeometricallyIntegral f], ∃ x : Spec (.of k) ⟶ X, x ≫ f = 𝟙 _
