import Canon.AlgebraicGeometry.Variety.Rationality
import Canon.AlgebraicGeometry.Divisor.LinearSystem
import Canon.AlgebraicGeometry.EtaleCohomology.LAdic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

universe u

open CategoryTheory Limits Order IsLocalRing MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

namespace Scheme

variable {X : Scheme.{u}}

/-- A regular surface: a regular, integral, separated, Noetherian scheme of dimension two.

Original citation: Poonen, Rational Points on Varieties, §9.3.1.1.
See more: Stacks Project, Tag 02IS (terminology).
Catalogue: nt-def-regular-surface. -/
class IsRegularSurface (X : Scheme.{u}) : Prop extends X.IsRegular, IsIntegral X, IsNoetherian X,
    Scheme.IsSeparated X where
  /-- `X` has dimension two. -/
  topologicalKrullDim_eq_two : topologicalKrullDim X = 2

/-- A curve in `X`: an integral closed subscheme `C` of codimension one (its generic point has
codimension one in `X`) that is proper over some field `k`.

Original citation: Poonen, Rational Points on Varieties, §9.3.1.1.
See more: Stacks Project, Tag 02IS (terminology).
Catalogue: nt-def-curve-on-a-surface. -/
structure CurveOn (X : Scheme.{u}) where
  /-- The ideal sheaf of `C`. -/
  ideal : X.IdealSheafData
  /-- `C` is integral. -/
  isIntegral : IsIntegral ideal.subscheme
  /-- `C` is locally Noetherian. -/
  isLocallyNoetherian : IsLocallyNoetherian ideal.subscheme
  /-- `C` has codimension one. -/
  coheight_eq_one : coheight (ideal.subschemeι (genericPoint ideal.subscheme)) = 1
  /-- `C` is proper over some field. -/
  exists_isProper : ∃ (k : Type u) (_ : Field k) (f : ideal.subscheme ⟶ Spec (.of k)), IsProper f

attribute [instance] CurveOn.isIntegral CurveOn.isLocallyNoetherian

/-- The intersection number `(C.D)_k = n` of a divisor `D` with an integral closed subscheme `C`
over `f : C ⟶ Spec k`: for some `ψ ∈ k(X)^×` and units `a_c` of `𝒪_{X,η}` (`η` the generic point
of `C`), `a_c ψ` is a local equation of `D` at `c`, and `n = Σ_c ord_c((a_c)|_C) [κ(c) : k]`, the
degree of the rational section `(a_c)|_C` of `𝒪_X(D)|_C`.

Original citation: Poonen, Rational Points on Varieties, §9.3.1.1.
See more: Stacks Project, Tag 02IS (terminology).
Catalogue: nt-not-intersection-number. -/
def IdealSheafData.IsIntersectionNumber [IsIntegral X] [IsLocallyNoetherian X]
    (I : X.IdealSheafData) [IsIntegral I.subscheme] [IsLocallyNoetherian I.subscheme]
    {k : Type u} [Field k] (f : I.subscheme ⟶ Spec (.of k)) (D : AlgebraicCycle X ℤ) (n : ℤ) :
    Prop :=
  ∃ (ψ : X.functionField) (a : I.subscheme → X.presheaf.stalk (I.subschemeι (genericPoint _))),
    ψ ≠ 0 ∧ (∀ c, IsUnit (a c) ∧
      ∀ x : X, x ⤳ I.subschemeι c → D x = ord (algebraMap _ X.functionField (a c) * ψ) x) ∧
    n = ∑ᶠ c, ord ((I.subschemeι.stalkMap (genericPoint _)).hom (a c)) c * f.residueDegree c

/-- Two curves on a surface are skew if they do not intersect.

Original citation: Poonen, Rational Points on Varieties, §9.3.1.1.
See more: Stacks Project, Tag 02IS (terminology).
Catalogue: nt-def-skew-curves. -/
def CurveOn.IsSkew (C C' : X.CurveOn) : Prop :=
  Disjoint (C.ideal.support : Set X) (C'.ideal.support : Set X)

/-- A divisor `D` on a `k`-scheme `g : X ⟶ Spec k` is numerically trivial (numerically equivalent
to `0`) if `D.C = 0` for every closed integral curve `C ⊆ X` proper over `k`.

Original citation: Poonen, Rational Points on Varieties, Definition 9.3.13(i).
See more: Debarre, Introduction to Mori theory, §4.3; Tevelev, Projectively Dual Varieties,
arXiv:math/0112028; Nicolaescu, Notes on Seiberg-Witten Theory.
Catalogue: nt-def-numerically-trivial-divisor. -/
def IsNumericallyTrivial [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
    (g : X ⟶ Spec (.of k)) (D : AlgebraicCycle X ℤ) : Prop :=
  ∀ (Z : X.IdealSheafData) [IsIntegral Z.subscheme] [IsLocallyNoetherian Z.subscheme],
    topologicalKrullDim Z.subscheme = 1 → IsProper (Z.subschemeι ≫ g) →
      Z.IsIntersectionNumber (Z.subschemeι ≫ g) D 0

/-- A divisor `D` on a `k`-scheme `g : X ⟶ Spec k` is nef (numerically effective) if `D.C ≥ 0`
for every closed integral curve `C ⊆ X` proper over `k`.

Original citation: Poonen, Rational Points on Varieties, Definition 9.3.13(ii).
See more: Debarre, Introduction to Mori theory, §4.2, Theorem 4.7.
Catalogue: nt-def-nef-divisor. -/
def IsNef [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
    (g : X ⟶ Spec (.of k)) (D : AlgebraicCycle X ℤ) : Prop :=
  ∀ (Z : X.IdealSheafData) [IsIntegral Z.subscheme] [IsLocallyNoetherian Z.subscheme],
    topologicalKrullDim Z.subscheme = 1 → IsProper (Z.subschemeι ≫ g) →
      ∃ n, 0 ≤ n ∧ Z.IsIntersectionNumber (Z.subschemeι ≫ g) D n

open Classical in
/-- A curve `C` on a surface is a (−1)-curve if `C ≅ ℙ¹_L` and `(C.C)_L = -1` for some field `L`,
`L` acting through the isomorphism and `ℙ¹_L = Proj L[x₀, x₁] ⟶ Spec L[x₀, x₁]₀ = Spec L`;
`L = H⁰(C, 𝒪_C)` is then the constant field of `C`.

Original citation: Poonen, Rational Points on Varieties, §9.3.1.1.
See more: Stacks Project, Tag 02IS (terminology).
Catalogue: nt-def-1-curve. -/
def CurveOn.IsMinusOneCurve [IsIntegral X] [IsLocallyNoetherian X] (C : X.CurveOn) : Prop :=
  ∃ (L : Type u) (_ : Field L) (e : C.ideal.subscheme ≅ Proj (homogeneousSubmodule (Fin 2) L)),
    C.ideal.IsIntersectionNumber
      (e.hom ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap L _)))
      (Function.locallyFinsuppWithin.single (C.ideal.subschemeι (genericPoint _)) 1) (-1)

/-- A curve `C` on a regular surface `X` is contractible if there are a regular surface `Y`, a
proper morphism `f : X ⟶ Y` and a closed point `P ∈ Y` with `f⁻¹(Y ∖ {P}) = X ∖ C` and
`f : X ∖ C ⟶ Y ∖ {P}` an isomorphism (so `f(C) = {P}` and `f` is birational).

Original citation: Poonen, Rational Points on Varieties, §9.3.1.1.
See more: Stacks Project, Tag 02IS (terminology).
Catalogue: nt-def-contractible-curve. -/
def CurveOn.IsContractible (C : X.CurveOn) : Prop :=
  ∃ (Y : Scheme.{u}) (_ : Y.IsRegularSurface) (f : X ⟶ Y) (P : Y) (hP : IsClosed ({P} : Set Y)),
    IsProper f ∧ f ⁻¹ᵁ (⟨{P}, hP⟩ : TopologicalSpace.Closeds Y).compl = C.ideal.support.compl ∧
      IsIso (f ∣_ (⟨{P}, hP⟩ : TopologicalSpace.Closeds Y).compl)

end Scheme

end AlgebraicGeometry
