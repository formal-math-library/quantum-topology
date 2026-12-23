/-
Statements on the genus two spherical DAHA of Arthamonov and Shakirov.
-/
import Canon.DAHA.GenusTwo.Curves
import Canon.DAHA.GenusTwo.Macdonald
import Canon.DAHA.GenusTwo.Parameters
import Canon.DAHA.GenusTwo.Twist
import Canon.Skein.CurveClass
import Canon.Surface.MappingClassGroup
import Canon.Surface.PositiveDehnTwist
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The genus two spherical DAHA: existence, mapping class group action, skein algebra
-/

open scoped Manifold ContDiff

namespace GenusTwoDAHA

/-- The genus two spherical DAHA exists over `ℚ(q^{1/4}, t^{1/4})` as an algebra of q-difference
operators: the six explicit operators are q-difference operators with step `q^{1/2}`, each maps
the symmetric polynomials into themselves, and every element of the algebra they generate there
is the restriction of a q-difference operator.

Catalogue: qt-thm-w-arthamonovshakirov-genus-two-spherical-daha-exis
First proved or stated (we believe): Arthamonov–Shakirov (2017), Genus Two Generalization of A₁ spherical DAHA.
See more: arthamonov-shakirov-genus-two-generalization p.7 -/
theorem knotOperator_symmetricPolynomials :
    (∀ l : Loop,
      knotOperator (qFourth ℚ) (tFourth ℚ) l ∈
        qDifferenceOperators (ParameterField ℚ) (qFourth ℚ ^ 2)) ∧
    (∀ l : Loop, ∀ h ∈ symmetricPolynomials (ParameterField ℚ),
      knotOperator (qFourth ℚ) (tFourth ℚ) l h ∈ symmetricPolynomials (ParameterField ℚ)) ∧
    ∀ a ∈ sphericalDAHA (qFourth ℚ) (tFourth ℚ),
      ∃ d ∈ qDifferenceOperators (ParameterField ℚ) (qFourth ℚ ^ 2),
        ∀ h : symmetricPolynomials (ParameterField ℚ),
          (a h : RatFun (ParameterField ℚ)) = d h :=
  sorry

/-- The mapping class group of a closed oriented surface of genus two acts on the genus two
spherical DAHA.  The Macdonald polynomials of admissible triples form a basis on which the
operators of the `A` loops are diagonal; there are twist automorphisms with the given values on
the generators, those of the `A` loops being conjugations by Gaussian diagonal operators; they
satisfy the relations of the mapping class group; and for every standard system of six curves
the five Dehn twists of the chain generate, and the assignment extends uniquely to a
homomorphism into the automorphisms of the algebra.

Catalogue: qt-thm-w-genus-two-mapping-class-group-acts-on-the-artham
First proved or stated (we believe): Arthamonov–Shakirov (2017), Genus Two Generalization of A₁ spherical DAHA.
See more: arthamonov-shakirov-genus-two-generalization p.9
Convention: the twists of the surface are positive (left) Dehn twists; "outer" is the source's word for these automorphisms, and the action is by automorphisms. -/
theorem exists_twistAutomorphisms_and_mappingClassGroup_action :
    ∃ Ψ : (Fin 3 → ℤ) → symmetricPolynomials (ParameterField ℚ),
      IsMacdonaldFamily (qFourth ℚ) (tFourth ℚ) (fun j => (Ψ j : RatFun (ParameterField ℚ))) ∧
      LinearIndependent (ParameterField ℚ) (fun j : {j // IsAdmissible j} => Ψ j) ∧
      Submodule.span (ParameterField ℚ) (Set.range Ψ) = ⊤ ∧
      (∀ j, IsAdmissible j → ∀ k : Fin 3,
        knotOperator (qFourth ℚ) (tFourth ℚ) (.A k) (Ψ j) =
          ((qFourth ℚ : ParameterField ℚ) ^ (2 * j k) *
              (tFourth ℚ : ParameterField ℚ) ^ (2 : ℤ) +
            (qFourth ℚ : ParameterField ℚ) ^ (-(2 * j k)) *
              (tFourth ℚ : ParameterField ℚ) ^ (-2 : ℤ)) •
            (Ψ j : RatFun (ParameterField ℚ))) ∧
      ∃ τ : Loop → (sphericalDAHA (qFourth ℚ) (tFourth ℚ) ≃ₐ[ParameterField ℚ]
          sphericalDAHA (qFourth ℚ) (tFourth ℚ)),
        IsTwistFamily (qFourth ℚ) (tFourth ℚ) τ ∧
        (∀ k : Fin 3, ∃ G : symmetricPolynomials (ParameterField ℚ) ≃ₗ[ParameterField ℚ]
            symmetricPolynomials (ParameterField ℚ),
          (∀ j, IsAdmissible j → G (Ψ j) =
            ((qFourth ℚ : ParameterField ℚ) ^ (j k * j k) *
              (tFourth ℚ : ParameterField ℚ) ^ (2 * j k)) •
              Ψ j) ∧
          ∀ a, (τ (.A k) a :
              Module.End (ParameterField ℚ) (symmetricPolynomials (ParameterField ℚ))) =
            G.symm.toLinearMap ∘ₗ
              (a : Module.End (ParameterField ℚ) (symmetricPolynomials (ParameterField ℚ))) ∘ₗ
                G.toLinearMap) ∧
        (∀ i k : Fin 3, Commute (τ (.A i)) (τ (.A k)) ∧ Commute (τ (.B i)) (τ (.B k))) ∧
        (∀ k : Fin 3, Commute (τ (.A k)) (τ (.B k))) ∧
        (∀ i k : Fin 3, i ≠ k →
          τ (.A i) * τ (.B k) * τ (.A i) = τ (.B k) * τ (.A i) * τ (.B k)) ∧
        (τ (.A 0) * τ (.B 2) * τ (.A 1) * τ (.B 0) * τ (.A 2)) ^ 6 = 1 ∧
        ((τ (.A 2) * τ (.B 0) * τ (.A 1) * τ (.B 2) * τ (.A 0)) *
          (τ (.A 0) * τ (.B 2) * τ (.A 1) * τ (.B 0) * τ (.A 2))) ^ 2 = 1 ∧
        (∀ l : Loop, Commute ((τ (.A 2) * τ (.B 0) * τ (.A 1) * τ (.B 2) * τ (.A 0)) *
          (τ (.A 0) * τ (.B 2) * τ (.A 1) * τ (.B 0) * τ (.A 2))) (τ l)) ∧
        (τ (.A 0) * τ (.B 2) * τ (.A 1)) ^ 4 = τ (.A 2) ^ 2 ∧
        ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
          [IsManifold (𝓡 2) ∞ S] [T2Space S] (Sg : Surface.ClosedOriented S 2)
          (C : Loop → Set S), IsStandardLoopSystem Sg C →
          ∀ t : Loop → Surface.Mod Sg.orientation (∅ : Set S),
            (∀ l, Surface.IsPositiveDehnTwist Sg.orientation ∅ (C l) (t l)) →
            Subgroup.closure {t (.A 0), t (.B 2), t (.A 1), t (.B 0), t (.A 2)} = ⊤ ∧
            ∃! ρ : Surface.Mod Sg.orientation (∅ : Set S) →*
                (sphericalDAHA (qFourth ℚ) (tFourth ℚ) ≃ₐ[ParameterField ℚ]
                  sphericalDAHA (qFourth ℚ) (tFourth ℚ)),
              ∀ l, ρ (t l) = τ l :=
  sorry

/-- The Kauffman bracket skein algebra over `ℚ(A)` of a closed oriented surface of genus two is
isomorphic to the genus two spherical DAHA at `q = t = A⁴`, the class of each of the six
standard curves going to minus its operator.

Catalogue: qt-thm-w-genus-two-skein-algebra-equals-the-t-q-genus-two
First proved or stated (we believe): Cooke, Samuelson (2020), On the genus two skein algebra; Le (2021) [faithfulness of the handlebody skein action].
See more: cooke-samuelson-genus-two-skein p.24
Convention: the curves are framed vertically; at `q = t = A⁴` both fourth roots `q^{1/4}`, `t^{1/4}` are `A`. -/
theorem exists_skeinAlgebra_algEquiv_sphericalDAHA {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    (Sg : Surface.ClosedOriented S 2) {C : Loop → Set S} (hC : IsStandardLoopSystem Sg C) :
    ∃ Φ : Skein.SkeinModule (Skein.thickenedOrientation Sg.orientation) (RatFunc ℚ)
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero) ≃ₐ[RatFunc ℚ]
        sphericalDAHA (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (Units.mk0 RatFunc.X RatFunc.X_ne_zero),
      ∀ l : Loop, ∀ h : symmetricPolynomials (RatFunc ℚ),
        (((Φ (Skein.curveClass Sg.orientation (RatFunc ℚ)
          (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (C l))) :
            Module.End (RatFunc ℚ) (symmetricPolynomials (RatFunc ℚ))) h : RatFun (RatFunc ℚ)) =
          -knotOperator (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (Units.mk0 RatFunc.X RatFunc.X_ne_zero) l h :=
  sorry

end GenusTwoDAHA
