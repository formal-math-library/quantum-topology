/-
The Blanchfield pairing of a knot: statements.
-/
import Canon.Knot.BlanchfieldPairing
import Canon.Knot.SphereSeifertMatrix
import Canon.LinearAlgebra.Matrix.SeifertForm
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# The Blanchfield pairing of a knot

The pairing is well defined, sesquilinear, Hermitian and nonsingular on the Alexander module, and
a Seifert matrix presents it.
-/

open scoped Manifold
open LaurentPolynomial Metric

namespace Knot

/-- **The Blanchfield pairing of a knot is a nonsingular Hermitian form.**  The complement of
the knot `K` has an infinite cyclic covering `p : E → S³ ∖ K` with the covering transformation `t`
of a positive meridian; let this be one.  Then `H = H₁(E; ℤ)` is a finitely generated torsion
module over `Λ = ℤ[T;T⁻¹]`.  The classes `Δ⁻¹ ∑ₖ (α · tᵏ c) T⁻ᵏ` exist, do not depend on `α`, `β`, `Δ`, `c`,
and give a pairing `Bl` that is biadditive, conjugate-linear in the first and linear in the
second variable, and Hermitian: if `Bl(a, b)` is the class of `f / g` then `Bl(b, a)` is
that of `f̄ / ḡ`; and `b ↦ Bl(b, -)` is a bijection onto `Hom_Λ(H, ℚ(T)/Λ)`.

Catalogue: qt-thm-w-non-singular-hermitian-blanchfield-form-of-a-cla
Convention: the knot is a smooth parametrized knot of the unit sphere of `ℝ⁴`; the open complement stands for the exterior; `Bl` is the conjugate of the value of `Knot.IsBlanchfieldValue`, which carries the other convention.
First proved or stated (we believe): Blanchfield (1957), Intersection theory of manifolds with operators with applications to knot theory. -/
theorem exists_blanchfieldPairing
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (E : Type) (_ : TopologicalSpace E) (p : E → K.complement) (t : E ≃ₜ E),
      IsLinkingNumberCovering K p t) ∧
    ∀ {E : Type} [TopologicalSpace E] (p : E → K.complement) (t : E ≃ₜ E),
      ∀ h : IsLinkingNumberCovering K p t,
    Module.Finite ℤ[T;T⁻¹] (t.DeckHomology h.1) ∧
      Module.IsTorsion ℤ[T;T⁻¹] (t.DeckHomology h.1) ∧
      ∃ Bl : t.DeckHomology h.1 →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom]
          (t.DeckHomology h.1 →ₗ[ℤ[T;T⁻¹]] FractionRing ℤ[T;T⁻¹] ⧸
            LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))),
        (∀ a b (f g : ℤ[T;T⁻¹]), g ≠ 0 →
          (IsBlanchfieldValue h a b (Submodule.Quotient.mk
              (algebraMap _ (FractionRing ℤ[T;T⁻¹]) (invert f) / algebraMap _ _ (invert g))) ↔
            Bl a b = Submodule.Quotient.mk
              (algebraMap _ (FractionRing ℤ[T;T⁻¹]) f / algebraMap _ _ g))) ∧
        (∀ a b (f g : ℤ[T;T⁻¹]), g ≠ 0 →
          Bl a b = Submodule.Quotient.mk
            (algebraMap _ (FractionRing ℤ[T;T⁻¹]) f / algebraMap _ _ g) →
          Bl b a = Submodule.Quotient.mk
            (algebraMap _ (FractionRing ℤ[T;T⁻¹]) (invert f) / algebraMap _ _ (invert g))) ∧
        Function.Bijective Bl :=
  sorry

/-- **A Seifert matrix presents the Blanchfield pairing.**  The complement of the knot `K` has
an infinite cyclic covering `p` with the covering transformation `t` of a positive meridian; let
this be one, and `V` a Seifert matrix of `K`, with entries `lk (aᵢ, aⱼ⁺)`.  The homology of the
covering is finitely generated torsion, `det (V - T Vᵀ)` is nonzero, the rule
`λ (x, y) = (T - 1) xᵀ (V - T Vᵀ)⁻¹ ȳ` is well defined on `Λⁿ / (Vᵀ - T V) Λⁿ`, and an
isomorphism of this module with the homology carries `λ` to the Blanchfield pairing.

Catalogue: qt-thm-w-seifert-matrix-presentation-of-the-blanchfield-p
Convention: the open complement stands for the exterior; the module is `Matrix.seifertModule V`, whose relations `T V - Vᵀ` generate the same submodule; `λ` is `Matrix.blanchfieldValue`; Seifert matrices as in `Knot.IsSphereSeifertMatrix`, a Seifert surface of a knot without closed components being connected.
First proved or stated (we believe): Kearton (1975), Blanchfield duality and simple knots [first Seifert matrix description]; Levine (1977), Knot modules I [argument for the presentation, Prop. 14.3]; Friedl, Powell (2017), A calculation of Blanchfield pairings of 3-manifolds and knots [formula as stated here, Thm 1.3]. -/
theorem exists_blanchfieldIsometry_seifertModule
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (hV : IsSphereSeifertMatrix K V) :
    (∃ (E : Type) (_ : TopologicalSpace E) (p : E → K.complement) (t : E ≃ₜ E),
      IsLinkingNumberCovering K p t) ∧
    ∀ {E : Type} [TopologicalSpace E] (p : E → K.complement) (t : E ≃ₜ E),
      ∀ h : IsLinkingNumberCovering K p t,
    Module.Finite ℤ[T;T⁻¹] (t.DeckHomology h.1) ∧
      Module.IsTorsion ℤ[T;T⁻¹] (t.DeckHomology h.1) ∧
      (V.map C - (T 1 : ℤ[T;T⁻¹]) • V.transpose.map C).det ≠ 0 ∧
      (∀ x x' y y' : Fin n → ℤ[T;T⁻¹],
        (Submodule.Quotient.mk x : V.seifertModule) = Submodule.Quotient.mk x' →
        (Submodule.Quotient.mk y : V.seifertModule) = Submodule.Quotient.mk y' →
          V.blanchfieldValue x y = V.blanchfieldValue x' y') ∧
      ∃ φ : V.seifertModule ≃ₗ[ℤ[T;T⁻¹]] t.DeckHomology h.1, ∀ x y q,
        IsBlanchfieldValue h (φ (Submodule.Quotient.mk x)) (φ (Submodule.Quotient.mk y)) q ↔
          q = V.blanchfieldValue x y :=
  sorry

end Knot
