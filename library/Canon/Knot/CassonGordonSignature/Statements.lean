/-
The Casson–Gordon obstruction to sliceness.
-/
import Canon.Knot.CassonGordonSignature
import Canon.Knot.SliceKnot
import Canon.GroupTheory.Metabolizer
import Canon.Manifold3.LinkingPairing
import Canon.Manifold3.RationalHomologySphere
import Mathlib.Algebra.IsPrimePow

/-!
# The Casson–Gordon obstruction to sliceness

Statement of the theorem of Casson and Gordon: if a knot is slice, then for every prime power `n`
the linking form of its `n`-fold cyclic branched cover has a metabolizer such that the signature
invariants of the characters of prime power order that vanish on it are all zero.
-/

open scoped Manifold ContDiff
open Metric CategoryTheory AlgebraicTopology
open scoped LaurentPolynomial Simplicial

namespace Knot

/-- **The Casson–Gordon obstruction to sliceness.**  Let `n` be a prime power.  The knot `K` has
an `n`-fold cyclic branched cover `M`.  Every such cover is a rational homology sphere with a
nonsingular symmetric linking pairing; the first homology of its 0-surgery along the lift of `K`
is `H₁(M) × ℤ` with the meridian going to `(0, 1)`; for a character of prime power order the
twisted intersection form of every bounding pair has a finite basis and is nonsingular and
hermitian, and there is exactly one signature invariant at each unit complex number.  If `K` is
slice, the pairing has a metabolizer such that these invariants vanish for the characters that
are zero on it.

Catalogue: qt-thm-w-cassongordon-obstruction-to-sliceness
Convention: smooth covers; a statement about the cover is made for each model of it, and hermitian is said of the values at all unit complex numbers.
First proved or stated (we believe): Casson–Gordon (1975), Cobordism of classical knots (Orsay notes). -/
theorem exists_isMetabolizer_signature_eq_zero
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) (hn : IsPrimePow n) :
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover n K o p) ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover n K o p →
      Manifold3.IsRationalHomologySphere (𝓡 3) M ∧
      (∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
        (f : C(↥((p ⁻¹' K.carrier)ᶜ), N))
        (μ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)),
        IsLiftMeridian K o p oN f μ →
          ∃ Φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N) ≃+
            ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) × ℤ,
            Φ μ = (0, 1) ∧ ∀ y, (Φ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) y)).1 =
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).map
                  (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)) y) ∧
      (∀ m : ℕ, IsPrimePow m → ∀ χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) →+ ZMod m,
        (∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
          [IsManifold (𝓡∂ 4) ∞ W] (oW : Manifold.Orientation (𝓡∂ 4) W) (r : ℕ)
          (z : (TopCat.toSSet.obj (TopCat.of W)) _⦋4⦌ →₀ ℤ)
          (a : (TopCat.toSSet.obj (TopCat.of W)) _⦋1⦌ → ZMod m × ℤ),
          IsCassonGordonBoundingPair K o p χ oW r z a →
            (∃ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]),
              IsTwistedIntersectionMatrix oW a z A) ∧
            ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]),
              IsTwistedIntersectionMatrix oW a z A → A.det ≠ 0 ∧
                ∀ ζ : Circle, (A.map
                  (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ))).IsHermitian) ∧
        ∀ ζ₀ : Circle, ∃! σ : ℚ, IsCassonGordonSignature K o p χ ζ₀ σ) ∧
      ∃ l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+
          AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ),
        Manifold3.IsLinkingPairing o l ∧ (∀ x y, l x y = l y x) ∧ Function.Bijective l ∧
        (IsSlice K → ∃ L, AddMonoidHom.IsMetabolizer l L ∧
          ∀ m : ℕ, IsPrimePow m → ∀ χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) →+ ZMod m,
            (∀ x ∈ L, χ x.1 = 0) → ∀ (ζ₀ : Circle) (σ : ℚ),
              IsCassonGordonSignature K o p χ ζ₀ σ → σ = 0) := sorry

end Knot
