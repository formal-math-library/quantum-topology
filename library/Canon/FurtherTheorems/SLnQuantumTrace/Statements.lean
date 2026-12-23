/-
Statements on naturality and injectivity of Lê and Yu's SLn quantum trace.
-/
import Canon.FurtherTheorems.SLnQuantumTrace.ReducedAlgebra
import Canon.QuantumTrace.SLn.Trace
import Canon.Surface.PuncturedBordered

/-!
# Naturality and injectivity of the `SLₙ` quantum trace: statements

The quantum traces of one punctured surface for all its ideal triangulations are related by
isomorphisms of division algebras, and for `n ≤ 3` they are injective.
-/

open scoped Manifold ContDiff
open Skein

universe u v t

namespace FurtherTheorems.SLnQuantumTrace

/-- **Naturality of the quantum trace under change of ideal triangulation.**  Let `n ≥ 2`, let `R`
be a commutative domain and `w` a unit of `R`.  There is a quantum trace.  For every quantum trace
`Tr` and every punctured surface `S`, a closed oriented surface minus finitely many points:

* for every ideal triangulation `lam` of `S` the balanced algebra of `lam` is, like its
  Fock–Goncharov torus, a quantum torus whose dimension is the number of small vertices, and it
  contains the image of the trace of `lam`;
* for any two ideal triangulations `lam`, `lam'` of `S` there is an isomorphism `Ψ lam lam'` from
  the division algebra of fractions of the balanced algebra of `lam'` onto that of `lam` that
  carries the trace of `lam'` to the trace of `lam`; it is the identity if `lam' = lam`, and
  `Ψ lam lam'` after `Ψ lam' lam''` is `Ψ lam lam''`.

The faces and the edges of all the ideal triangulations of `S` are indexed by the same sets.

Catalogue: qt-thm-w-part-sln-quantum-trace-1

Convention: SL₁ is trivial and left out; surfaces and triangulations are smooth, and isotopic triangulations count as different. -/
theorem slnQuantumTrace_naturality {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] [IsDomain R]
    (w : Rˣ) :
    (∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n),
      IsSLnQuantumTrace n w Tr) ∧
    ∀ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n),
      IsSLnQuantumTrace n w Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F],
        Surface.IsPuncturedBordered o → (𝓡∂ 2).boundary S = ∅ →
        (∀ lam : Surface.IdealTriangulation S F E, lam.IsSmooth (𝓡∂ 2) o →
          ∃ Q : (lam.smallVertices n → ℤ) →+ (lam.smallVertices n → ℤ) →+ ℤ,
            (∀ a, Q a a = 0) ∧ Nonempty (balanced w lam n ≃ₐ[R] QuantumTorus R w Q)) ∧
        ∃ (hb : ∀ (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
            (x : StatedSLnSkein n o R (w ^ n)), Tr S o F E lam h x ∈ balanced w lam n)
          (Ψ : ∀ lam lam' : Surface.IdealTriangulation S F E,
            lam.IsSmooth (𝓡∂ 2) o → lam'.IsSmooth (𝓡∂ 2) o →
              (BalancedFraction w lam' n ≃ₐ[R] BalancedFraction w lam n)),
          (∀ lam lam' h h' x,
            Ψ lam lam' h h' (OreLocalization.numeratorRingHom
                ⟨Tr S o F E lam' h' x, hb lam' h' x⟩) =
              OreLocalization.numeratorRingHom ⟨Tr S o F E lam h x, hb lam h x⟩) ∧
          (∀ lam h, Ψ lam lam h h = AlgEquiv.refl) ∧
          ∀ lam lam' lam'' h h' h'',
            (Ψ lam' lam'' h' h'').trans (Ψ lam lam' h h') = Ψ lam lam'' h h'' := sorry

/-- **Injectivity of the quantum trace for `n ≤ 3`.**  Let `n` be `2` or `3`, let `R` be a
commutative domain and `w` a unit of `R`.  There is a quantum trace.  For every quantum trace `Tr`
and every punctured bordered surface `S` with an ideal triangulation `lam`:

* if `S` has no boundary, so that it is a punctured surface, then the trace of `lam` is injective on
  the skein algebra of `S`;
* the trace of `lam` induces an algebra map on the reduced skein algebra of `S`, and this map is
  injective.

Catalogue: qt-thm-w-part-sln-quantum-trace-2

Convention: SL₁ is trivial and left out; surfaces and triangulations are smooth. -/
theorem slnQuantumTrace_injective {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 3) {R : Type*} [CommRing R]
    [IsDomain R] (w : Rˣ) :
    (∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n),
      IsSLnQuantumTrace n w Tr) ∧
    ∀ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n),
      IsSLnQuantumTrace n w Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
        (h : lam.IsSmooth (𝓡∂ 2) o), Surface.IsPuncturedBordered o →
        ((𝓡∂ 2).boundary S = ∅ → Function.Injective (Tr S o F E lam h)) ∧
        ∃ TrR : ReducedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n,
          TrR.comp (ReducedSLnSkein.ofStated n o R (w ^ n)) = Tr S o F E lam h ∧
            Function.Injective TrR := sorry

end FurtherTheorems.SLnQuantumTrace
