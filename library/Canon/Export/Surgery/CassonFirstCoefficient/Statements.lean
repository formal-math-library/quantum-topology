/-
The first coefficient of the Ohtsuki series is six times the Casson invariant.
-/
import Canon.Casson.Basic
import Canon.HabiroRing.Basic
import Canon.HabiroRing.Taylor
import Canon.WRT.Invariant
import Canon.WRT.OhtsukiSeries
import Canon.WRT.UnifiedSurgery

/-!
# The unified invariant and the Casson invariant

The expansion at `q = 1` of the unified invariant of an integral homology sphere has linear
coefficient six times the Casson invariant.
-/

open scoped Manifold ContDiff

namespace Export

/-- **Murakami, Ohtsuki.**  There is exactly one Casson invariant `lam` of oriented integral
homology 3-spheres, and every oriented integral homology 3-sphere `(M, o)` has a unified invariant
`J` such that every such `J` satisfies: its evaluation at each root of unity is the invariant of
Witten, Reshetikhin and Turaev there; its expansion in powers of `q - 1` is the Ohtsuki series of
`M`; and the coefficient of `q - 1` in this expansion is `6 * lam M`.

Catalogue: qt-thm-w-export-iscassoninvariant-coeff-one-taylorone
Convention: the unified invariant is Habiro's surgery formula, read as a relation; at a root of unity ζ of order r the invariant is read with the Kauffman variable, any primitive 4r-th root A with A⁴ = ζ; manifolds are smooth, Hausdorff, charted on ℝ³. -/
theorem cassonInvariant_eq_firstCoefficient :
    ∃ lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ,
      (Casson.IsCassonInvariant lam ∧ ∀ lam', Casson.IsCassonInvariant lam' → lam' = lam) ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M),
      (∃ J : HabiroRingB, WRT.IsUnifiedSurgeryValue M o J) ∧
        ∀ J : HabiroRingB, WRT.IsUnifiedSurgeryValue M o J →
          (∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ) (A : ℂˣ), (A : ℂ) ^ 4 = ζ →
            IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
              ∀ t : ℂ, WRT.IsValue (orderOf ζ) A M o t ↔ t = HabiroRingB.eval ζ hζ J) ∧
          WRT.IsOhtsukiSeries M o (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) ∧
          PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) =
            6 * lam M o hM :=
  sorry

end Export
