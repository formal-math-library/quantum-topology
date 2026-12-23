/-
The asymptotic expansion of the quantum invariants of mapping tori of finite order, and the
leading term for Seifert fibred manifolds.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.Assembly
import Canon.Bridge.Proofs.QuantumLie.StrongKirby

/-!
# Proof of the expansion for mapping tori of finite order

The leading term for Seifert fibred manifolds is proved in
`Canon.Gauge.AsymptoticExpansion.Proofs.Seifert`.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace Gauge

/-- The proof of `Gauge.exists_asymptotic_expansion_quantumInvariant_mappingTorus`.

Route: the published proof takes the trace of the diffeomorphism on the quantised moduli space,
which is the space of the quantum field theory by the work of Andersen and Ueno, by the
Lefschetz–Riemann–Roch theorem of Baum, Fulton, MacPherson and Quart, and sums over the components
of flat connections. Departure: neither the quantisation and its comparison nor that theorem is
used. For Witten's normalisation of the `SU(n)` invariant a surgery link is read off the Seifert
data of the mapping torus, and the surgery formula, rewritten by reciprocity as a lattice sum, is
expanded, every phase with a non-zero coefficient being the Chern–Simons value of a flat connection
(`Canon.finiteOrderMappingTorus_hasUniformExpansion_proved`). This is carried to the given surface
and mapping torus by `Gauge.exists_asymptotic_expansion_mappingTorus_of_strongKirbyLevels`; the
roots of the levels are strong Kirby levels by `WRT.Lie.isStrongKirbyLevel_of_isWRTRoot`, and there
the invariant of the Kirby colour is a constant times a power of `𝒟` times Witten's, which changes
only `b_j`, `d_j` and `a_j^l`. -/
theorem exists_asymptotic_expansion_quantumInvariant_mappingTorus_proved
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (f : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S) (hf : oS.Preserves oS f)
    (hfin : ∃ m : ℕ, 1 ≤ m ∧ ∀ x, f^[m] x = x)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (p : S × ℝ → M)
    (hp : Manifold3.IsMappingTorusQuotient (𝓡 3) f p)
    (hpo : (oS.prod Manifold3.realLineOrientation).Preserves o p)
    (n : ℕ) (hn : 2 ≤ n)
    (C : QuantumGroup.CartanDatum (Fin (n - 1))) (hC : C.cartan = CartanMatrix.A (n - 1))
    (hCs : C.IsSimple) :
    (∀ k : ℕ, 1 ≤ k → ∃ z : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
      (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))) M o z) ∧
    ∃ (N : ℕ) (q : Fin (N + 1) → ℝ), q 0 = 0 ∧
      Function.Injective (fun j => (q j : AddCircle (1 : ℝ))) ∧
      Set.range (fun j => (q j : AddCircle (1 : ℝ))) =
        flatChernSimonsValues o (Matrix.specialUnitaryGroup (Fin n) ℂ) ∧
      ∀ Z : ℕ → ℂ,
        (∀ k : ℕ, 1 ≤ k → WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))) M o (Z k)) →
        ∃ (d : Fin (N + 1) → ℤ) (b : Fin (N + 1) → ℂ) (a : Fin (N + 1) → ℕ → ℂ),
          ∀ L : ℕ,
            (fun k : ℕ => Z k - ∑ j, Complex.exp (2 * Real.pi * Complex.I * k * q j) *
                (((k : ℝ) ^ ((d j : ℝ) / 2) : ℝ) : ℂ) * b j *
                (1 + ∑ l ∈ Finset.Icc 1 L, a j l * (((k : ℝ) ^ (-(l : ℝ) / 2) : ℝ) : ℂ)))
              =O[Filter.atTop] fun k : ℕ => (k : ℝ) ^ ((⨆ j, (d j : ℝ) / 2) - (L + 1) / 2) :=
  exists_asymptotic_expansion_mappingTorus_of_strongKirbyLevels oS g hS hg f hf hfin o p hp hpo n
    hn C hC hCs fun _ => WRT.Lie.isStrongKirbyLevel_of_isWRTRoot hCs

end Gauge

end
