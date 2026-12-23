/-
The asymptotic expansion of the quantum invariants of mapping tori of finite order.
-/
import Canon.Bridge.Proofs.Gauge.ChernSimonsValues
import Canon.Bridge.Proofs.Gauge.MappingTorusTransfer
import Canon.Bridge.Proofs.QuantumInvariant.UniformExpansion
import Canon.Bridge.Proofs.QuantumLie.ClosureValue
import Canon.Bridge.Proofs.QuantumLie.LevelScalar
import Canon.Bridge.Proofs.QuantumLie.TypeA
import Canon.Bridge.Proofs.ReshetikhinTuraev.Surgery
import Canon.Gauge.AsymptoticExpansion.Statements
import Canon.Lemmas.QuantumInvariant.LevelOneSimple
import Canon.Other.Proofs.QuantumInvariant.AsymptoticExpansion.Proofs

/-!
# The expansion for mapping tori of finite order, from strong Kirby levels

The statement for mapping tori of finite order, given that at the roots of the other part of the library the
Kirby colour of type `A` is a strong Kirby colour.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Filter

namespace Gauge

/-- The expansion for mapping tori of finite order, given the strong Kirby levels of type `A`.

Route: the theorem for the `SU(n)` invariant in Witten's normalisation
(`Canon.finiteOrderMappingTorus_hasUniformExpansion_proved`), carried to copies of the surface and
the mapping torus in the lowest universe; at the root of a level the invariant of the Kirby
colour is that invariant times a constant and a power of `𝒟`, whose expansion multiplies the
other one. -/
theorem exists_asymptotic_expansion_mappingTorus_of_strongKirbyLevels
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
    (hCs : C.IsSimple)
    (hlev : ∀ ζ : ℂˣ, C.toOther.IsWRTRoot ζ → WRT.Lie.IsStrongKirbyLevel C (ζ : ℂ)) :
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
              =O[Filter.atTop] fun k : ℕ => (k : ℝ) ^ ((⨆ j, (d j : ℝ) / 2) - (L + 1) / 2) := by
  obtain ⟨m, hm, hfm⟩ := hfin
  obtain ⟨T, f', X, Ψ, hT, hf', hm', hΨ, hX⟩ := hp.exists_finiteOrder_other hS hf hfm hpo
  have : ConnectedSpace T.carrier := hT.connectedSpace
  have : ConnectedSpace X.carrier := hX.connectedSpace
  obtain ⟨hex, N, qc, hqinj, hq0, hqr, hexp⟩ :=
    Canon.finiteOrderMappingTorus_hasUniformExpansion_proved hT hg f' hf' hm hm' X hX n hn
  obtain ⟨m₀, rfl⟩ : ∃ m₀, n = m₀ + 1 := ⟨n - 1, by omega⟩
  have : NeZero m₀ := ⟨by omega⟩
  obtain rfl : C = QuantumGroup.CartanDatum.typeA m₀ := hCs.eq_typeA hC
  have hz' : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I /
      (2 * (QuantumGroup.CartanDatum.typeA m₀).rootLengthRatio *
        (QuantumGroup.CartanDatum.typeA m₀).index *
          (k + (QuantumGroup.CartanDatum.typeA m₀).dualCoxeterNumber))) =
      Canon.CartanDatum.suLevelRoot (m₀ + 1) k :=
    fun k => QuantumGroup.CartanDatum.exp_level_typeA hCs k
  have hroot : ∀ k, (Canon.CartanDatum.typeA m₀).IsWRTRoot
      (Canon.CartanDatum.suLevelRoot (m₀ + 1) k) := fun k => by
    rw [← Canon.CartanDatum.shiftedLevelRoot_typeA]
    exact Canon.CartanDatum.TypeA.isNormalisedSimple.isWRTRoot_kirbyLevelRoot
      (Dvd.intro _ rfl) (Canon.CartanDatum.le_shiftedLevel k)
  have hval : ∀ (k : ℕ) (z : ℂ),
      WRT.Lie.IsValue (QuantumGroup.CartanDatum.typeA m₀)
        (Canon.CartanDatum.suLevelRoot (m₀ + 1) k : ℂ) M o z →
      X.IsLieWRTInvariant (Canon.CartanDatum.typeA m₀)
        (Canon.CartanDatum.suLevelRoot (m₀ + 1) k) z := by
    rintro k z ⟨hk, N, ρ, col, w₀, l, w, hmod, hs, rfl⟩
    obtain ⟨hp₁, hn₁, -⟩ := (WRT.Lie.isStrongKirbyLevel_iff.1 hk).2.2.2 N ρ col w₀ hmod
    obtain ⟨F, hF, hy⟩ := WRT.Lie.exists_isKirbyColourValue_surgeryValue hmod hCs.2.2 hp₁ hn₁ hs
      (T := X) ⟨Ψ, hΨ⟩
    rw [QuantumGroup.CartanDatum.toOther_typeA] at hy
    exact ⟨hroot k, (hroot k).2.1.2, F, hF, hy⟩
  obtain ⟨K, ν, hKν⟩ := X.exists_lieWRTInvariant_eq_wittenSUInvariant hn
  obtain ⟨r, hr0, hr⟩ := Canon.exists_real_representatives hq0
  refine ⟨fun k _ => ?_, N, r, hr0, ?_, ?_, fun Z hZ => ?_⟩
  · obtain ⟨l, w, hw⟩ := Braid.exists_isClosureSurgery
      (Manifold.Orientation.ofOther X.orientation)
    obtain ⟨N, ρ, col, w₀, hmod⟩ := WRT.Lie.exists_isColourModule _ hCs.1
      (Canon.CartanDatum.suLevelRoot (m₀ + 1) k)
    rw [hz']
    exact ⟨_, hlev _ (QuantumGroup.CartanDatum.toOther_typeA (m := m₀) ▸ hroot k),
      N, ρ, col, w₀, l, w, hmod,
      hw.of_diffeomorphic ⟨Ψ.symm, hΨ.diffeomorph_symm⟩, rfl⟩
  · simp only [hr]
    exact hqinj
  · rw [flatChernSimonsValues_eq_other hn Ψ hΨ, show (fun j => (r j : AddCircle (1 : ℝ))) = qc from
      funext hr]
    exact Set.ext hqr
  · choose z hz using fun k => (X.existsUnique_isWittenSUInvariant hn k).exists
    obtain ⟨d, b, a, hd, hu⟩ := hexp z fun k _ => hz k
    refine Canon.HasUniformExpansion.exists_isBigO_levelScale_inv_pow_mul hn hr hd hu K (1 + ν) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact hKν k (Z k) (z k) (hval k _ (hz' k ▸ hZ k hk)) (hz k)

end Gauge

end
