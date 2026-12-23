/-
The leading term for Seifert fibred manifolds, assembled from its pieces.
-/
import Canon.Bridge.Proofs.WRT.WittenValueUnique
import Canon.Gauge.AsymptoticExpansion.Statements
import Canon.Lemmas.Gauge.DisjointUnion
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Semiclassical
import Canon.Bridge.Proofs.Gauge.TorsionExistence.Existence

/-!
# The leading term for Seifert fibred manifolds, from its pieces

The values of Witten's invariant and the torsions exist for every closed oriented manifold whose
flat connections are rigid. So the statement for Seifert fibred manifolds follows from the
classification of the irreducible flat connections by the classes of the surgery data, their three
numbers, the existence of spectral flows and the asymptotics of the invariant in these data.

## Main results

* `Gauge.SeifertLeadingTerm.semiclassical_clauses`: the three clauses.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertLeadingTerm

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The three clauses of the leading term, from the classification and the three numbers of the
flat connections, the existence of spectral flows and the asymptotics of the invariant. -/
theorem semiclassical_clauses (p : Fin 3 → ℕ) (q : Fin 3 → ℤ)
    (o : Manifold.Orientation (𝓡 3) M)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    {Rel : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) → ℕ × (Fin 3 → ℕ) → Prop}
    (hH1 : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      Subsingleton (A.twistedCohomology 1))
    (hex : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → ∃ i : ZMod 8, IsSpectralFlow g o A i)
    (hclass : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible → ∃ d ∈ classes p q, Rel A d)
    (hsurj : ∀ d ∈ classes p q, ∃ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ A.IsIrreducible ∧ Rel A d)
    (hinj : ∀ A A' : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible → A'.IsFlat → A'.IsIrreducible →
      ∀ d ∈ classes p q, Rel A d → Rel A' d → GaugeEquivalent A A')
    (hgauge : ∀ A A' : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A'.IsFlat → GaugeEquivalent A A' →
      ∀ d ∈ classes p q, ∀ d' ∈ classes p q, Rel A d → Rel A' d' → d = d')
    (hcs : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible → ∀ d ∈ classes p q, Rel A d →
        ∃ n : ℤ, chernSimons o A = (csValue p q d + n : ℝ))
    (htau : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible → ∀ d ∈ classes p q, Rel A d →
      ∀ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
        (h : ∀ j, Module.Basis (Fin 0) ℝ (A.twistedCohomology j)) (t : ℝ),
        IsReidemeisterTorsion A B h t → Real.sqrt t = amplitude p d)
    (hflow : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible → ∀ d ∈ classes p q, Rel A d →
      ∀ i : ZMod 8, IsSpectralFlow g o A i → (i.val : ℤ) ≡ flowValue p q d [ZMOD 4])
    (hF : ∀ F : ℕ → ℂ, (∀ k : ℕ, 1 ≤ k → WRT.IsWittenValue (k + 2) M o (F k)) →
      Tendsto (fun k : ℕ => F k - 1 / 2 * Complex.exp (-3 * Real.pi * Complex.I / 4) *
        ∑ d ∈ classes p q, summand p q d (k + 2)) atTop (nhds 0)) :
    (∀ k : ℕ, 1 ≤ k → ∃ z : ℂ, WRT.IsWittenValue (k + 2) M o z) ∧
    (∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible →
        (∃ i : ZMod 8, IsSpectralFlow g o A i) ∧
          ∃ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)) (t : ℝ),
            IsReidemeisterTorsion A B h t) ∧
    ∀ S : Set (Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      (∀ A ∈ S, A.IsFlat ∧ A.IsIrreducible) →
      (∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
        A.IsFlat → A.IsIrreducible → ∃! B, B ∈ S ∧ GaugeEquivalent A B) →
      ∀ F : ℕ → ℂ, (∀ k : ℕ, 1 ≤ k → WRT.IsWittenValue (k + 2) M o (F k)) →
      ∀ sf : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) → ZMod 8,
        (∀ A ∈ S, IsSpectralFlow g o A (sf A)) →
      ∀ τ : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) → ℝ,
        (∀ A ∈ S, ∃ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)),
          IsReidemeisterTorsion A B h (τ A)) →
        Filter.Tendsto
          (fun k : ℕ => F k - 1 / 2 * Complex.exp (-3 * Real.pi * Complex.I / 4) *
            ∑ᶠ A ∈ S,
              Complex.exp (2 * Real.pi * Complex.I * chernSimons o A * (k + 2)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((sf A).val : ℂ) / 4) *
              (Real.sqrt (τ A) : ℂ))
          Filter.atTop (nhds 0) := by
  refine ⟨fun k hk => ?_, fun A hA hirr => ⟨hex A hA, ?_⟩, fun S hS huniq F hZ sf hsf τ hτ => ?_⟩
  · exact (WRT.IsWittenValue.existsUnique finrank_euclideanSpace_fin (Nat.add_le_add_right hk 2)
      o).exists
  · obtain ⟨h, t, -, ht⟩ := exists_isReidemeisterTorsion ⟨o⟩ hA hirr (hH1 A hA)
    exact ⟨_, h, t, ht⟩
  · exact tendsto_sub_semiclassical p q o g hclass hsurj hinj hgauge
      (fun A _ => ⟨_, GaugeTransformation.one_carries A⟩) hcs htau hflow (hF F hZ) hS huniq hsf hτ

end Gauge.SeifertLeadingTerm

end
