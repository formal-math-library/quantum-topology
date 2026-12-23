/-
Fillings of simplicial cycles of the universal covering from fillings in a covering space.
-/
import Canon.Lemmas.Triangulation.UniversalChains.CoverHeights
import Canon.Bridge.Proofs.VirtualFibring.SingularCoefficients

/-!
# Simplicial fillings in a simply connected covering

If the singular two-cycles of a simply connected covering of a triangulated space bound, so do the
two-cycles of the simplicial chains over the group ring.  If moreover the space is compact and a
height moved by the loops of a subgroup of finite index has the property that high one-cycles that
bound bound high, then one-cycles over the group ring whose loop classes have high numbers bound
chains whose loop classes have high numbers.

* `TriangulationB.exists_mulVec_eq_of_cycles_bound`: exactness.
* `TriangulationB.exists_high_filling`: high cycles bound high chains.
-/

open Finsupp SingularSubdivision Canon
open scoped Matrix

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  {p : E → X} (hp : IsCoveringMap p) {e₀ : E} (he₀ : p e₀ = x₀)

include hp he₀ in
/-- **Exactness.**  If the singular cycles of degree `k + 1` of a simply connected covering
bound, the cycles of degree `k + 1` over the group ring are boundaries. -/
theorem exists_mulVec_eq_of_cycles_bound {k : ℕ}
    (hH : ∀ c, singularBoundary E k c = 0 → ∃ w, singularBoundary E (k + 1) w = c)
    {z : T.Simplex (k + 1) → MonoidAlgebra ℤ (FundamentalGroup X x₀)}
    (hz : T.universalBoundary γ k *ᵥ z = 0) :
    ∃ y, T.universalBoundary γ (k + 1) *ᵥ y = z := by
  obtain ⟨L, hrange, hface, hzero⟩ := T.exists_coverLifts (p := ⟨p, hp.continuous⟩) hp
    (ContinuousMap.id X) (ContinuousMap.id X) (fun _ => rfl) e₀ he₀ γ he₀
  obtain ⟨w, hw⟩ := hH (chainOfCoeff (k + 1) (T.liftSingular L (k + 1) z)) (by
    rw [singularBoundary_chainOfCoeff, ← T.liftSingular_universalBoundary γ hface, hz, map_zero,
      map_zero])
  obtain ⟨y, hy, -⟩ := T.exists_mulVec_eq_of_sbdry_eq _ e₀ he₀ γ hrange hface hzero z
    (chainCoeff (k + 2) w) (by rw [← chainCoeff_singularBoundary, hw, chainCoeff_chainOfCoeff])
  exact ⟨y, hy⟩

include hp he₀ in
/-- **High cycles bound high chains.**  The numbers of the loop classes in the filling are
arbitrarily high if those in the cycle are high enough. -/
theorem exists_high_filling [CompactSpace X] [LocallyPathConnectedSpace E]
    (N : Subgroup (FundamentalGroup X x₀)) [N.FiniteIndex] (c φ : FundamentalGroup X x₀ → ℝ)
    (hφ : ∀ g, ∀ n ∈ N, φ (g * n) = φ g + c n) (h : C(E, ℝ))
    (hequiv : ∀ g ∈ N, ∀ (x : X) (q : Path.Homotopic.Quotient x₀ x),
      h (hp.monodromy ((FundamentalGroup.toPath g).trans q) ⟨e₀, he₀⟩).1 =
        c g + h (hp.monodromy q ⟨e₀, he₀⟩).1)
    (hH : ∀ c, singularBoundary E 0 c = 0 → ∃ w, singularBoundary E 1 w = c)
    {a : ℝ} (hhigh : ∀ (R : ℝ) (c : singularChains E 1), c ∈ chainsWithin {e | R ≤ h e} 1 →
      (∃ w, singularBoundary E 1 w = c) →
      ∃ w ∈ chainsWithin {e | R - a < h e} 2, singularBoundary E 1 w = c) (r : ℝ) :
    ∃ r', ∀ z : T.Simplex 1 → MonoidAlgebra ℤ (FundamentalGroup X x₀),
      T.universalBoundary γ 0 *ᵥ z = 0 → (∀ s, ∀ g ∈ (z s).coeff.support, r' ≤ φ g) →
      ∃ y, T.universalBoundary γ 1 *ᵥ y = z ∧ ∀ s, ∀ g ∈ (y s).coeff.support, r ≤ φ g := by
  classical
  let f : C(E, X) := ⟨p, hp.continuous⟩
  obtain ⟨L, hrange, hface, hzero⟩ := T.exists_coverLifts (p := f) hp
    (ContinuousMap.id X) (ContinuousMap.id X) (fun _ => rfl) e₀ he₀ γ he₀
  obtain ⟨B, hB⟩ := T.exists_abs_sub_le_label (p := f) he₀ γ hp N c φ h hequiv hφ
  obtain ⟨A, hA⟩ := (Set.finite_range fun q : (Fin T.numVertices × Fin T.numVertices) ×
      (FundamentalGroup X x₀ ⧸ N) =>
    |φ (T.edgeLoop γ q.1.1 q.1.2 * q.2.out) - φ q.2.out|).bddAbove
  refine ⟨r + a + 2 * B + A, fun z hz hzr => ?_⟩
  set R : ℝ := r + a + B
  set cz := T.liftSingular L 1 z with hc
  have hcR : ∀ σ ∈ cz.support, Set.range σ ⊆ {e | R ≤ h e} := by
    intro σ hσ
    rw [hc, T.eq_sum_smul_single z, map_sum] at hσ
    obtain ⟨s, -, hσs⟩ := Finset.mem_biUnion.1 (support_finsetSum hσ)
    rw [map_sum] at hσs
    obtain ⟨g, hg, hσg⟩ := Finset.mem_biUnion.1 (support_finsetSum hσs)
    rw [map_smul, liftSingular_single, one_smul] at hσg
    rw [Finset.mem_singleton.1 (support_single_subset (support_smul hσg))]
    rintro _ ⟨t, rfl⟩
    obtain ⟨k, hk⟩ := T.exists_coverLabel_lift_eq (p := f) he₀ γ hrange hface hzero 1 s g t
    have h1 := hB (L 1 s g t)
    rw [hk] at h1
    have h2 : |φ (T.edgeLoop γ (s.vertex 0) (s.vertex k) *
        (QuotientGroup.mk g : FundamentalGroup X x₀ ⧸ N).out) -
          φ (QuotientGroup.mk g : FundamentalGroup X x₀ ⧸ N).out| ≤ A := hA ⟨((_, _), _), rfl⟩
    have h3 : φ (T.liftTuple γ s g k).2 - φ g = φ (T.edgeLoop γ (s.vertex 0) (s.vertex k) *
        (QuotientGroup.mk g : FundamentalGroup X x₀ ⧸ N).out) -
          φ (QuotientGroup.mk g : FundamentalGroup X x₀ ⧸ N).out := by
      set u := (QuotientGroup.mk g : FundamentalGroup X x₀ ⧸ N).out with hu
      have hn : u⁻¹ * g ∈ N := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
      have e₁ := hφ u _ hn
      have e₂ := hφ (T.edgeLoop γ (s.vertex 0) (s.vertex k) * u) _ hn
      rw [mul_inv_cancel_left] at e₁
      rw [mul_assoc, mul_inv_cancel_left] at e₂
      show φ (T.edgeLoop γ (s.vertex 0) (s.vertex k) * g) - φ g = _
      rw [e₂, e₁]
      ring
    rw [abs_le] at h1 h2
    have h4 := hzr s g hg
    change R ≤ h (L 1 s g t)
    simp only [R]
    linarith
  obtain ⟨w, hwR, hw⟩ := hhigh R (chainOfCoeff 1 cz) (chainOfCoeff_mem_chainsWithin hcR)
    (hH _ (by rw [singularBoundary_chainOfCoeff, hc, ← T.liftSingular_universalBoundary γ hface,
      hz, map_zero, map_zero]))
  obtain ⟨y, hy, hys⟩ := T.exists_mulVec_eq_of_sbdry_eq f e₀ he₀ γ hrange hface hzero z
    (chainCoeff 2 w) (by rw [← chainCoeff_singularBoundary, hw, chainCoeff_chainOfCoeff])
  refine ⟨y, hy, fun s g hg => ?_⟩
  obtain ⟨σ, hσ, hlab⟩ := hys s g (Finsupp.mem_support_iff.1 hg)
  obtain ⟨t, ht⟩ := hlab 0
  have h1 := hB (σ t)
  rw [ht] at h1
  have h2 : (T.liftTuple γ s g 0).2 = g := by simp [liftTuple, T.edgeLoop_self γ]
  have h3 : R - a < h (σ t) := range_subset_of_mem_support_chainCoeff hwR hσ ⟨t, rfl⟩
  rw [h2, abs_le] at h1
  simp only [R] at h3
  linarith

end TriangulationB
