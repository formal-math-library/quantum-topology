/-
The Casson invariant as half the signed count of irreducible representations.
-/
import Canon.Casson.Heegaard.Proofs.FirstBoundary

/-!
# The Casson invariant as a signed count of representations

Casson's own definition counts, with signs, the conjugacy classes of irreducible
`SU(2)`-representations of the fundamental group of an oriented integral homology 3-sphere `M`.  A
Heegaard splitting of `M` is chosen; the classes are the meetings of the loci of the two
handlebodies inside the locus of the surface.  After a motion that makes the loci transverse the
signs are added up, and the Casson invariant is half of the sum.

`Casson.IsSignedCount o n` says that some choice of a splitting, of orientations that follow
Casson's conventions and of a motion gives the sum `n`.  The choices do not matter, and the
functions that satisfy the axioms of `Casson.IsCassonInvariant` are exactly those whose double is
the count.

## Main definitions

* `Casson.IsSignedCount`

## Main results

* `Casson.existsUnique_isSignedCount`: every oriented integral homology sphere has exactly one
  signed count.
* `Casson.isCassonInvariant_iff_isSignedCount`: the axioms of a Casson invariant hold exactly for
  half the signed count.
-/

open scoped Manifold ContDiff
open SU2Rep

namespace Casson

/-- The integer `n` is a signed count of the conjugacy classes of irreducible
`SU(2)`-representations of the fundamental group of the 3-manifold `M` with the orientation `o`.
There are a Heegaard splitting of `M` into handlebodies `H₁` and `H₂` of genus `g`, restriction maps
`r₁` and `r₂` from the loci of irreducible classes of the handlebodies to that of the surface,
orientations of the three loci that follow Casson's conventions, and a compactly supported isotopy
of the locus of the surface that carries the first image to a position transverse to the second;
and `n` is `(-1) ^ g` times the intersection number of the moved image with the second. -/
def IsSignedCount {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (n : ℤ) : Prop :=
  ∃ (g : ℕ) (H₁ H₂ : Set M) (hs : Manifold3.IsHeegaardSplitting g H₂ H₁) (x₀ : M)
    (hx₀ : x₀ ∈ H₂ ∩ H₁)
    (_ : HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.2⟩) (3 * g - 3))
    (_ : HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.1⟩) (3 * g - 3))
    (_ : HasTraceCharts (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩) (6 * g - 6))
    (r₁ : irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.2⟩) →
      irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩))
    (r₂ : irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.1⟩) →
      irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩))
    (o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
      (irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.2⟩)))
    (o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
      (irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.1⟩)))
    (oS : Manifold.Orientation (𝓡 (6 * g - 6))
      (irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩)))
    (ψ : ℝ → irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩)
      ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯
      irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩)),
    (∀ x, RepSpace.IsRestriction (FundamentalGroup.map ⟨Set.inclusion Set.inter_subset_right,
      continuous_inclusion Set.inter_subset_right⟩ ⟨x₀, hx₀⟩) x.1 (r₁ x).1) ∧
    (∀ x, RepSpace.IsRestriction (FundamentalGroup.map ⟨Set.inclusion Set.inter_subset_left,
      continuous_inclusion Set.inter_subset_left⟩ ⟨x₀, hx₀⟩) x.1 (r₂ x).1) ∧
    IsCassonOrientation g o H₂ H₁ x₀ hx₀ hs o₂ o₁ oS ∧
    Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ ∧
    Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (ψ 1 ∘ r₁) r₂ ∧
    n = (-1) ^ g * Manifold.intersectionNumber o₁ o₂ oS (ψ 1 ∘ r₁) r₂

/-- An integer is a signed count of an oriented integral homology sphere if and only if it is twice
the value of a Casson invariant there. -/
theorem isSignedCount_iff {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
      Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ}
    (hlam : IsCassonInvariant lam) {n : ℤ} :
    IsSignedCount o n ↔ n = 2 * lam M o hM := by
  obtain ⟨m, -, hm, hcount⟩ := heegaard_formula_proved M o hM
  rw [hm lam hlam]
  constructor
  · rintro ⟨g, H₁, H₂, hs, x₀, hx₀, _, _, _, r₁, r₂, o₁, o₂, oS, ψ, hr₁, hr₂, hor, hψ, ht, rfl⟩
    obtain ⟨s₁, s₂, _, _, _, hs₁, hs₂, -, -, -, hval⟩ := hcount g H₁ H₂ hs x₀ hx₀
    rw [eq_of_isRestriction hs₁ hr₁, eq_of_isRestriction hs₂ hr₂] at hval
    exact hval o₁ o₂ oS hor ψ hψ ht
  · rintro rfl
    obtain ⟨-, -, _, -, _, -⟩ := id hM
    obtain ⟨g, H₂, H₁, h⟩ := Bridge.exists_isSmoothHeegaardSplitting o
    have hs := h.isHeegaardSplitting
    obtain ⟨x₀, hx₀⟩ := hs.inter_nonempty
    obtain ⟨r₁, r₂, i₁, i₂, iS, hr₁, hr₂, -, ⟨o₁, o₂, oS, hor⟩, ⟨ψ, hψ, ht⟩, hval⟩ :=
      hcount g H₁ H₂ hs x₀ hx₀
    exact ⟨g, H₁, H₂, hs, x₀, hx₀, i₁, i₂, iS, r₁, r₂, o₁, o₂, oS, ψ, hr₁, hr₂, hor, hψ, ht,
      (hval o₁ o₂ oS hor ψ hψ ht).symm⟩

/-- **The signed count is well defined.**  Every oriented integral homology sphere has exactly one
signed count: it does not depend on the splitting, the orientations and the motion. -/
theorem existsUnique_isSignedCount {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃! n, IsSignedCount o n := by
  obtain ⟨-, ⟨lam, hlam⟩, -⟩ := heegaard_formula_proved M o hM
  exact ⟨2 * lam M o hM, (isSignedCount_iff hM hlam).2 rfl,
    fun n hn => (isSignedCount_iff hM hlam).1 hn⟩

/-- **The Casson invariant is half the signed count.**  An integer-valued function of oriented
integral homology spheres is a Casson invariant, in the sense of the axioms, if and only if its
double is the signed count on each of them. -/
theorem isCassonInvariant_iff_isSignedCount
    {lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
      Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ} :
    IsCassonInvariant lam ↔
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M), IsSignedCount o (2 * lam M o hM) := by
  refine ⟨fun h M _ _ _ _ o hM => (isSignedCount_iff hM h).2 rfl, fun h => ?_⟩
  obtain ⟨-, ⟨lam₀, h₀⟩, -⟩ := heegaard_formula_proved _ (Manifold.sphereOrientation 3)
    HomologySphere.isIntegralHomologySphere_unitSphere
  suffices e : @lam = @lam₀ by rwa [e]
  funext M _ _ _ _ o hM
  have := (isSignedCount_iff hM h₀).1 (h M o hM)
  omega

end Casson
