/-
Menasco's hyperbolicity theorem from the hyperbolisation of Haken manifolds bounded by tori.
-/
import Canon.Bridge.Proofs.Knot.Menasco.BundleExclusion
import Canon.Bridge.Proofs.Knot.Menasco.HyperbolicityInput
import Canon.Bridge.Proofs.Knot.Menasco.NotNecklace
import Canon.Knot.Hyperbolic
import Canon.Knot.PrimeLink

/-!
# Prime alternating links are hyperbolic, given hyperbolisation

A prime non-split alternating link that is no two-strand torus link has a code that is no necklace
of bigons.  Its exterior is then algebraically atoroidal and neither of the two interval bundles,
so the hyperbolisation theorem gives its complement a hyperbolic structure.

## Main results

* `Knot.Link.isHyperbolic_of_isAlternating_of_hyperbolisation`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Knot.Link

/-- **Reduction of Menasco's hyperbolicity theorem.**  If hyperbolisation holds for manifolds
bounded by tori, a prime non-split alternating link that is no two-strand torus link is
hyperbolic. -/
theorem isHyperbolic_of_isAlternating_of_hyperbolisation
    (hyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
      [CompactSpace M] [ConnectedSpace M],
      Manifold.IsOrientableB (𝓡∂ 3) M → Manifold3.IsIrreducible M →
      Manifold3.HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
      Manifold3.IsPi1Injective (TopManifold.boundary 3 M) → ∀ x : M,
      (∀ H : Subgroup (FundamentalGroup M x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K) →
      Nonempty (M ≃ₜ (Circle × Circle) × unitInterval) ∨
        (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
          Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
        Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)
    {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hL : L.IsAlternating)
    (hs : ¬L.IsSplitLink) (hp : L.toSphere.IsPrime) (ht : ¬L.toSphere.IsTwoStrandTorusLink) :
    L.toSphere.IsHyperbolic := by
  obtain ⟨hu, D, o, hD, hc, hr, ha, hpD, d₀, hN⟩ := L.exists_diagram_not_isNecklace hn hL hs hp ht
  obtain ⟨T⟩ := Tube.nonempty_sphere L.toSphere
  have := T.connectedSpace_exterior_link
  obtain ⟨x⟩ : Nonempty ↥T.exterior := inferInstance
  exact isHyperbolic_of_exterior_hyperbolisation hyp hn hs hu T x
    (fun H hH => T.exists_mem_peripheralStructureB_of_isAlternating hn hs hu hD hc hr ha hpD hN
      x H hH)
    (not_nonempty_iff.2 (Tube.isEmpty_homeomorph_torusProduct_of_not_isNecklace hD hc hr ha hpD d₀
      hN T))
    fun ⟨_, _, p, hF, hp'⟩ => T.not_isIBundle_exterior_of_isNonorientableOfGenus hF p hp'

end Knot.Link

end
