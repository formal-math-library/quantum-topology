/-
Signs of single discs in nice diagrams near the complex structure.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NiceCounts
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.PolygonCounts

/-!
# Signs of the discs of a nice diagram

In a nice diagram every disc of index one without basepoints near the complex structure has the
sign of the polygon that is its domain.

## Main results

* `FarFloer.Sutured.eventually_diskSign_eq_polygonSign`: the signs.
-/

open Set Metric Filter Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open Based

variable {P : BasedDiagram}

/-- **A disc near the complex structure has the sign of its polygon.** -/
theorem eventually_diskSign_eq_polygonSign (A : AnalyticData P)
    (hnice : Manifold3.IsNiceDiagram (univ : Set P.Surface) P.lower P.upper (range P.w))
    (x y : P.Generator) (f : P.Surface → ℤ) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d),
      ∀ φ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1, IsHatClass P x y φ →
        IsDomain (range ∘ P.lower) (range ∘ P.upper) φ f →
        ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) K (TR.lowerTorus P) (TR.upperTorus P)
          x.1 y.1 φ, ∀ o : Systems A,
          o.diskSign (x := x) (y := y) K φ O = polygonSign A o x y f := by
  by_cases h : ∃ φ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1,
      IsHatClass P x y φ ∧ IsDomain (range ∘ P.lower) (range ∘ P.upper) φ f ∧
        ∀ q ∈ offCurves (range ∘ P.lower) (range ∘ P.upper), 0 ≤ f q
  · obtain ⟨φ₀, hφ₀, hdom₀, hpos⟩ := h
    have hw : ∀ m, f (P.w m) = 0 := fun m =>
      ((hdom₀ _ (P.w_notMem m) 0).1 ((hφ₀.2 m 0).2 rfl)).symm
    have hpoly := Cells.isEmptyPolygon_of_index_one hnice hdom₀ hw hpos
      (P.maslovIndex_eq_measures x y ((hφ₀.1 1).2 rfl) hdom₀) rfl
    obtain ⟨ψ, -, -, hev⟩ := eventually_classSum_eq_polygonSign A hdom₀ hφ₀
      (Cells.hasNoFlatDomainsBelow_of_isNiceDiagram hnice f) hpoly
    filter_upwards [hev, eventually_hasPolygonCounts A hnice] with K hK hcount φ hφ hdom O hO o
    obtain rfl : φ = ψ := by_contra fun hne => by
      rw [hK.1 φ hdom hne] at hO
      exact hO
    obtain ⟨Q, hQ⟩ := ncard_eq_one.1 ((hcount x y φ ((hdom.isWFree_iff P.w_notMem).2 hw)
      ((hφ.1 1).2 rfl)).1 f hdom hpoly)
    have hmem : ∀ R ∈ unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) K (TR.lowerTorus P)
        (TR.upperTorus P) x.1 y.1 φ, R = Q := fun R hR => hQ.le (mem_iUnion₂.2 ⟨φ, hdom, hR⟩)
    rw [← hK.2 o, eq_singleton_iff_unique_mem.2 ⟨hO, fun R hR =>
      (hmem R hR).trans (hmem O hO).symm⟩, finsum_mem_singleton]
  · obtain ⟨G, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
    filter_upwards [eventually_mem_nhdsWithin] with K hK φ hφ hdom O ⟨u, hu, _⟩ o
    obtain ⟨g, hg, hpos⟩ := exists_nonneg_isDomain (fun i => (P.isClosed_circles i).1)
      (fun i => (P.isClosed_circles i).2) A.meetsEveryRegion hV hBV hK.2.1 hu
    exact absurd ⟨φ, hφ, hdom, fun q hq => hdom.eqOn hg hq ▸ hpos q hq⟩ h

end FarFloer.Sutured

end
