/-
Proof of the disc counts in nice diagrams.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Statements
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Assembly
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.ModelOrbit
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Parity
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape

/-!
# Disc counts in nice diagrams, proved

At the complex structure of the symmetric product an empty bigon or square carries one regular
orbit, the parity of the orbits is the same at all regular paths, and a domain of index one of a
holomorphic disc is an empty bigon or square.

## Main results

* `FloerAnalysis.counts_in_nice_diagrams_proved`: the theorem.
-/

open HeegaardFloer
open scoped Manifold ContDiff ENNReal

namespace FloerAnalysis

-- The statement's imports find the norm of `ℂ` through `NormedField`; elaborate to the same term.
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 3000] Real.normedCommRing

/-- The disc counts in a nice diagram, for polygon domains without a condition at the basepoints;
for the classes counted, which avoid the basepoints, that condition holds by itself.

Sarkar–Wang, Theorem 3.3 and Theorem 3.4.  The shape of a positive domain of index one is
`Cells.isEmptyPolygon_of_index_one`, from the index formula; the count at the complex structure is
`NICE.ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon`, from a conformal map of the polygon in
place of the Riemann mapping theorem on the covering surface; the passage to a generic path is
`NICE.finite_and_ncard_mod_two_eq`, by a generic family joining two regular paths;
`NICE.holdsForGenericPath_counts` assembles them.  Departure: no cylindrical reformulation; the
discs are treated in the symmetric product and counted modulo two. -/
theorem counts_in_nice_diagrams_polygonDomain (D : PointedDiagram) (A : AnalyticData D)
    (hnice : Manifold3.IsNiceDiagram (Set.univ : Set D.Surface) D.lower D.upper (Set.range D.w)) :
    A.HoldsForGenericPath fun J =>
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
      IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ →
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
        (∀ f, IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f →
            (IsPolygonDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) 2 x.1 y.1 f) →
          (¬ (D.genus = 2 ∧ D.k = 1) →
            Odd (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
              (torus (Set.range ∘ D.upper)) x.1 y.1 φ).ncard) ∧
          Odd (⋃ (ψ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
              x.1 y.1) (_ : IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
              (torus (Set.range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f ∧
            (IsPolygonDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
            (torus (Set.range ∘ D.upper)) x.1 y.1 φ = ∅) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hindex : TR.HasDiscIndex A 3 := TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)
  exact NICE.holdsForGenericPath_counts A hp hp' hindex
    (fun x y f _ h => NICE.ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon A hp hp' hindex h)
    (fun J J' hJ hJ' x y φ hw hμ => NICE.finite_and_ncard_mod_two_eq A
      (Cells.hasNoFlatDomains_of_isNiceDiagram hnice) hp hp' J J' hJ hJ'
      x y φ hw hμ)
    (fun _ _ _ _ hf hpos hw hi => Cells.isEmptyPolygon_of_index_one hnice hf hpos hw hi)

/-- **Disc counts in nice diagrams**, proved.

Route: Sarkar–Wang, Theorem 3.3 and Theorem 3.4, as `counts_in_nice_diagrams_polygonDomain`; a
polygon that is the domain of the class counted avoids the basepoints, as the class does. -/
theorem counts_in_nice_diagrams_proved (D : PointedDiagram) (A : AnalyticData D)
    (hnice : Manifold3.IsNiceDiagram (Set.univ : Set D.Surface) D.lower D.upper (Set.range D.w)) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    A.HoldsForGenericPath fun (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) =>
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
      IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ →
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
        (∀ f, IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f →
            (IsEmptyPolygon (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w 1 x.1 y.1 f ∨
              IsEmptyPolygon (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w 2 x.1 y.1 f) →
          (¬ (D.genus = 2 ∧ D.k = 1) →
            Odd (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
              (torus (Set.range ∘ D.upper)) x.1 y.1 φ).ncard) ∧
          Odd (⋃ (ψ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
              x.1 y.1) (_ : IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
              (torus (Set.range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f ∧
            (IsEmptyPolygon (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w 1 x.1 y.1 f ∨
              IsEmptyPolygon (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
            (torus (Set.range ∘ D.upper)) x.1 y.1 φ = ∅) := by
  obtain ⟨G, hGδ, hdense, hG⟩ := counts_in_nice_diagrams_polygonDomain D A hnice
  refine ⟨G, hGδ, hdense, fun J hJ x y φ hw hμ => ?_⟩
  obtain ⟨hodd, hempty⟩ := hG J hJ x y φ hw hμ
  refine ⟨fun f hf hp => hodd f hf (hp.imp And.left And.left), fun hno => hempty ?_⟩
  rintro ⟨f, hf, hp⟩
  exact hno ⟨f, hf, hp.imp (fun h => ⟨h, φ, hf, hw⟩) fun h => ⟨h, φ, hf, hw⟩⟩

end FloerAnalysis
