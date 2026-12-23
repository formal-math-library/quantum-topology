/-
The proof that the ends of the moduli spaces of index two are broken pairs of index one.
-/
import Canon.FloerAnalysis.EndsIndexTwo.Statements
import Canon.Lemmas.FloerAnalysis.GLUA.PairGluable
import Canon.Lemmas.FloerAnalysis.GLUA.Proofs.EndsGeneric
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex

/-!
# The ends of the moduli spaces of index two: the proof

For a generic path every non-constant disc is regular.  At such a path the orbit space of a
`w`-free class of index two has charts on the line, its sequences subconverge or break into one
pair of discs of index one, and every such pair glues to one end.

## Main statement

* `FloerAnalysis.exists_compactification_of_index_two_proved`.
-/

open scoped Manifold ContDiff ENNReal

open Set HeegaardFloer

namespace FloerAnalysis

-- The statement finds the ring `ℂ` through `NormedField`: elaborate its type to the same term.
attribute [local instance 2000] NormedField.toNormedCommRing

/-- The ends of the moduli spaces of index two.

Route: transversality is `FloerAnalysis.TR.holdsForGenericPath_regularDiscs`, with the index of
the linearised discs from `FloerAnalysis.TR.hasDiscIndex_of_smooth`; it gives
`FloerAnalysis.TR.moduli_of_regular` and the charts on the line of
`FloerAnalysis.GLUB.exists_chart_of_index_two`.  Compactness is
`FloerAnalysis.AnalyticData.hasChainSubseq`, which leaves out spheres and degenerate discs, the
classes being `w`-free, and `FloerAnalysis.GLUA.exists_tendsto_or_isNearBroken` leaves only
breaking into two discs of index one.  Gluing, which the source quotes as usual, is
`FloerAnalysis.GLUA.isGluable_brokenPair`, from `FloerAnalysis.GLUA.exists_glued_disc` and
`FloerAnalysis.GLUA.exists_forall_eq_of_spliced`;
`FloerAnalysis.GLUB.exists_compactification_of_gluing_data` adds one boundary point for each pair.
Departures: the path is generic for all classes at once, and the compact one-manifold is
topological, glued from the orbit space and the ends. -/
theorem exists_compactification_of_index_two_proved (D : PointedDiagram) (A : AnalyticData D) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    A.HoldsForGenericPath fun (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) =>
      ∀ (x z : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 →
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : T2Space W)
          (_ : ChartedSpace (EuclideanHalfSpace 1) W),
          Nonempty (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J
            (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1 φ ≃ₜ
              ↥((𝓡∂ 1).interior W)) ∧
          Nonempty (↥((𝓡∂ 1).boundary W) ≃
            Σ (y : D.Generator)
              (φ₁ : {φ₁ : WhitneyClass (torus (range ∘ D.lower))
                  (torus (range ∘ D.upper)) x.1 y.1 //
                IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ₁ ∧
                IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₁ 1})
              (φ₂ : {φ₂ : WhitneyClass (torus (range ∘ D.lower))
                  (torus (range ∘ D.upper)) y.1 z.1 //
                IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ₂ ∧
                IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₂ 1 ∧
                juxtapose φ₁.1 φ₂ = φ}),
              ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                  (torus (range ∘ D.upper)) x.1 y.1 φ₁.1) ×
                ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                  (torus (range ∘ D.upper)) y.1 z.1 φ₂.1)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hindex := TR.hasDiscIndex_of_smooth (A := A) hp ENNReal.ofNat_ne_top (TR.hasSmoothDiscs A)
  refine GLUA.holdsForGenericPath_exists_compactification hp ENNReal.ofNat_ne_top hindex
    fun J hreg {_ _} T x z φ _ _ b => GLUA.isGluable_brokenPair A hp ENNReal.ofNat_ne_top hindex
      (fun a c v hv => TR.hasSmoothDiscs A a c J v hv) (fun a c ψ hψ u hu => ?_)
      T.isClosedEmbedding.isEmbedding b
  obtain ⟨-, hw, hq, hhol⟩ := hu
  exact hreg a c u ⟨hw, hhol⟩ (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses a.2 hψ one_ne_zero hw hq)

end FloerAnalysis
