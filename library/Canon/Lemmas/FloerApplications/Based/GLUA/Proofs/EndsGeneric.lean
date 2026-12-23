/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.GLUA.Proofs.EndsInputs
import Canon.Lemmas.FloerApplications.Based.GLUB.DiagramOrbitChart
import Canon.Lemmas.FloerApplications.Based.TR.Proofs.GenericRegularity
import Canon.Lemmas.FloerAnalysis.GLUA.Proofs.EndsGeneric

/-!
# The ends at a generic path, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.GLUA.Proofs.EndsGeneric`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FarFloer.Based.GLUA

open FloerAnalysis
open FloerAnalysis.GLUA

open FarFloer.Based.GLUB (BrokenPair)
open FloerAnalysis.GLUB (IsGluable)

variable {D : BasedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The ends of the classes of index two at a path all whose non-constant discs are regular, from
the index of the linearised discs and gluing. -/
theorem exists_compactification_of_regular (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : TR.HasDiscIndex A p) {J : A.PathsOf}
    (hreg : ∀ x y u, TR.IsDisc A J x y u → (∃ c c', u c ≠ u c') →
      TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (TR.upperTorus D) (TR.lowerTorus D) e)
    (x z : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (h2 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2)
    (hglue : ∀ b : BrokenPair D J.1 φ, ∀ u₁ ∈ b.2.2.2.1.1, ∀ u₂ ∈ b.2.2.2.2.1,
      IsGluable 𝓘(ℝ, Fin D.d → ℂ) J.1 φ e u₁ u₂) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (_ : ChartedSpace (EuclideanHalfSpace 1) P),
      Nonempty (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 z.1 φ ≃ₜ ↥((𝓡∂ 1).interior P)) ∧
        Nonempty (↥((𝓡∂ 1).boundary P) ≃ BrokenPair D J.1 φ) :=
  exists_compactification_of_transversality
    (fun x y φ => TR.moduli_of_regular hp hp' hindex (TR.hasSmoothDiscs A) hreg x y φ)
    A J.2 T x z φ hfree h2
    (GLUB.exists_chart_of_index_two hp hp' hindex (TR.hasSmoothDiscs A x z J) h2 fun u hu => by
      obtain ⟨hd, hc⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
      exact hreg x z u hd (exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
        D.crosses x.2 h2 (by norm_num) hd.1 hc))
    hglue

/-- **The ends at a generic path.**  If the linearised discs are Fredholm of the Maslov index and
at a path all whose non-constant discs are regular the broken pairs of index two can be glued,
then for a generic path the orbit space of every `w`-free class of index two is the interior of a
compact one-manifold with boundary in bijection with its broken pairs. -/
theorem holdsForGenericPath_exists_compactification (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : TR.HasDiscIndex A p)
    (hglue : ∀ J : A.PathsOf,
      (∀ x y u, TR.IsDisc A J x y u → (∃ c c', u c ≠ u c') →
        TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u) →
      ∀ {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)},
        IsStripTarget (E := Fin D.d → ℂ) (TR.upperTorus D) (TR.lowerTorus D) e →
        ∀ (x z : D.Generator)
          (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1),
          IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 →
            ∀ b : BrokenPair D J.1 φ, ∀ u₁ ∈ b.2.2.2.1.1, ∀ u₂ ∈ b.2.2.2.2.1,
              IsGluable 𝓘(ℝ, Fin D.d → ℂ) J.1 φ e u₁ u₂) :
    A.HoldsForGenericPath fun J => ∀ (x z : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 →
        ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
          (_ : ChartedSpace (EuclideanHalfSpace 1) P),
          Nonempty (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D)
              (TR.upperTorus D) x.1 z.1 φ ≃ₜ ↥((𝓡∂ 1).interior P)) ∧
            Nonempty (↥((𝓡∂ 1).boundary P) ≃ BrokenPair D J φ) := by
  refine TR.holdsForGenericPath_regularDiscs A hp hp' hindex fun J hreg x z φ hfree h2 => ?_
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  exact exists_compactification_of_regular hp hp' hindex hreg T x z φ hfree h2
    (hglue J hreg T x z φ hfree h2)

end FarFloer.Based.GLUA
