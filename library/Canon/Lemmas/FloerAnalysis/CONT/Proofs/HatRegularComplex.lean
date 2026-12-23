/-
The hat complex of an admissible diagram at a path regular for it.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.GLUA.PairGluable
import Canon.Lemmas.FloerAnalysis.GLUB.DiagramOrbitChart
import Canon.Lemmas.FloerAnalysis.HAT.PathConclusion

/-!
# The hat complex at a regular path

The ends of a class of index two that avoids the basepoints are broken pairs of index one classes
that avoid them too, so at a path regular for the hat complex they can be glued, and the hat
complex of an admissible diagram is a filtered complex with finite sums at every such path
(Ozsváth and Szabó, Theorem 4.1).

## Main results

* `FloerAnalysis.AnalyticData.exists_compactification_of_isHatRegular`: the ends.
* `FloerAnalysis.AnalyticData.hatComplex_of_isHatRegular`: the hat complex.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- At a path regular for the hat complex a disc of a class of nonzero index that avoids the
basepoints is regular. -/
theorem isRegularDisc_of_isMaslovIndex {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hJ : A.IsPath J) (hreg : D.IsHatRegular p J)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) (h0 : μ ≠ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) :
    TR.IsRegularDisc p J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  obtain ⟨hd, hc⟩ := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu
  exact isRegularDisc_of_mem_nonconstantDiscs (A := A) (hJ := hJ) hreg hfree
    ⟨hu, GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2
      hμ h0 hd.1 hc⟩

/-- **The ends at a path regular for the hat complex.**  The broken pairs over a class of index
two that avoids the basepoints bound a compact one-manifold. -/
theorem exists_compactification_of_isHatRegular (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
    (hreg : D.IsHatRegular p J) (x z : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (h2 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (_ : ChartedSpace (EuclideanHalfSpace 1) P),
      Nonempty (↥((𝓡∂ 1).boundary P) ≃ GLUB.BrokenPair D J φ) := by
  have hI := A.hasDiscIndex hp hp'
  have hsm := fun (a b : D.Generator) v hv => TR.hasSmoothDiscs A a b ⟨J, hJ⟩ v hv
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le hJ T.contMDiff x z φ
  obtain ⟨P, i₁, i₂, i₃, i₄, -, h⟩ := GLUA.exists_compactification_of_path A hJ
    (fun x y M => finite_bounded_classes A hJ x y 1 M)
    (fun _ _ _ hfree hμ => A.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ hreg hfree hμ)
    (fun q hq r hr ψ hψ v hv hne ν hν =>
      A.one_le_index_of_isHatRegular hp hp' hJ hreg (x := ⟨q, hq⟩) (y := ⟨r, hr⟩) hψ hv hne hν)
    T.isClosedEmbedding.isEmbedding x z φ hfree h2
    (fun u => A.hasChainSubseq hJ T (fun _ => hfree) (fun n => (u n).2) fun n => hB _ (u n).2)
    (GLUB.exists_chart_of_index_two (J := ⟨J, hJ⟩) hp hp' hI (hsm x z) h2 fun u hu =>
      A.isRegularDisc_of_isMaslovIndex hJ hreg hfree h2 two_ne_zero hu)
    (fun b u₁ hu₁ u₂ hu₂ => by
      have hm₁ := (GLUB.eq_setOf_isTranslate b.2.2.2.1.2 hu₁).2
      have hm₂ := (GLUB.eq_setOf_isTranslate b.2.2.2.2.2 hu₂).2
      exact GLUA.isGluable_of_isRegularDisc A (J := ⟨J, hJ⟩) hp hp' hI hsm
        T.isClosedEmbedding.isEmbedding b.2.1.2.2 b.2.2.1.2.2.1 b.2.2.1.2.2.2 hm₁ hm₂
        (A.isRegularDisc_of_isMaslovIndex hJ hreg b.2.1.2.1 b.2.1.2.2 one_ne_zero hm₁)
        (A.isRegularDisc_of_isMaslovIndex hJ hreg b.2.2.1.2.1 b.2.2.1.2.2.1 one_ne_zero hm₂))
  exact ⟨P, i₁, i₂, i₃, i₄, h⟩

/-- **The hat complex at a regular path.**  In an admissible diagram the sums of the differential
are finite, its square is zero and it keeps levels, at every path regular for the hat complex. -/
theorem hatComplex_of_isHatRegular (hp : 2 < p) (hp' : p ≠ ⊤) (hD : D.IsAdmissible)
    (hJ : A.IsPath J) (hreg : D.IsHatRegular p J) :
    (∀ x : D.Generator,
      {q : Σ y : D.Generator,
          WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w q.2 ∧
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) q.2 1 ∧
          (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 q.1.1 q.2).Nonempty}.Finite) ∧
      D.hatDifferential J ∘ₗ D.hatDifferential J = 0 ∧
      ∀ z : Finset D.Surface, D.VanishesOnPeriodic z →
        (∃ L : D.Generator → ℤ, D.IsLevel z L) ∧
        ∀ L : D.Generator → ℤ, D.IsLevel z L → ∀ x,
          ∀ y ∈ (D.hatDifferential J (Finsupp.single x 1)).support, L y ≤ L x :=
  hatComplex_of_path A.toNearlySymmetricData hJ hD
    (fun x y M => finite_bounded_classes A hJ x y 1 M)
    (fun _ _ _ hfree hμ => A.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ hreg hfree hμ)
    (A.exists_compactification_of_isHatRegular hp hp' hJ hreg)

end FloerAnalysis.AnalyticData
