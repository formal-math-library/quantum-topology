/-
The square of the minus differential of a diagram with any number of basepoints is a combination
of the variables on the diagonal.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.PairGluable
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.UnmarkedSquare
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.SquareZeroPath
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity

/-!
# The square of the minus differential with any number of basepoints

Let an admissible diagram have a function `M` of the generators with `μ - 2 ∑ n_w` the difference
of its values at the ends of every class.  At a regular path there are finitely many discs of
index one, whatever their multiplicities at the basepoints, and discs of index two between
distinct generators do not bubble, so their broken pairs are even: the terms of the square of the
minus differential off the diagonal vanish (Manolescu, Ozsváth and Sarkar, Section 2).

## Main results

* `FloerAnalysis.Link.natCard_brokenPair_eq_zero_of_ne`: evenness off the diagonal.
-/

open Set Metric HeegaardFloer
open FloerAnalysis.Grid (moveBasepoints)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

variable {D : PointedDiagram}

/-- **The broken pairs of a class of index two between distinct generators are even** at a
regular path. -/
theorem natCard_brokenPair_eq_zero_of_ne (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : D.IsAdmissible) {J : A.PathsOf}
    (hreg : D.IsMinusRegular p J.1)
    {M : D.Generator → ℤ}
    (hM : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
      (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i)) →
          M x - M y = maslovDifference μ nw)
    {x z : D.Generator} (hxz : x ≠ z)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1}
    (h2 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2) :
    (Nat.card (MinusDifferential.BrokenPair D J.1 φ) : ZMod 2) = 0 := by
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := D.finite_generator
  have hindex : TR.HasDiscIndex A p := TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)
  have hTR := AnalyticData.moduli_of_isMinusRegular hp hp' hindex J.2 hreg
  have hfin := A.finite_indexOneDiscs_of_sum hp hp' J.2 hreg hadm hM
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  have hreg' : ∀ {a b : D.Generator}
      {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1} {μ : ℤ},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → μ ≠ 0 →
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) a.1 b.1 ψ,
        TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 v := by
    intro a b ψ μ hμ h0 v hv
    obtain ⟨hd, hc⟩ := TR.mem_moduliSpace_iff_isDisc.1 hv
    exact A.isRegularDisc_of_isMinusRegular J.2 hreg hd
      (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses a.2 hμ
        h0 hd.1 hc)
  obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le J.2 T.contMDiff x z φ
  refine MinusDifferential.natCard_brokenPair_eq_zero_of_chains hfin
    (fun _ hq _ hr _ _ hu hne _ hμ => GLUA.one_le_index_of_transversality hTR hq hr hu hne hμ)
    T.isClosedEmbedding.isEmbedding h2 (fun u => ?_) ?_
    fun y φ₁ φ₂ hφ₁ hφ₂ hj u₁ hu₁ u₂ hu₂ => ?_
  · exact A.hasChainSubseq_of_index_sum J.2 T
      (fun a b _ _ hv hne _ hν => GLUA.one_le_index_of_transversality hTR a.2 b.2 hv hne hν)
      (fun n => (u n).2) (fun _ => h2) (fun n => hB _ (u n).2) hM (Or.inr ⟨rfl, hxz⟩)
  · exact GLUB.exists_chart_of_index_two hp hp' hindex (TR.hasSmoothDiscs A x z J) h2
      (hreg' h2 two_ne_zero)
  · exact GLUA.isGluable_of_isRegularDisc A hp hp' hindex
      (fun a b v hv => TR.hasSmoothDiscs A a b J v hv) T.isClosedEmbedding.isEmbedding
      hφ₁ hφ₂ hj hu₁ hu₂ (hreg' hφ₁ one_ne_zero u₁ hu₁) (hreg' hφ₂ one_ne_zero u₂ hu₂)

end FloerAnalysis.Link
