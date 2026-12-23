/-
A good path near a path without discs of low index keeps the counts of its regular classes.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Continuation
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.GoodPaths
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Proofs.Finiteness
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Proofs.LowPersistence
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Proofs.RegularCounts

/-!
# A good path near a path without discs of low index

On a valid diagram with numbered pairs, let every disc of a path of the data in a class of index at
most zero be constant.  Good paths are dense, so arbitrarily near there is one with as many discs
in every class of index one all whose discs at the first path are regular (Manolescu, Ozsváth and
Sarkar, Section 2).

## Main results

* `FloerAnalysis.Link.LinkPointed.exists_isGood_mem_nhds_generic`: the good path.
-/

open Set Filter Function Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k}

/-- **A good path near a path without discs of low index.**  If all discs of the path `J₀` of
the data in classes of index at most zero are constant, then in every neighbourhood of it a good
path with a given generic property has as many discs, finitely many, in every class of index one
all whose discs at `J₀` are regular. -/
theorem exists_isGood_mem_nhds_generic [Fact (1 ≤ (3 : ℝ≥0∞))] (hP : P.IsValid comp)
    (A : AnalyticData P.D)
    {R : P.Path → Prop} (hR : A.HoldsForGenericPath R)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ) (SymmetricProductSpace P.D.Surface P.D.d)}
    (hJ₀ : A.IsPath J₀)
    (hlow : ∀ (x y : P.D.Generator)
      (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ → μ ≤ 0 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J₀ (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ, ∀ z z', u z = u z')
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ) (SymmetricProductSpace P.D.Surface P.D.d))}
    (hO : O ∈ 𝓝 J₀) :
    ∃ K ∈ O, IsGood P A K ∧ R K ∧ ∀ (x y : P.D.Generator)
      (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1),
      IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ 1 →
      (∀ u ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J₀ (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ, TR.IsRegularDisc 3 J₀ (torus (range ∘ P.D.lower))
          (torus (range ∘ P.D.upper)) x.1 y.1 u) →
      (unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J₀ (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) K (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) K (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ).ncard =
      (unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J₀ (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ).ncard := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨M, L, hM⟩ := hP.gradings
  have hev := A.eventually_forall_ncard_eq_of_regular_class hJ₀ hP.isAdmissible
    hM.maslovDifference_eq
    (fun x y φ v hv ⟨z, z', hne⟩ μ hμ => by
      by_contra hlt
      exact hne (hlow x y φ μ hμ (by omega) v hv z z'))
    hp ENNReal.ofNat_ne_top
  obtain ⟨U, hU, hUE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  obtain ⟨G, -, hG, hGP⟩ := A.toNearlySymmetricData.holdsForGenericPath_forall (ι := Bool)
    (P := fun i => cond i (IsGood P A) R) (Bool.forall_bool.2 ⟨hR, P.holdsForGenericPath_isGood A⟩)
  have h0 : J₀ ∈ nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
      {F | IsNearlySymmetric (range ∘ P.D.lower) (range ∘ P.D.upper) A.marked A.nearDiagonal
        A.metric F} := A.toNearlySymmetricData.nearlySymmetricPaths_eq ▸ hJ₀
  obtain ⟨K, ⟨hKO, hKU⟩, hKG⟩ := mem_closure_iff_nhds.1 (hG ⟨J₀, h0⟩) (Subtype.val ⁻¹' (O ∩ U))
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem hO hU))
  obtain ⟨⟨hK, hreg⟩, hRK⟩ := And.intro (hGP K hKG true) (hGP K hKG false)
  have hTR := AnalyticData.moduli_of_isMinusRegular hp ENNReal.ofNat_ne_top
    (A.hasDiscIndex hp ENNReal.ofNat_ne_top) hK hreg
  refine ⟨K.1, hKO, ⟨hK, hreg⟩, hRK, fun x y φ hμ hφ => ?_⟩
  obtain ⟨hfin, hcard⟩ := hUE ⟨hKU, hK⟩ x y φ hμ hφ
  exact ⟨hfin, A.finite_unparametrizedModuli_of_sum hK hTR hM.maslovDifference_eq hμ, hcard⟩

end FloerAnalysis.Link.LinkPointed

end
