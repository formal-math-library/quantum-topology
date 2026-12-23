/-
Chains from sequences of holomorphic discs of a pointed diagram of bounded energy.
-/
import Canon.FloerAnalysis.DiskRegularity.Proofs
import Canon.FloerAnalysis.PositivityEnergy.Proofs
import Canon.Lemmas.FloerAnalysis.CPT.DiagramDirichlet
import Canon.Lemmas.FloerAnalysis.CPT.DiagramEnergy
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain

/-!
# Compactness for the discs of a pointed diagram

For a path of nearly symmetric structures, holomorphic discs of `w`-free classes with one bound on
the Dirichlet integral have a subsequence that converges to a chain: their energy on small squares
is small, as they miss a neighbourhood of the basepoints, so their derivatives are bounded, and
they break.  The discs of one class have such a bound.

## Main results

* `FloerAnalysis.AnalyticData.hasChainSubseq`: the chain subsequence.
* `FloerAnalysis.AnalyticData.exists_dirichletIntegral_le`: the bound in one class.
* `FloerAnalysis.AnalyticData.finite_unparametrizedModuli_of_transversality`: finitely many discs
  up to translation in index one, at a path with transversality.
-/

open Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

namespace AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D)
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

/-- **Compactness for discs of a diagram.**  A sequence of holomorphic discs of `w`-free classes
between two generators with bounded Dirichlet integrals has a chain subsequence. -/
theorem hasChainSubseq (hJ : A.IsPath J) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hfree : ∀ n, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (φ n))
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B) :
    HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J u := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨F, ⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C₁, hC₁, htame⟩ := exists_forall_sum_sq_le_taming_of_path A.metric hV hdiag hg hJ
  choose _ hW hφ hhol using hu
  have hsm := fun n => (holomorphicDisk_isSmooth_and_decays_proved D A J hJ x y (φ n) (u n)
    ⟨hJ.1, hW n, hφ n, hhol n⟩).1
  have hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ s ≤ r, ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm (u n)) w‖ ^ 2) ≤ ENNReal.ofReal η := fun η hη => by
    obtain ⟨r, hr, h⟩ := A.exists_small_energy_stripForm T.contMDiff hC₁ hη
    exact ⟨r, hr, fun n z hz s hs => h J hJ (fun t ht p hp a b hab => (htame t ht p hp a b hab).2)
      x.1 y.1 (φ n) (hfree n) (u n) ⟨hJ.1, hW n, hφ n, hhol n⟩ (hsm n) z hz s hs⟩
  have hB' : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal (max B 0) :=
    fun n => (hB n).trans (ENNReal.ofReal_le_ofReal (le_max_left B 0))
  obtain ⟨C, hC⟩ := A.exists_isBoundedStrip hJ T hW hhol hsm hsmall hB'
  exact hasChainSubseq_of_isBoundedStrip T (fun q z hz z' hz' => A.tendsto_chartCoeff hJ q hz hz')
    (A.sq_apply_of_isPath hJ) (fun q hq => A.isTamedCorner_of_isPath hJ hq) (le_max_right B 0) hW hC

/-- The Dirichlet integrals of the discs of one class are bounded. -/
theorem exists_dirichletIntegral_le (hJ : A.IsPath J) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
    ∃ B : ℝ, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ,
      dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B := by
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le_proved D
  obtain ⟨B, hB⟩ := exists_forall_dirichletIntegral_le_of_finite (G := G) he (J := J)
    (Set.finite_singleton φ) fun ψ hψ => hψ ▸ (hG A J hJ x y φ).2
  exact ⟨B, fun u hu => hB φ rfl u hu⟩

/-- **Finiteness in index one.**  At a path at which the non-constant discs of the classes that
avoid the basepoints are cut out transversally, a `w`-free class of index one has finitely many discs up to translation. -/
theorem finite_unparametrizedModuli_of_transversality (hJ : A.IsPath J)
    (hTR : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ∃ μ : ℤ, (∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν ↔ ν = μ) ∧
        let M := {u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ | ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z'}
        (μ ≤ 0 → M = ∅) ∧
        (∀ n : ℕ, μ = n → T2Space M ∧ SecondCountableTopology M ∧
          Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)) ∧
        (∀ τ : ℝ, ∀ u ∈ M, translate τ u = u → τ = 0) ∧
        ∃ h : ∀ τ : ℝ, ∀ u ∈ M, translate τ u ∈ M,
          IsProperMap fun p : ℝ × M => ((⟨translate p.1 p.2, h p.1 p.2 p.2.2⟩ : M), p.2))
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ).Finite := by
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le hJ T.contMDiff x y φ
  exact finite_unparametrizedModuli_of_hasChainSubseq A hJ hTR hfree hμ
    T.isClosedEmbedding.isEmbedding fun u hu =>
      A.hasChainSubseq hJ T (fun _ => hfree) hu fun n => hB _ (hu n)

end AnalyticData

end FloerAnalysis
