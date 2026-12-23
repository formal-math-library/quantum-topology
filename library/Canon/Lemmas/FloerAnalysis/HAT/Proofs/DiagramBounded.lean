/-
Finitely many classes of bounded multiplicities carry discs of a pointed diagram.
-/
import Canon.FloerAnalysis.DiskRegularity.Proofs
import Canon.Lemmas.FloerAnalysis.CPT.Proofs.DiagramChains
import Canon.Lemmas.FloerAnalysis.EN.DiscBound
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.HAT.BoundedClasses
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves

/-!
# Classes of bounded multiplicities in a pointed diagram

For a path of nearly symmetric structures of a pointed diagram the energy of a disc of finite
energy is bounded by the multiplicities of its class at the marked points, and the discs between
generators have finite energy.  A sequence of discs of bounded energy has a subsequence that
converges to a chain, so only finitely many classes with bounded multiplicities carry discs.

## Main results

* `FloerAnalysis.exists_energy_le_mul_marked`: the energy bound of a diagram.
* `FloerAnalysis.finite_bounded_classes`: the finiteness.
* `FloerAnalysis.energy_ne_top_of_mem_moduliSpace`: discs between generators have finite energy.
-/

open scoped Manifold ContDiff NNReal ENNReal
open Set HeegaardFloer

namespace FloerAnalysis

section Bound

variable {D : PointedDiagram} (A : NearlySymmetricData D)
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)

/-- **The energy bound of a diagram.**  For a path of nearly symmetric structures one constant `C`
serves all discs of finite energy: the energy is at most `C M` when `M` bounds the multiplicities
at the marked points. -/
theorem exists_energy_le_mul_marked (hJ : A.IsPath J) :
    ∃ C : ℝ≥0, ∀ (x y : SymmetricProductSpace D.Surface D.d)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x y φ, energy G (Metric.ball 0 1) (diskExtension u) ≠ ⊤ → ∀ M : ℕ,
      (∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) z φ n → n ≤ (M : ℤ)) →
      energy G (Metric.ball 0 1) (diskExtension u) ≤ C * M := by
  obtain ⟨J₀, ⟨-, -, hV, hdis, hBV, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C, hC⟩ := exists_energy_le_mul G
    (fun k => (isCompact_range (D.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed)
    (fun k => (isCompact_range (D.upper_isSmoothEmbedding k).isEmbedding.continuous).isClosed)
    (isChartNull_iUnion fun k => (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
      (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff))
    A.meetsEveryRegion ⟨hV, hdis, hBV, hT, hg⟩ hJ
  exact ⟨C, fun x y φ u hu => hC x y φ u hu⟩

omit A in
/-- The discs between two generators have finite energy for every metric: they are smooth up to
the boundary and converge exponentially at the ends. -/
theorem energy_ne_top_of_mem_moduliSpace (A : AnalyticData D) (hJ : A.IsPath J) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ) : energy G (Metric.ball 0 1) (diskExtension u) ≠ ⊤ :=
  have h := holomorphicDisk_isSmooth_and_decays_proved D A J hJ x y φ u hu
  EN.energy_ball_ne_top h.1 h.2

end Bound

/-- **Finitely many classes of bounded multiplicities.**  For a path of nearly symmetric
structures and two generators, finitely many classes avoiding the basepoints, of index `μ` and
with bounded multiplicities at the marked points, carry discs: such discs have bounded energy,
and a sequence of them has a subsequence of one class, that of the chain it converges to. -/
theorem finite_bounded_classes {D : PointedDiagram} (A : AnalyticData D)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) (x y : D.Generator) (μ : ℤ) (M : ℕ) :
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty ∧
        ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) z φ n → n ≤ (M : ℤ)}.Finite := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨S⟩ : Nonempty (CPT.ShortPaths (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :=
    CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
      (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) D.isCurveFamily_lower
      D.isCurveFamily_upper
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨C, hC⟩ := exists_energy_le_mul_marked A.toNearlySymmetricData G hJ
  refine (finite_classes_of_bounded_multiplicity A.toNearlySymmetricData
    (fun φ => IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) G T.contMDiff
    ⟨C, fun φ _ u hu K hK => hC x.1 y.1 φ u hu (energy_ne_top_of_mem_moduliSpace G A hJ hu) K hK⟩
    (fun B => ?_) M).subset fun φ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  by_contra hinf
  set f := Set.Infinite.natEmbedding _ hinf
  choose hp u hu hB using fun n => (f n).2
  obtain ⟨σ, hσ, Φ, hΦ⟩ := (A.hasChainSubseq hJ T (fun n => (hp n).1) hu (B := (B : ℝ))
    fun n => (hB n).trans (ENNReal.ofReal_coe_nnreal).ge).exists_subseq_class_eq S
      T.isClosedEmbedding.isEmbedding hu
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hΦ
  exact (hσ K.lt_succ_self).ne
    (f.injective (Subtype.ext ((hK K le_rfl).trans (hK (K + 1) K.le_succ).symm)))

end FloerAnalysis
