/-
Paths regular for the hat complex are generic, and the discs that it counts at them are finite.
-/
import Canon.Lemmas.FloerAnalysis.CONT.HatRegular
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain
import Canon.Lemmas.FloerAnalysis.HAT.FiniteClasses
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.DiagramBounded
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity

/-!
# Paths regular for the hat complex

A path at which all non-constant discs are regular is regular for the hat complex, so such paths
are generic.  At a path regular for the hat complex the non-constant discs of classes that avoid
the basepoints have index at least one and form manifolds of that dimension, so by compactness a
class of index one has finitely many discs up to translation, and in an admissible diagram
finitely many such classes have discs (Ozsváth and Szabó, Theorem 3.18 and Lemma 4.14).

## Main results

* `FloerAnalysis.AnalyticData.hasDiscIndex`: the index of every disc.
* `FloerAnalysis.AnalyticData.holdsForGenericPath_isHatRegular`: genericity.
* `FloerAnalysis.AnalyticData.one_le_index_of_isHatRegular`: positive index.
* `FloerAnalysis.AnalyticData.finite_unparametrizedModuli_of_isHatRegular`: finitely many discs.
* `FloerAnalysis.AnalyticData.finite_classes_of_isPath`: finitely many classes.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The linearised equation at every disc is Fredholm of index the Maslov index. -/
theorem hasDiscIndex (hp : 2 < p) (hp' : p ≠ ⊤) : TR.HasDiscIndex A p :=
  TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)

/-- **Generic paths are regular for the hat complex.** -/
theorem holdsForGenericPath_isHatRegular (hp : 2 < p) (hp' : p ≠ ⊤) :
    A.HoldsForGenericPath (D.IsHatRegular p) := by
  refine TR.holdsForGenericPath_regularDiscs A hp hp' (A.hasDiscIndex hp hp')
    fun J hJ x y φ _ u hu ⟨z, hz⟩ => ?_
  obtain ⟨hd, -⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
  exact hJ x y u hd ⟨z, ⟨-Complex.I, by simp⟩, fun h => hz (h.trans (hd.1.1 _ rfl))⟩

variable {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}

omit A in
/-- At a path regular for the hat complex the non-constant discs of a class that avoids the
basepoints are regular. -/
theorem isRegularDisc_of_mem_nonconstantDiscs {A : AnalyticData D} {hJ : A.IsPath J}
    (hreg : D.IsHatRegular p J) (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ TR.nonconstantDiscs (A := A) ⟨J, hJ⟩ x y φ) :
    TR.IsRegularDisc p J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  refine hreg x y φ hfree u hu.1 ?_
  obtain ⟨c, c', hc⟩ := hu.2
  by_contra h
  push Not at h
  exact hc ((h c).trans (h c').symm)

/-- At a path regular for the hat complex a class that avoids the basepoints and has a
non-constant disc has index at least one. -/
theorem one_le_index_of_isHatRegular (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
    (hreg : D.IsHatRegular p J) (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hne : ∃ c c', u c ≠ u c') {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) : 1 ≤ μ := by
  by_contra hlt
  have h := (TR.regular_moduli hp hp' (A.hasDiscIndex hp hp') (TR.hasSmoothDiscs A x y)
    (J := ⟨J, hJ⟩) (fun v hv => isRegularDisc_of_mem_nonconstantDiscs hreg hfree hv) hμ).1
    (by omega)
  exact eq_empty_iff_forall_notMem.1 h u ⟨hu, hne⟩

/-- **Finitely many discs.**  At a path regular for the hat complex a class of index one that
avoids the basepoints has finitely many discs up to translation. -/
theorem finite_unparametrizedModuli_of_isHatRegular (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
    (hreg : D.IsHatRegular p J) (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ).Finite := by
  have := secondCountableTopology_diskMaps D
  obtain ⟨μ, hμ', huniq⟩ := TR.existsUnique_isMaslovIndex φ
  obtain ⟨h0, hchart⟩ := TR.regular_moduli hp hp' (A.hasDiscIndex hp hp')
    (TR.hasSmoothDiscs A x y) (J := ⟨J, hJ⟩)
    (fun v hv => isRegularDisc_of_mem_nonconstantDiscs hreg hfree hv) hμ'
  have hinv : ∀ τ : ℝ, ∀ u ∈ TR.nonconstantDiscs (A := A) ⟨J, hJ⟩ x y φ,
      translate τ u ∈ TR.nonconstantDiscs (A := A) ⟨J, hJ⟩ x y φ :=
    fun τ u hu => TR.translate_mem_nonconstantDiscs hu τ
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le hJ T.contMDiff x y φ
  refine CPT.finite_unparametrizedModuli_of_seq_compact hμ
    ⟨μ, fun ν => ⟨huniq ν, fun h => h ▸ hμ'⟩, h0,
      fun n hn => ⟨inferInstance, inferInstance, nonempty_chartedSpace (hchart n hn)⟩,
      fun τ u hu h => translate_free hu.2 h, hinv,
      isProperMap_translate (fun u hu => hu.2) hinv⟩ fun u hu => ?_
  refine (A.hasChainSubseq hJ T (fun _ => hfree) hu fun n => hB _ (hu n)).exists_tendsto_translate
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (fun i => D.w_notMem i) hfree hμ
    (fun q r ψ v hv l n hn => ?_)
    (fun q hq r hr ψ hψ v hv hne ν hν => one_le_index_of_isHatRegular A hp hp' hJ hreg
      (x := ⟨q, hq⟩) (y := ⟨r, hr⟩) hψ hv hne hν)
    T.isClosedEmbedding.isEmbedding hu
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  exact hasClassMultiplicity_nonneg (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hv
    (by rw [iUnion_union_distrib]; exact D.w_notMem l) hn

/-- **Finitely many classes.**  In an admissible diagram finitely many classes of one index that
avoid the basepoints carry discs between two generators. -/
theorem finite_classes_of_isPath (hJ : A.IsPath J) (hadm : D.IsAdmissible) (x y : D.Generator)
    (μ : ℤ) :
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}.Finite :=
  finite_classes_with_disc A.toNearlySymmetricData hJ hadm μ
    fun M => finite_bounded_classes A hJ x y μ M

end FloerAnalysis.AnalyticData
