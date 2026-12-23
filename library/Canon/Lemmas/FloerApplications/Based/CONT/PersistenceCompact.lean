/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CPT.DiagramStrips
import Canon.Lemmas.FloerApplications.Based.CPT.DiscChain
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceCompact

/-!
# Compactness for converging paths, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.PersistenceCompact`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer

noncomputable section

namespace FarFloer.Based.Persistence

open FloerAnalysis
open FloerAnalysis.Persistence

variable {D : BasedDiagram} (A : NearlySymmetricData D)

/-- **A tail is a structure family.**  A tail of a sequence of paths tending to a path of the
data forms, with that path, a family of structures for the tori. -/
theorem exists_isStructureFamily_onePoint {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)} (hJ₀ : A.IsPath J₀)
    {J : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ n, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J n)) (ht : Tendsto J atTop (𝓝 J₀))
    {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e) :
    ∃ M, IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (pathFamily fun i : OnePoint ℕ => i.elim J₀ fun n => J (n + M)) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : FirstCountableTopology (SymmetricProductSpace D.Surface D.d) :=
    T.isClosedEmbedding.isInducing.firstCountableTopology
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((eventually_totallyReal T.isClosed_zero T.straight_zero hJ
    hJ₀.1 ht (left_mem_Icc.2 zero_le_one)
    fun φ L hφ z hz hzL v hv hm => A.totallyReal_upper hJ₀ hφ hz hzL hv hm).and
    (eventually_totallyReal T.isClosed_one T.straight_one hJ hJ₀.1 ht
      (right_mem_Icc.2 zero_le_one)
      fun φ L hφ z hz hzL v hv hm => A.totallyReal_lower hJ₀ hφ hz hzL hv hm))
  let P : OnePoint ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) := fun i => i.elim J₀ fun n => J (n + M)
  have hP : Continuous P :=
    (OnePoint.continuous_iff_from_nat _).2 (ht.comp (tendsto_add_atTop_nat M))
  refine ⟨M, isStructureFamily_pathFamily hP (fun i => ?_)
    (fun φ L hφ i z hz hzL v hv hm => ?_) fun φ L hφ i z hz hzL v hv hm => ?_⟩
  · cases i with
    | infty => exact hJ₀.1
    | coe n => exact hJ _
  · cases i with
    | infty => exact A.totallyReal_upper hJ₀ hφ hz hzL hv hm
    | coe n => exact (hM _ le_add_self).1 φ L hφ z hz hzL v hv hm
  · cases i with
    | infty => exact A.totallyReal_lower hJ₀ hφ hz hzL hv hm
    | coe n => exact (hM _ le_add_self).2 φ L hφ z hz hzL v hv hm

/-- **Chains for converging paths.**  Discs of paths `J n` tending to a path `J₀` of the data, with
bounded Dirichlet integrals and small energy on small squares, smooth up to the boundary, have a
subsequence converging to a chain of strips of `J₀`. -/
theorem hasChainSubseq {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)} (hJ₀ : A.IsPath J₀)
    {J : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ n, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J n)) (ht : Tendsto J atTop (𝓝 J₀))
    {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : SymmetricProductSpace D.Surface D.d}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : ∀ n, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y (u n))
    (hhol : ∀ n, IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) (J n) (u n))
    (hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u n))
    (hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm (u n)) w‖ ^ 2) ≤ ENNReal.ofReal η)
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B) :
    HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J₀ u := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨M, hfam⟩ := exists_isStructureFamily_onePoint A hJ₀ hJ ht T
  have hsol := fun n => isStripSolution_stripForm (hJ (n + M)).1 (hW (n + M)) (hhol (n + M))
    (hsm (n + M))
  have hfam' : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun n z => J (n + M) z.1) := by
    let i : ℕ → OnePoint ℕ := fun n => (n : OnePoint ℕ)
    exact ⟨fun n => hfam.sq_apply (i n),
      fun φ hφ z r hr hsub => (hfam.bounded φ hφ z r hr hsub).comp_index i,
      fun φ L hφ K hK hKc => (hfam.totallyReal_zero φ L hφ K hK hKc).imp fun c hc n => hc (i n),
      fun φ L hφ K hK hKc => (hfam.totallyReal_one φ L hφ K hK hKc).imp fun c hc n => hc (i n)⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℝ, ∀ n, IsBoundedStrip (torus (range ∘ D.upper))
      (torus (range ∘ D.lower)) e (J (n + M)) (max B 0) C (stripForm (u (n + M))) := by
    obtain ⟨C, hC⟩ := exists_deriv_bounds_on_strip T hfam' hsol fun η hη => by
      obtain ⟨r, hr, h⟩ := hsmall η hη
      obtain ⟨r', hr', h'⟩ := exists_radius_small_energy_of_eventually
        (f := fun n => e ∘ stripForm (u (n + M)))
        (fun n => ((hB _).trans_lt ENNReal.ofReal_lt_top).ne) hη hr
        ((tendsto_add_atTop_nat M).eventually h)
      exact ⟨r', hr', fun n z hz s hs _ => h' n z hz s hs⟩
    exact ⟨C, fun n => ⟨hsol n, (hB _).trans (ENNReal.ofReal_le_ofReal (le_max_left B 0)),
      fun k => hC n k⟩⟩
  obtain ⟨σ, m, p, w, c, hσ, hp, hw, hlim⟩ := hasChainSubseq_of_tendsto T
    (J' := fun n => J (n + M))
    (fun q z hz z' hz' => tendsto_chartCoeff_of_tendsto (fun n => hJ (n + M)) hJ₀.1
      (ht.comp (tendsto_add_atTop_nat M)) q hz hz')
    (A.sq_apply_of_isPath hJ₀) (fun q hq => A.isTamedCorner_of_isPath hJ₀ hq) (le_max_right B 0)
    (fun n => hW (n + M)) hC
  exact ⟨fun n => σ n + M, m, p, w, c, hσ.add_const M, hp, hw, hlim⟩

end FarFloer.Based.Persistence
