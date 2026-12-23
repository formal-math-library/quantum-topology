/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerApplications.Based.REG.TorusChart.Diagram
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget

/-!
# The symmetric product as a target of compactness, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

open TorusChart

/-! ### A preferred chart after a change of coordinates -/

namespace NearlySymmetricData

open FloerAnalysis.NearlySymmetricData

variable {D : BasedDiagram} (A : NearlySymmetricData D)

include A

/-- The symmetric product of the surface, with the two tori, embeds in a Euclidean space as a
target for compactness. -/
theorem exists_isStripTarget :
    ∃ (N : ℕ) (e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)),
      IsStripTarget (E := Fin D.d → ℂ) (HeegaardFloer.torus (range ∘ D.upper))
        (HeegaardFloer.torus (range ∘ D.lower)) e := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨N, e, he, hemb, hinj⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, Fin D.d → ℂ))
      (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨F, hF⟩ := A.exists_isNearlySymmetric
  have hpath : A.IsPath fun _ => F := hF.2
  have hcl : ∀ c : Fin D.d → Circle → D.Surface, (∀ k, Continuous (c k)) →
      IsClosed (HeegaardFloer.torus (range ∘ c)) := fun c hc => by
    have h : {p : Fin D.d → D.Surface | ∀ k, p k ∈ range (c k)} =
        univ.pi fun k => range (c k) := by ext p; simp
    have hcp := (isCompact_univ_pi fun k => isCompact_range (hc k)).image
      (SymmetricProductSpace.mk : C(Fin D.d → D.Surface, _)).continuous
    rw [← h] at hcp
    exact hcp.isClosed
  have hzero : ∀ {x : SymmetricProductSpace D.Surface D.d} {T}
      {P : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℝ)} {G}, IsStraightening (fun _ => F) x T P G →
      ∃ (φ : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ))
        (L : Submodule ℝ (Fin D.d → ℂ)), x ∈ φ.source ∧ φ x = 0 ∧ IsStraightened φ L T := by
    intro x T P G hS
    obtain ⟨hxs, hx0⟩ := chartAt_trans_symm_centre hS.mem hS.apply_zero
    exact ⟨(chartAt (Fin D.d → ℂ) x).trans G.symm, LinearMap.ker P.toLinearMap, hxs, hx0,
      isStraightened_chartAt_trans_symm hS.contDiffOn hS.contDiffOn_symm hS.mem_iff⟩
  refine ⟨N, e, he, hemb, hinj, hcl _ D.isCurveFamily_upper.continuous,
    hcl _ D.isCurveFamily_lower.continuous, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [inter_comm]
    exact Set.finite_coe_iff.1 D.finite_generator
  · obtain ⟨G, hS⟩ := exists_straightening_upper A hpath hx
    exact hzero hS
  · obtain ⟨G, hS⟩ := exists_straightening_lower A hpath hx
    exact hzero hS
  · obtain ⟨G, -, -, hla, hlb, -⟩ := exists_straightening_generator A hpath ⟨x, hx.2, hx.1⟩
    obtain ⟨hxs, hx0⟩ := chartAt_trans_symm_centre hla.mem hla.apply_zero
    exact ⟨(chartAt (Fin D.d → ℂ) x).trans G.symm, _, _, hxs, hx0,
      isCompl_ker_coordRe_coordIm D.d,
      isStraightened_chartAt_trans_symm hlb.contDiffOn hlb.contDiffOn_symm hlb.mem_iff,
      isStraightened_chartAt_trans_symm hla.contDiffOn hla.contDiffOn_symm hla.mem_iff⟩

/-- A subspace that straightens the torus of the upper circles is totally real at `s = 0` for
every nearly symmetric path. -/
theorem totallyReal_upper {J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)} (hA : A.IsPath J)
    {φ : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ)}
    {L : Submodule ℝ (Fin D.d → ℂ)}
    (hφ : IsStraightened φ L (HeegaardFloer.torus (range ∘ D.upper))) {y : Fin D.d → ℂ}
    (hy : y ∈ φ.target) (hyL : y ∈ L) {v : Fin D.d → ℂ} (hv : v ∈ L)
    (hmem : chartCoeff φ (fun z => J z.1) ((0, 0), y) v ∈ L) : v = 0 := by
  obtain ⟨G, hS⟩ := exists_straightening_upper A hA
    ((hφ.2 (φ.symm y) (φ.map_target hy)).2 (by rwa [φ.right_inv hy]))
  exact IsStraightening.eq_zero_of_chartCoeff_mem (J := fun _ : Unit => J) (i := ())
    hφ hy hS hyL ⟨le_rfl, zero_le_one⟩ hv hmem

/-- A subspace that straightens the torus of the lower circles is totally real at `s = 1` for
every nearly symmetric path. -/
theorem totallyReal_lower {J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)} (hA : A.IsPath J)
    {φ : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ)}
    {L : Submodule ℝ (Fin D.d → ℂ)}
    (hφ : IsStraightened φ L (HeegaardFloer.torus (range ∘ D.lower))) {y : Fin D.d → ℂ}
    (hy : y ∈ φ.target) (hyL : y ∈ L) {v : Fin D.d → ℂ} (hv : v ∈ L)
    (hmem : chartCoeff φ (fun z => J z.1) ((1, 0), y) v ∈ L) : v = 0 := by
  obtain ⟨G, hS⟩ := exists_straightening_lower A hA
    ((hφ.2 (φ.symm y) (φ.map_target hy)).2 (by rwa [φ.right_inv hy]))
  exact IsStraightening.eq_zero_of_chartCoeff_mem (J := fun _ : Unit => J) (i := ())
    hφ hy hS hyL ⟨zero_le_one, le_rfl⟩ hv hmem

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
  {J : ι → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
    (SymmetricProductSpace D.Surface D.d)}

/-- A continuous compact family of nearly symmetric paths is a family for compactness: the tori
are totally real in every chart that straightens them. -/
theorem isStructureFamily (hJ : Continuous J) (hA : ∀ i, A.IsPath (J i)) :
    IsStructureFamily (HeegaardFloer.torus (range ∘ D.upper))
      (HeegaardFloer.torus (range ∘ D.lower)) (pathFamily J) := by
  exact isStructureFamily_pathFamily hJ (fun i => (hA i).1)
    (fun _ _ hφ i _ hy hyL _ hv hmem => A.totallyReal_upper (hA i) hφ hy hyL hv hmem)
    fun _ _ hφ i _ hy hyL _ hv hmem => A.totallyReal_lower (hA i) hφ hy hyL hv hmem

/-- At a generator a constant form vanishing on both tori tames a continuous compact family of
nearly symmetric paths, uniformly near the generator. -/
theorem isTamedCorner (hJ : Continuous J) (hA : ∀ i, A.IsPath (J i)) (x : D.Generator) :
    IsTamedCorner (HeegaardFloer.torus (range ∘ D.upper))
      (HeegaardFloer.torus (range ∘ D.lower)) (pathFamily J) x.1 := by
  obtain ⟨G, form, hG0, hGe, hGt, hGs, hGs', hGl, hGu, halt, hl, hu, hpos⟩ :=
    exists_generatorCoordinates (V := A.nearDiagonal) D.isCurveFamily_lower D.isCurveFamily_upper
      (fun k => (circle_facts (D.lower_isSmoothEmbedding k)).2.1)
      (fun k => (circle_facts (D.upper_isSmoothEmbedding k)).2.1) D.crosses (metric_smul_I A)
      x.2.1 x.2.2 (notMem_nearDiagonal A (Or.inl x.2.1))
  set φ := (chartAt (Fin D.d → ℂ) x.1).trans G.symm
  obtain ⟨hxs, hx0⟩ : x.1 ∈ φ.source ∧ φ x.1 = 0 := chartAt_trans_symm_centre hG0 hGe
  have h0 : (0 : Fin D.d → ℂ) ∈ φ.target :=
    ⟨hG0, by simpa using hGt (G.map_source hG0)⟩
  have hcont : ContinuousOn (fun p : ((ι × ℝ) × (Fin D.d → ℂ)) × (Fin D.d → ℂ) =>
      form p.2 (chartCoeff φ (pathFamily J p.1.1.1) ((p.1.1.2, 0), p.1.2) p.2))
      (((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ φ.target) ×ˢ univ) := by
    have hA' : ContinuousOn (fun p : ((ι × ℝ) × (Fin D.d → ℂ)) × (Fin D.d → ℂ) =>
        chartCoeff φ (pathFamily J p.1.1.1) ((p.1.1.2, 0), p.1.2) p.2)
        (((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ φ.target) ×ˢ univ) :=
      ((continuousOn_chartCoeff_pathFamily hJ (fun i => (hA i).1)
        (chartAt_trans_symm_mem_maximalAtlas hGs hGs') 0).comp
        (f := fun p : ((ι × ℝ) × (Fin D.d → ℂ)) × (Fin D.d → ℂ) =>
          (p.1.1.1, (p.1.1.2, p.1.2))) (by fun_prop)
        fun p hp => ⟨mem_univ _, hp.1.1.2, hp.1.2⟩).clm_apply continuous_snd.continuousOn
    exact (form.continuous.comp_continuousOn continuous_snd.continuousOn).clm_apply hA'
  obtain ⟨c, hc, hev⟩ := exists_pos_lower_bound
    ((isCompact_univ (X := ι)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) φ.open_target h0
    (q := fun p v => form v (chartCoeff φ (pathFamily J p.1.1) ((p.1.2, 0), p.2) v)) (m := 2)
    two_ne_zero hcont (fun p v t _ => by simp [map_smul, pow_two, mul_assoc]) fun p hp v hv => by
      rw [chartCoeff_chartAt_trans_symm J p.1 hGt hGs hGs' _ hG0]
      exact hpos (J p.1) (hA p.1) p.2 hp.2 v hv
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  exact ⟨φ, _, _, form, c, r, hxs, hx0,
    isStraightened_chartAt_trans_symm hGs hGs' hGu,
    isStraightened_chartAt_trans_symm hGs hGs' hGl, halt,
    fun v hv w hw => hu v w hv hw, fun v hv w hw => hl v w hv hw, hc, hr,
    fun y hy => (hball y hy).1,
    fun i z hz y hy v => (hball y hy).2 (i, z.1) ⟨mem_univ _, Ioo_subset_Icc_self hz.1⟩ v⟩

end NearlySymmetricData

end FarFloer.Based
