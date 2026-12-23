/-
The symmetric product of a pointed diagram as a target of the compactness theory.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Rigidity
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The symmetric product as a target of compactness

The symmetric product of the surface of a pointed diagram, embedded in a Euclidean space, with the
torus of the upper circles on the line `s = 0` and that of the lower circles on `s = 1`, satisfies
the hypotheses of compactness.  For data of nearly symmetric structures every compact continuous
family of paths is a family for compactness, and every generator is a tamed corner for it.

## Main results

* `FloerAnalysis.NearlySymmetricData.exists_isStripTarget`: the target.
* `FloerAnalysis.NearlySymmetricData.totallyReal_upper`, `totallyReal_lower`: the boundary
  condition, for one path.
* `FloerAnalysis.NearlySymmetricData.isStructureFamily`: the family of structures.
* `FloerAnalysis.NearlySymmetricData.isTamedCorner`: the corners at the generators.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open TorusChart

/-! ### A preferred chart after a change of coordinates -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {x : X} {G : OpenPartialHomeomorph E E}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set X}

/-- A preferred chart followed by the inverse of a diffeomorphism is a chart of the atlas. -/
theorem chartAt_trans_symm_mem_maximalAtlas (hG : ContDiffOn ℝ ∞ G G.source)
    (hG' : ContDiffOn ℝ ∞ G.symm G.target) :
    (chartAt E x).trans G.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := by
  have h := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (hG'.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas h).mono fun _ hq => hq.1)
      fun _ hq => hq.2)
    ((contMDiffOn_symm_of_mem_maximalAtlas h).comp (hG.contMDiffOn.mono fun _ hz => hz.1)
      fun _ hz => hz.2)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Coordinates centred at the point give a chart centred at it. -/
theorem chartAt_trans_symm_centre (h0 : (0 : E) ∈ G.source)
    (he : G 0 = extChartAt 𝓘(ℝ, E) x x) :
    x ∈ ((chartAt E x).trans G.symm).source ∧ (chartAt E x).trans G.symm x = 0 := by
  have hcx : chartAt E x x = G 0 := he.symm
  refine ⟨⟨mem_chart_source E x, ?_⟩, ?_⟩
  · show chartAt E x x ∈ G.target
    exact hcx ▸ G.map_source h0
  · show G.symm (chartAt E x x) = 0
    rw [hcx, G.left_inv h0]

/-- Coordinates in which a set is the kernel of `P` straighten it. -/
theorem isStraightened_chartAt_trans_symm (hG : ContDiffOn ℝ ∞ G G.source)
    (hG' : ContDiffOn ℝ ∞ G.symm G.target) {P : E →L[ℝ] W}
    (hT : ∀ z ∈ G.source, (extChartAt 𝓘(ℝ, E) x).symm (G z) ∈ T ↔ P z = 0) :
    IsStraightened ((chartAt E x).trans G.symm) (LinearMap.ker P.toLinearMap) T := by
  refine ⟨chartAt_trans_symm_mem_maximalAtlas hG hG', fun p hp => ?_⟩
  have h2 : chartAt E x p ∈ G.target := hp.2
  have h := hT _ (G.map_target h2)
  rw [G.right_inv h2] at h
  simpa [(chartAt E x).left_inv hp.1] using h

/-- The coefficients in such a chart are those in the preferred chart in changed coordinates. -/
theorem chartCoeff_chartAt_trans_symm {ι : Type*}
    (J : ι → HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X) (i : ι)
    (hGt : G.target ⊆ (extChartAt 𝓘(ℝ, E) x).target) (hG : ContDiffOn ℝ ∞ G G.source)
    (hG' : ContDiffOn ℝ ∞ G.symm G.target) (w : ℝ × ℝ) {z : E} (hz : z ∈ G.source) :
    chartCoeff ((chartAt E x).trans G.symm) (pathFamily J i) (w, z) =
      changeCoords (HeegaardFloer.PathCoefficients.coefficients (J i) x) G (w.1, z) := by
  have ht : G.target ⊆ (chartAt E x).target := by simpa using hGt
  have hGz := ht (G.map_source hz)
  have hy : z ∈ chartOverlap ((chartAt E x).trans G.symm) (chartAt E x) :=
    ⟨⟨hz, hGz⟩, (chartAt E x).map_target hGz⟩
  have hpt : chartAt E x (((chartAt E x).trans G.symm).symm z) = G z :=
    (chartAt E x).right_inv hGz
  have h1 : ⇑((chartAt E x).trans G.symm) ∘ (chartAt E x).symm =ᶠ[𝓝 (G z)] G.symm :=
    ((chartAt E x).eventually_right_inverse hGz).mono fun b hb => congrArg G.symm hb
  have h2 : ⇑(chartAt E x) ∘ ((chartAt E x).trans G.symm).symm =ᶠ[𝓝 z] G :=
    (G.open_source.eventually_mem hz).mono fun b hb =>
      (chartAt E x).right_inv (ht (G.map_source hb))
  rw [chartCoeff_change (chartAt_trans_symm_mem_maximalAtlas hG hG')
    (IsManifold.chart_mem_maximalAtlas x) _ _ hy, hpt, chartCoeff_chartAt,
    pathInChart_eq_coefficients]
  simp only [chartConjugation, hpt, h1.fderiv_eq, h2.fderiv_eq]
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivative of a change of coordinates is undone by that of the opposite one. -/
theorem fderiv_chartChange_comp {φ ψ : OpenPartialHomeomorph X E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {y : E} (hy : y ∈ chartOverlap φ ψ) (v : E) :
    fderiv ℝ (φ ∘ ψ.symm) (ψ (φ.symm y)) (fderiv ℝ (ψ ∘ φ.symm) y v) = v := by
  have h1 : DifferentiableAt ℝ (ψ ∘ φ.symm) y :=
    ((contDiffOn_chartChange hφ hψ).contDiffAt
      ((isOpen_chartOverlap φ ψ).mem_nhds hy)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (φ ∘ ψ.symm) (ψ (φ.symm y)) :=
    ((contDiffOn_chartChange hψ hφ).contDiffAt
      ((isOpen_chartOverlap ψ φ).mem_nhds (change_mem_chartOverlap hy))).differentiableAt
      (by simp)
  have h3 := (h2.hasFDerivAt.comp y h1.hasFDerivAt).congr_of_eventuallyEq (f₁ := id)
    (((isOpen_chartOverlap φ ψ).eventually_mem hy).mono fun b hb => by
      show b = φ (ψ.symm (ψ (φ.symm b)))
      rw [ψ.left_inv hb.2, φ.right_inv hb.1])
  exact (ContinuousLinearMap.ext_iff.1 (h3.unique (hasFDerivAt_id y)) v).trans rfl

/-- A subspace that straightens `T` is totally real for a path that has straightened coordinates
at the point: the change of coordinates carries it into the kernel of `P`. -/
theorem TorusChart.IsStraightening.eq_zero_of_chartCoeff_mem {ι : Type*}
    {J : ι → HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X} {i : ι} {φ : OpenPartialHomeomorph X E}
    {L : Submodule ℝ E} (hφ : IsStraightened φ L T) {y : E} (hy : y ∈ φ.target) {P : E →L[ℝ] W}
    (hS : IsStraightening (J i) (φ.symm y) T P G) (hyL : y ∈ L) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {v : E} (hv : v ∈ L) (hmem : chartCoeff φ (pathFamily J i) ((s, 0), y) v ∈ L) : v = 0 := by
  set x := φ.symm y with hx
  set ψ := (chartAt E x).trans G.symm with hψd
  have hψ := isStraightened_chartAt_trans_symm hS.contDiffOn hS.contDiffOn_symm hS.mem_iff
  obtain ⟨hxψ, hx0⟩ : x ∈ ψ.source ∧ ψ x = 0 := chartAt_trans_symm_centre hS.mem hS.apply_zero
  have hy' : y ∈ chartOverlap φ ψ := ⟨hy, hxψ⟩
  set g : E → E := ψ ∘ φ.symm with hg
  -- the change of coordinates maps the subspace into the kernel
  have hker : ∀ u ∈ L, P (fderiv ℝ g y u) = 0 := fun u hu => by
    have hd : HasFDerivAt g (fderiv ℝ g y) y :=
      (((contDiffOn_chartChange hφ.1 hψ.1).contDiffAt
        ((isOpen_chartOverlap φ ψ).mem_nhds hy')).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => y + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
    have hcomp := P.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
    have hev : ∀ᶠ t : ℝ in 𝓝 0, y + t • u ∈ chartOverlap φ ψ :=
      hline.continuousAt.eventually_mem
        ((isOpen_chartOverlap φ ψ).mem_nhds (by simpa using hy'))
    refine hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : W)).congr_of_eventuallyEq
      (hev.mono fun t ht => ?_))
    have hT : φ.symm (y + t • u) ∈ T := (hφ.2 _ (φ.map_target ht.1)).2 (by
      rw [φ.right_inv ht.1]
      exact L.add_mem hyL (L.smul_mem _ hu))
    exact (hψ.2 _ ht.2).1 hT
  have hinv := fderiv_chartChange_comp hφ.1 hψ.1 hy'
  have hAw : chartCoeff ψ (pathFamily J i) ((s, 0), ψ x) (fderiv ℝ g y v) =
      fderiv ℝ g y (chartCoeff φ (pathFamily J i) ((s, 0), y) v) := by
    have h := chartCoeff_change hψ.1 hφ.1 (pathFamily J i) (s, 0) (change_mem_chartOverlap hy')
    rw [ψ.left_inv hxψ, φ.right_inv hy] at h
    rw [h]
    show fderiv ℝ (ψ ∘ φ.symm) (φ (ψ.symm (ψ x)))
      (chartCoeff φ (pathFamily J i) ((s, 0), y)
        (fderiv ℝ (φ ∘ ψ.symm) (ψ x) (fderiv ℝ g y v))) = _
    rw [ψ.left_inv hxψ, φ.right_inv hy, hinv]
  rw [hx0, chartCoeff_chartAt_trans_symm J i hS.target_subset hS.contDiffOn hS.contDiffOn_symm _
    hS.mem] at hAw
  obtain ⟨c, hc⟩ := hS.injective_bound
  have h := hc s hs 0 hS.mem (fderiv ℝ g y v)
  rw [hAw, hker v hv, hker _ hmem, norm_zero, add_zero, mul_zero, norm_le_zero_iff] at h
  rw [← hinv v, h, map_zero]

end Chart

/-- The imaginary and the real tuples are complementary. -/
theorem isCompl_ker_coordRe_coordIm (d : ℕ) :
    IsCompl (LinearMap.ker (coordRe d).toLinearMap) (LinearMap.ker (coordIm d).toLinearMap) := by
  refine ⟨Submodule.disjoint_def.2 fun v h1 h2 => funext fun k => Complex.ext
    (coordRe_eq_zero_iff.1 h1 k) (coordIm_eq_zero_iff.1 h2 k),
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun v => Submodule.mem_sup.2
      ⟨fun k => ((v k).im : ℂ) * Complex.I, coordRe_eq_zero_iff.2 fun k => by simp,
        fun k => ((v k).re : ℂ), coordIm_eq_zero_iff.2 fun k => by simp,
        funext fun k => ?_⟩)⟩
  show ((v k).im : ℂ) * Complex.I + ((v k).re : ℂ) = v k
  rw [add_comm, Complex.re_add_im]

namespace NearlySymmetricData

variable {D : PointedDiagram} (A : NearlySymmetricData D)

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

end FloerAnalysis
