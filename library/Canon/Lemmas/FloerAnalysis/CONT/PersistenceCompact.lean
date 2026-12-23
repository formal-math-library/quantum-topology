/-
Compactness for discs of converging paths of structures.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain
import Canon.Lemmas.FloerAnalysis.TR.PiecesCompact

/-!
# Compactness for converging paths

Paths `J n` of almost complex structures tend to a path `J₀` of nearly symmetric structures.  The
tori are totally real for the `J n`, eventually, as total reality is open; so discs of the `J n`
with bounded Dirichlet integrals and small energy on small squares, smooth up to the boundary,
have bounded derivatives and a subsequence converging to a chain of discs of `J₀`.

## Main results

* `FloerAnalysis.Persistence.eventually_totallyReal`: total reality is open.
* `FloerAnalysis.Persistence.exists_isStructureFamily_onePoint`: the family of a tail.
* `FloerAnalysis.Persistence.hasChainSubseq`: the chain.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.Persistence

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] {φ ψ : OpenPartialHomeomorph X E} {L L' : Submodule ℝ E}
  {T : Set X}

/-- The change between two charts that straighten a set carries the one subspace into the other. -/
theorem fderiv_chartChange_mem (hφ : IsStraightened φ L T) (hψ : IsStraightened ψ L' T) {y : E}
    (hy : y ∈ chartOverlap φ ψ) (hyL : y ∈ L) {v : E} (hv : v ∈ L) :
    fderiv ℝ (ψ ∘ φ.symm) y v ∈ L' := by
  have hmem : ∀ b ∈ chartOverlap φ ψ, b ∈ L → (ψ ∘ φ.symm) b ∈ L' := fun b hb hbL =>
    (hψ.2 _ hb.2).1 ((hφ.2 _ (φ.map_target hb.1)).2 (by rwa [φ.right_inv hb.1]))
  have hd : HasFDerivAt (ψ ∘ φ.symm) (fderiv ℝ (ψ ∘ φ.symm) y) y :=
    (((contDiffOn_chartChange hφ.1 hψ.1).contDiffAt
      ((isOpen_chartOverlap φ ψ).mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hev : ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ chartOverlap φ ψ :=
    hline.continuousAt.eventually_mem ((isOpen_chartOverlap φ ψ).mem_nhds (by simpa using hy))
  refine L'.closed_of_finiteDimensional.mem_of_tendsto
    (hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).tendsto_slope ?_
  filter_upwards [nhdsWithin_le_nhds hev] with t ht
  rw [slope_def_module]
  refine L'.smul_mem _ (L'.sub_mem (hmem _ ht (L.add_mem hyL (L.smul_mem _ hv))) ?_)
  simpa using hmem _ hy hyL

variable [IsManifold 𝓘(ℝ, E) ∞ X]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A vector that a structure keeps in the straightening subspace is carried by the change to
another straightening chart to such a vector. -/
theorem chartCoeff_change_mem (hφ : IsStraightened φ L T) (hψ : IsStraightened ψ L' T)
    (J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (z : ℝ × ℝ)
    {y : E} (hy : y ∈ chartOverlap φ ψ) (hyL : y ∈ L) {v : E} (hv : v ∈ L) (hv0 : v ≠ 0)
    (hmem : chartCoeff φ J (z, y) v ∈ L) :
    ∃ v' ∈ L', v' ≠ 0 ∧ chartCoeff ψ J (z, ψ (φ.symm y)) v' ∈ L' := by
  have hinv := fderiv_chartChange_comp hφ.1 hψ.1 hy
  refine ⟨_, fderiv_chartChange_mem hφ hψ hy hyL hv,
    fun h0 => hv0 (by rw [← hinv v, h0, map_zero]), ?_⟩
  have hc : chartCoeff ψ J (z, ψ (φ.symm y)) (fderiv ℝ (ψ ∘ φ.symm) y v) =
      fderiv ℝ (ψ ∘ φ.symm) y (chartCoeff φ J (z, y) v) := by
    have h := chartCoeff_change hψ.1 hφ.1 J z (change_mem_chartOverlap hy)
    rw [ψ.left_inv hy.2, φ.right_inv hy.1] at h
    rw [h]
    show fderiv ℝ (ψ ∘ φ.symm) (φ (ψ.symm (ψ (φ.symm y))))
      (chartCoeff φ J (z, y) (fderiv ℝ (φ ∘ ψ.symm) (ψ (φ.symm y))
        (fderiv ℝ (ψ ∘ φ.symm) y v))) = _
    rw [ψ.left_inv hy.2, φ.right_inv hy.1, hinv]
  rw [hc]
  exact fderiv_chartChange_mem hφ hψ hy hyL hmem

/-- **Total reality is open.**  If a closed set is totally real at one time for the limit of a
converging sequence of paths, it is so for the terms of the sequence, eventually. -/
theorem eventually_totallyReal [CompactSpace X] [FirstCountableTopology X] (hT : IsClosed T)
    (hstraight : ∀ x ∈ T, ∃ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E),
      x ∈ φ.source ∧ φ x = 0 ∧ IsStraightened φ L T)
    {J : ℕ → EndomorphismPath 𝓘(ℝ, E) X} {J₀ : EndomorphismPath 𝓘(ℝ, E) X}
    (hJ : ∀ n, IsAlmostComplexPath 𝓘(ℝ, E) (J n)) (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, E) J₀)
    (ht : Tendsto J atTop (𝓝 J₀)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h₀ : ∀ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E), IsStraightened φ L T →
      ∀ y ∈ φ.target, y ∈ L → ∀ v ∈ L,
        chartCoeff φ (fun z => J₀ z.1) ((s, 0), y) v ∈ L → v = 0) :
    ∀ᶠ n in atTop, ∀ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E), IsStraightened φ L T →
      ∀ y ∈ φ.target, y ∈ L → ∀ v ∈ L,
        chartCoeff φ (pathFamily J n) ((s, 0), y) v ∈ L → v = 0 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop hcon
  push Not at hbad
  choose φ L hφ y hy hyL v hvL hmem hv0 using hbad
  obtain ⟨x, hx, τ, hτ, hlim⟩ := hT.isCompact.tendsto_subseq (x := fun n => (φ n).symm (y n))
    fun n => ((hφ n).2 _ ((φ n).map_target (hy n))).2 (by rw [(φ n).right_inv (hy n)]; exact hyL n)
  obtain ⟨ψ, L', hxψ, -, hψ⟩ := hstraight x hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (ψ.open_source.mem_nhds hxψ))
  have hall : ∀ n, ∃ v' ∈ L', ‖v'‖ = 1 ∧ chartCoeff ψ (pathFamily J (σ (τ (n + N))))
      ((s, 0), ψ ((φ (τ (n + N))).symm (y (τ (n + N))))) v' ∈ L' := fun n => by
    obtain ⟨v', hv', hv'0, hv'm⟩ := chartCoeff_change_mem (hφ (τ (n + N))) hψ
      (pathFamily J (σ (τ (n + N)))) (s, 0) ⟨hy _, hN _ le_add_self⟩ (hyL _) (hvL _) (hv0 _)
      (hmem _)
    refine ⟨‖v'‖⁻¹ • v', L'.smul_mem _ hv', norm_smul_inv_norm hv'0, ?_⟩
    rw [map_smul]
    exact L'.smul_mem _ hv'm
  choose w hw hwn hwm using hall
  obtain ⟨w₀, hw₀, ν, hν, hwlim⟩ := ((isCompact_sphere (0 : E) 1).inter_left
    L'.closed_of_finiteDimensional).tendsto_subseq (x := w)
      fun n => ⟨hw n, mem_sphere_zero_iff_norm.2 (hwn n)⟩
  let P : OnePoint ℕ → EndomorphismPath 𝓘(ℝ, E) X := fun i => i.elim J₀ J
  have hP : Continuous P := (OnePoint.continuous_iff_from_nat _).2 ht
  have hac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, E) (P i) := fun i => by
    cases i with
    | infty => exact hJ₀
    | coe n => exact hJ n
  have hidx : Tendsto (fun n => σ (τ (ν n + N))) atTop atTop :=
    hσ.tendsto_atTop.comp (hτ.tendsto_atTop.comp
      ((tendsto_add_atTop_nat N).comp hν.tendsto_atTop))
  have hpt : Tendsto (fun n => ψ ((φ (τ (ν n + N))).symm (y (τ (ν n + N))))) atTop (𝓝 (ψ x)) :=
    (ψ.continuousAt hxψ).tendsto.comp (hlim.comp
      ((tendsto_add_atTop_nat N).comp hν.tendsto_atTop))
  have hfn : Tendsto (fun n => ((σ (τ (ν n + N)) : OnePoint ℕ),
      (s, ψ ((φ (τ (ν n + N))).symm (y (τ (ν n + N))))))) atTop
      (𝓝[univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ ψ.target)] ((OnePoint.infty : OnePoint ℕ), (s, ψ x))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((OnePoint.tendsto_coe_infty.mono_left (by
      rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop])).comp
        hidx).prodMk_nhds (tendsto_const_nhds.prodMk_nhds hpt), ?_⟩
    exact Eventually.of_forall fun n => ⟨mem_univ _, hs, ψ.map_source (hN _ le_add_self)⟩
  have hA := ((continuousOn_chartCoeff_pathFamily hP hac hψ.1 0)
    ((OnePoint.infty : OnePoint ℕ), (s, ψ x)) ⟨mem_univ _, hs, ψ.map_source hxψ⟩).tendsto.comp hfn
  have hlimit : chartCoeff ψ (fun z => J₀ z.1) ((s, 0), ψ x) w₀ ∈ L' :=
    L'.closed_of_finiteDimensional.mem_of_tendsto
      ((isBoundedBilinearMap_apply.continuous.tendsto _).comp (hA.prodMk_nhds hwlim))
      (Eventually.of_forall fun n => hwm (ν n))
  have hzero := h₀ ψ L' hψ (ψ x) (ψ.map_source hxψ) ((hψ.2 x hxψ).1 hx) w₀ hw₀.1 hlimit
  simp [hzero] at hw₀

end Chart

section Energy

open MeasureTheory

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A map of finite Dirichlet integral has small energy on all small squares. -/
theorem exists_radius_small_energy {f : ℝ × ℝ → W} (hf : dirichletIntegral f univ ≠ ⊤) {η : ℝ}
    (hη : 0 < η) : ∃ r > (0 : ℝ), ∀ z : ℝ × ℝ, ∀ s ≤ r,
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2) ≤ ENNReal.ofReal η := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hf
    (ENNReal.ofReal_pos.2 hη).ne'
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r)) (𝓝[>] 0)
      (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * r)) (𝓝[>] 0) (𝓝 0) := by
      exact ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto'
        (0 : ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul h (Or.inr ENNReal.zero_ne_top) h (Or.inr ENNReal.zero_ne_top)
  obtain ⟨r, hr, hr0⟩ := ((hlim.eventually_lt_const hδ).and self_mem_nhdsWithin).exists
  refine ⟨r, hr0, fun z s hs => ?_⟩
  rw [inter_comm, ← Measure.restrict_restrict measurableSet_closedBall]
  refine (hsmall _ ((Measure.restrict_apply_le _ _).trans_lt (lt_of_le_of_lt ?_ hr))).le
  rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
    Real.volume_closedBall]
  gcongr

/-- Energy that is small on small squares for a tail of a sequence of maps of finite Dirichlet
integral is so for the whole sequence. -/
theorem exists_radius_small_energy_of_eventually {f : ℕ → ℝ × ℝ → W}
    (hf : ∀ n, dirichletIntegral (f n) univ ≠ ⊤) {η : ℝ} (hη : 0 < η) {r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (f n) w‖ ^ 2) ≤ ENNReal.ofReal η) :
    ∃ r' > (0 : ℝ), ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r',
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (f n) w‖ ^ 2) ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  choose ρ hρ hρs using fun n => exists_radius_small_energy (hf n) hη
  have hne : (insert r ((Finset.range K).image ρ)).Nonempty := Finset.insert_nonempty _ _
  refine ⟨(insert r ((Finset.range K).image ρ)).min' hne, ?_, fun n z hz s hs => ?_⟩
  · simp only [gt_iff_lt, Finset.lt_min'_iff, Finset.forall_mem_insert, Finset.forall_mem_image]
    exact ⟨hr, fun n _ => hρ n⟩
  · by_cases hn : K ≤ n
    · exact hK n hn z hz s (hs.trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _)))
    · exact hρs n z s (hs.trans (Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 (not_le.1 hn))))))

end Energy

variable {D : PointedDiagram} (A : NearlySymmetricData D)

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

end FloerAnalysis.Persistence
