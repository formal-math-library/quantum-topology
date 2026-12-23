/-
Families of structures over the triangle as families for compactness in the charts of the strip.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming
import Canon.Lemmas.FloerAnalysis.TRI.PunctureRetraction

/-!
# Families over the triangle in the three charts

Read through a map of the strip into a compact part of the punctured triangle with bounded
derivatives, a compact continuous family of families of structures over the triangle is a family
for compactness.  For a chart of the triangle there is such a map that gives the structures of
every family at all points at a given distance from the puncture, as far out a family equals the
path of its vertex, which may vary with the family.

## Main results

* `FloerAnalysis.isStructureFamily_comp_family`: the hypotheses of compactness.
* `FloerAnalysis.exists_chartParameter`: the map into the punctured triangle.
* `FloerAnalysis.MultiAnalyticData.exists_structureFamily`,
  `FloerAnalysis.MultiAnalyticData.exists_structureFamily_corner`: the families in the charts.
-/

open Set Filter Metric Complex HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

open FamilySpace (Family familyDomain familyCoefficients familyDeriv triangleCore)

/-! ### A compact family read through a map into the triangle -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- In a preferred chart the coefficients are those of the family at the parameter. -/
theorem chartCoeff_chartAt_family (J : Family E X) (par : ℝ × ℝ → ℂ) (x₀ : X) (z : ℝ × ℝ) (y : E) :
    chartCoeff (chartAt E x₀) (fun w => J (par w)) (z, y) = familyCoefficients J x₀ (par z, y) :=
  (chartCoeff_chartAt (fun _ : Unit => fun _ => J (par z)) () x₀ (0, 0) y).trans
    (congrFun (pathInChart_eq_coefficients (fun _ => J (par z)) x₀) (0, y))

/-- In any chart they are conjugate to these. -/
theorem chartCoeff_family_change {φ : OpenPartialHomeomorph X E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (J : Family E X) (par : ℝ × ℝ → ℂ) {x₀ : X}
    (z : ℝ × ℝ) {y : E} (hy : y ∈ chartOverlap φ (chartAt E x₀)) :
    chartCoeff φ (fun w => J (par w)) (z, y) = chartConjugation φ (chartAt E x₀) y
      (familyCoefficients J x₀ (par z, chartAt E x₀ (φ.symm y))) := by
  rw [chartCoeff_change hφ (IsManifold.chart_mem_maximalAtlas x₀) _ _ hy,
    chartCoeff_chartAt_family]

variable [FiniteDimensional ℝ E] {ι : Type*} [TopologicalSpace ι] {K : ι → Family E X}

/-- The coefficients of a continuous family of smooth families are jointly continuous. -/
theorem continuousOn_chartCoeff_family (hK : Continuous K)
    (hsm : ∀ i x, ContDiffOn ℝ ∞ (familyCoefficients (K i) x) (familyDomain E x))
    {φ : OpenPartialHomeomorph X E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) :
    ContinuousOn (fun a : ι × (ℂ × E) => chartCoeff φ (fun _ => K a.1 a.2.1) ((0, 0), a.2.2))
      (univ ×ˢ (puncturedTriangle ×ˢ φ.target)) := by
  rintro ⟨i₀, q₀, y₀⟩ ⟨-, hq₀, hy₀⟩
  set x₀ := φ.symm y₀ with hx₀
  set ψ := chartAt E x₀ with hψ
  have hψa : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x₀
  have ho := isOpen_chartOverlap φ ψ
  have hy₀' : y₀ ∈ chartOverlap φ ψ := ⟨hy₀, mem_chart_source E x₀⟩
  have hgm : MapsTo (fun a : ι × (ℂ × E) => (ψ ∘ φ.symm) a.2.2)
      ((fun a => a.2.2) ⁻¹' chartOverlap φ ψ) (extChartAt 𝓘(ℝ, E) x₀).target := fun a ha => by
    simpa using ψ.map_source ha.2
  set Q : Set (Family E X) :=
    {J | ∀ x, ContDiffOn ℝ ∞ (familyCoefficients J x) (familyDomain E x)} with hQ
  have hc := FamilySpace.continuousOn_familyCoefficients (Q := Q) (fun J hJ => hJ) x₀
  have hNmem : (fun a : ι × (ℂ × E) => a.2.2) ⁻¹' chartOverlap φ ψ ∈ 𝓝 (i₀, (q₀, y₀)) :=
    (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds (ho.mem_nhds hy₀')
  refine (continuousWithinAt_inter hNmem).1 ?_
  have h1 : ContinuousOn (fun a : ι × (ℂ × E) => chartConjugation φ ψ a.2.2)
      ((fun a => a.2.2) ⁻¹' chartOverlap φ ψ) :=
    (contDiffOn_chartConjugation hφ hψa).continuousOn.comp
      (continuous_snd.comp continuous_snd).continuousOn fun _ ha => ha
  have h2 : ContinuousOn
      (fun a : ι × (ℂ × E) => familyCoefficients (K a.1) x₀ (a.2.1, (ψ ∘ φ.symm) a.2.2))
      (univ ×ˢ (puncturedTriangle ×ˢ φ.target) ∩ (fun a => a.2.2) ⁻¹' chartOverlap φ ψ) := by
    refine hc.comp (f := fun a : ι × (ℂ × E) =>
      ((⟨K a.1, hsm a.1⟩ : Q), (a.2.1, (ψ ∘ φ.symm) a.2.2))) ?_
      fun a ha => ⟨mem_univ _, ha.1.2.1, hgm ha.2⟩
    refine ((hK.comp continuous_fst).subtype_mk _).continuousOn.prodMk
      ((continuous_fst.comp continuous_snd).continuousOn.prodMk ?_)
    exact (contDiffOn_chartChange hφ hψa).continuousOn.comp
      (continuous_snd.comp continuous_snd).continuousOn fun _ ha => ha.2
  refine (((h1.mono inter_subset_right).clm_apply h2).congr fun a ha => ?_) _
    ⟨⟨mem_univ _, hq₀, hy₀⟩, hy₀'⟩
  exact chartCoeff_family_change hφ (K a.1) (fun _ => a.2.1) (0, 0) ha.2

/-- The points of the closed disc farther than `1/(n + 2)` from the vertices. -/
theorem exists_uniqueDiffOn_core (n : ℕ) :
    ∃ U : Set ℂ, UniqueDiffOn ℝ U ∧ triangleCore n ⊆ U ∧ U ⊆ triangleCore (n + 1) := by
  refine ⟨closedBall 0 1 ∩ ⋂ v ∈ ({-I, -1, I} : Set ℂ), (closedBall v (1 / (n + 2 : ℝ)))ᶜ,
    (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
      ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)⟩).inter
      ((toFinite _).isOpen_biInter fun v _ => isClosed_closedBall.isOpen_compl), ?_, ?_⟩
  · refine inter_subset_inter_right _ (iInter₂_mono fun v _ => compl_subset_compl.2
      (closedBall_subset_ball (one_div_lt_one_div_of_lt (by positivity) (by linarith))))
  · refine inter_subset_inter_right _ (iInter₂_mono fun v _ => compl_subset_compl.2 ?_)
    refine (ball_subset_closedBall).trans (closedBall_subset_closedBall (le_of_eq ?_))
    push_cast
    ring

/-- On a small piece of a chart the coefficients of a compact family, read through a map of the
strip into a core of the triangle with bounded derivatives, have bounded derivatives. -/
theorem exists_familyBounds_piece [CompactSpace ι] (hK : Continuous K)
    (hsm : ∀ i x, ContDiffOn ℝ ∞ (familyCoefficients (K i) x) (familyDomain E x))
    {par : ℝ × ℝ → ℂ} (hpar : HasUniformDerivBounds ⊤ (fun _ : ι => par) (Icc (0 : ℝ) 1 ×ˢ univ))
    {n : ℕ} (hparm : MapsTo par (Icc (0 : ℝ) 1 ×ˢ univ) (triangleCore n))
    {φ : OpenPartialHomeomorph X E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {y p : E}
    {r : ℝ} (hr : 0 < r) (hsub : closedBall y r ⊆ φ.target) (hp : p ∈ closedBall y r) :
    ∃ ρ > 0, HasUniformDerivBounds ⊤ (fun i => chartCoeff φ fun w => K i (par w))
      ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ (closedBall y r ∩ closedBall p ρ)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set x₀ := φ.symm p with hx₀
  set ψ := chartAt E x₀ with hψ
  have hψa : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x₀
  have hp' : p ∈ chartOverlap φ ψ := ⟨hsub hp, mem_chart_source E x₀⟩
  set g : E → E := ψ ∘ φ.symm with hg
  have hgc : ContinuousAt g p :=
    ((contDiffOn_chartChange hφ hψa).continuousOn).continuousAt
      ((isOpen_chartOverlap φ ψ).mem_nhds hp')
  obtain ⟨σ, hσ, hσs⟩ := nhds_basis_closedBall.mem_iff.1
    (ψ.open_target.mem_nhds (ψ.map_source hp'.2 : g p ∈ ψ.target))
  obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem ((isOpen_chartOverlap φ ψ).mem_nhds hp')
      (hgc.preimage_mem_nhds (closedBall_mem_nhds _ hσ)))
  refine ⟨ρ, hρ, ?_⟩
  set B : Set E := closedBall y r ∩ closedBall p ρ with hB
  have hBc : IsCompact B := (isCompact_closedBall y r).inter_right isClosed_closedBall
  have hBu : UniqueDiffOn ℝ B := by
    refine uniqueDiffOn_convex ((convex_closedBall y r).inter (convex_closedBall p ρ)) ?_
    have hcl : p ∈ closure (ball y r) := by rw [closure_ball y hr.ne']; exact hp
    obtain ⟨q, hq, hqy⟩ := mem_closure_iff_nhds.1 hcl (ball p ρ) (ball_mem_nhds p hρ)
    exact ⟨q, interior_maximal (inter_subset_inter ball_subset_closedBall ball_subset_closedBall)
      (isOpen_ball.inter isOpen_ball) ⟨hqy, hq⟩⟩
  have hBs : B ⊆ chartOverlap φ ψ := fun q hq => (hρs hq.2).1
  obtain ⟨U, hUu, hnU, hUn⟩ := exists_uniqueDiffOn_core n
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set T : Set (ℂ × E) := U ×ˢ closedBall (g p) σ with hT
  set L : Set (ℂ × E) := triangleCore (n + 1) ×ˢ closedBall (g p) σ with hL
  have hLc : IsCompact L :=
    (FamilySpace.isCompact_triangleCore _).prod (isCompact_closedBall _ _)
  have hLs : L ⊆ familyDomain E x₀ :=
    prod_mono (FamilySpace.triangleCore_subset _) (hσs.trans (by simp [hψ]))
  have hTL : T ⊆ L := prod_mono hUn subset_rfl
  have hTu : UniqueDiffOn ℝ T := hUu.prod (uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨g p, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ hσ)⟩)
  have hDu : UniqueDiffOn ℝ (familyDomain E x₀) :=
    FamilySpace.uniqueDiffOn_puncturedTriangle.prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  -- the coefficients in the preferred chart
  have hF : HasUniformDerivBounds ⊤ (fun i => familyCoefficients (K i) x₀) T := by
    refine ⟨fun i => (hsm i x₀).mono (hTL.trans hLs), fun k _ => ?_⟩
    have hloc : ∀ i₀, ∃ V ∈ 𝓝 i₀, ∃ C, ∀ i ∈ V, ∀ q ∈ T,
        ‖iteratedFDerivWithin ℝ k (familyCoefficients (K i) x₀) T q‖ ≤ C := by
      intro i₀
      obtain ⟨C, hC⟩ := hLc.exists_bound_of_continuousOn
        (((hsm i₀ x₀).continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
          hDu).mono hLs)
      refine ⟨_, FamilySpace.tendstoUniformlyOn_familyDeriv_iff.1
        (FamilySpace.tendsto_nhds_iff.1 (hK.tendsto i₀) x₀ k L hLc hLs) 1 one_pos, C + 1,
        fun i hi q hq => ?_⟩
      rw [iteratedFDerivWithin_subset (hTL.trans hLs) hTu hDu
        ((hsm i x₀).of_le (by exact_mod_cast le_top)) hq]
      have key : ∀ (M : Type _) [SeminormedAddCommGroup M] (u v : M), dist v u < 1 →
          ‖u - v‖ < 1 := fun M _ u v h => by rwa [dist_comm, dist_eq_norm] at h
      have h1 := key (ContinuousMultilinearMap ℝ (fun _ : Fin k => ℂ × E) (E →L[ℝ] E)) _ _
        (hi q (hTL hq))
      exact (norm_le_insert' _ _).trans (add_le_add (hC q (hTL hq)) h1.le)
    choose V hV C hC using hloc
    obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover V fun i _ => hV i
    refine ⟨∑ i ∈ s, |C i|, fun i q hq => ?_⟩
    obtain ⟨i₀, hi₀, hi⟩ := mem_iUnion₂.1 (hs (mem_univ i))
    exact (hC i₀ i hi q hq).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) hi₀))
  -- change the chart and insert the map into the triangle
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_closedStrip
  have hQu : UniqueDiffOn ℝ (S ×ˢ B) := hSu.prod hBu
  have hEu : UniqueDiffOn ℝ ((univ : Set (ℝ × ℝ)) ×ˢ B) := uniqueDiffOn_univ.prod hBu
  have hpar' : HasUniformDerivBounds ⊤ (fun _ : ι => fun q : (ℝ × ℝ) × E => par q.1) (S ×ˢ B) :=
    hpar.comp_clm hSu (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E)
      (by simpa [← prod_univ] using hSu.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := E)))
      hQu fun q hq => hq.1
  have hsnd : ContinuousLinearMap.snd ℝ (ℝ × ℝ) E ⁻¹' B = (univ : Set (ℝ × ℝ)) ×ˢ B := by
    ext q; simp
  have hg' : HasUniformDerivBounds ⊤ (fun _ : ι => fun q : (ℝ × ℝ) × E => g q.2) (S ×ˢ B) :=
    (HasUniformDerivBounds.of_contDiffOn_isCompact (contDiffOn_chartChange hφ hψa)
      (isOpen_chartOverlap φ ψ).uniqueDiffOn hBc hBs subset_rfl hBu).comp_clm hBu
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E) (hsnd ▸ hEu) hQu fun q hq => hq.2
  have hc : HasUniformDerivBounds ⊤
      (fun _ : ι => fun q : (ℝ × ℝ) × E => chartConjugation φ ψ q.2) (S ×ˢ B) :=
    (HasUniformDerivBounds.of_contDiffOn_isCompact (contDiffOn_chartConjugation hφ hψa)
      (isOpen_chartOverlap φ ψ).uniqueDiffOn hBc hBs subset_rfl hBu).comp_clm hBu
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E) (hsnd ▸ hEu) hQu fun q hq => hq.2
  refine (hc.clm_apply (hF.comp (hpar'.prodMk hg' hQu) hTu hQu
    fun _ q hq => ⟨hnU (hparm hq.1), (hρs hq.2.2).2⟩) hQu).congr fun i q hq => ?_
  exact chartCoeff_family_change hφ (K i) par q.1 (hBs hq.2)

/-- **A compact family over the triangle as a family for compactness.**  Read through a map of
the strip into a core of the triangle with bounded derivatives, a compact continuous family for
which the subspaces that straighten the two sets are totally real at all parameters satisfies the
hypotheses of compactness. -/
theorem isStructureFamily_comp_family [CompactSpace ι] (hK : Continuous K)
    (hsm : ∀ i x, ContDiffOn ℝ ∞ (familyCoefficients (K i) x) (familyDomain E x))
    (hsq : ∀ i, ∀ q ∈ puncturedTriangle, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      K i q x (K i q x v) = -v)
    {par : ℝ × ℝ → ℂ} (hpar : HasUniformDerivBounds ⊤ (fun _ : ι => par) (Icc (0 : ℝ) 1 ×ˢ univ))
    {n : ℕ} (hparm : MapsTo par (Icc (0 : ℝ) 1 ×ˢ univ) (triangleCore n)) {T₀ T₁ : Set X}
    (htr : ∀ T ∈ ({T₀, T₁} : Set (Set X)), ∀ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E),
      IsStraightened φ L T → ∀ i, ∀ q ∈ puncturedTriangle, ∀ y ∈ φ.target, y ∈ L → ∀ v ∈ L,
        chartCoeff φ (fun _ => K i q) ((0, 0), y) v ∈ L → v = 0) :
    IsStructureFamily T₀ T₁ fun i w => K i (par w) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hcore := FamilySpace.triangleCore_subset n
  -- uniform total reality
  have key : ∀ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X →
      (∀ i, ∀ q ∈ puncturedTriangle, ∀ y ∈ φ.target, y ∈ L → ∀ v ∈ L,
        chartCoeff φ (fun _ => K i q) ((0, 0), y) v ∈ L → v = 0) →
      ∀ A ⊆ φ.target, IsCompact A → ∃ c : ℝ, ∀ i, ∀ q ∈ triangleCore n, ∀ y ∈ A, y ∈ L →
        ∀ v ∈ L, ∀ w ∈ L, ‖v‖ ≤ c * ‖chartCoeff φ (fun _ => K i q) ((0, 0), y) v - w‖ := by
    intro φ L hφ h A hA hAc
    have hLc : IsClosed (L : Set E) := L.closed_of_finiteDimensional
    set C : Set ((ι × (ℂ × E)) × E) :=
      (univ ×ˢ (triangleCore n ×ˢ (A ∩ L))) ×ˢ ((L : Set E) ∩ Metric.sphere 0 1) with hC
    have hCc : IsCompact C := (isCompact_univ.prod
      ((FamilySpace.isCompact_triangleCore n).prod (hAc.inter_right hLc))).prod
      ((isCompact_sphere 0 1).inter_left hLc)
    set f : (ι × (ℂ × E)) × E → ℝ := fun a =>
      infDist (chartCoeff φ (fun _ => K a.1.1 a.1.2.1) ((0, 0), a.1.2.2) a.2) (L : Set E) with hf
    have hfc : ContinuousOn f C :=
      (continuous_infDist_pt _).comp_continuousOn (((continuousOn_chartCoeff_family hK hsm hφ).comp
        continuous_fst.continuousOn fun a ha => ⟨mem_univ _, hcore ha.1.2.1, hA ha.1.2.2.1⟩)
        |>.clm_apply continuous_snd.continuousOn)
    have hpos : ∀ a ∈ C, 0 < f a := fun a ha => by
      refine (hLc.notMem_iff_infDist_pos ⟨0, L.zero_mem⟩).1 fun hmem => ?_
      have hv := h a.1.1 _ (hcore ha.1.2.1) _ (hA ha.1.2.2.1) ha.1.2.2.2 _ ha.2.1 hmem
      simpa [hv] using ha.2.2
    obtain ⟨c, hc, hcle⟩ : ∃ c > 0, ∀ a ∈ C, c ≤ f a := by
      rcases C.eq_empty_or_nonempty with hCe | hCn
      · exact ⟨1, one_pos, fun a ha => absurd ha (hCe ▸ notMem_empty a)⟩
      · obtain ⟨a, ha, hmin⟩ := hCc.exists_isMinOn hCn hfc
        exact ⟨f a, hpos a ha, fun b hb => hmin hb⟩
    refine ⟨1 / c, fun i q hq y hy hyL v hv w hw => ?_⟩
    rw [one_div_mul_eq_div, le_div_iff₀ hc]
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    set F := chartCoeff φ (fun _ => K i q) ((0, 0), y) with hFd
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hm : ((i, (q, y)), ‖v‖⁻¹ • v) ∈ C :=
      ⟨⟨mem_univ _, hq, hy, hyL⟩, L.smul_mem _ hv, by simp [norm_smul, hn.ne']⟩
    have hle : c ≤ ‖F (‖v‖⁻¹ • v) - ‖v‖⁻¹ • w‖ := by
      refine (hcle _ hm).trans ?_
      rw [← dist_eq_norm]
      exact infDist_le_dist_of_mem (L.smul_mem _ hw)
    rw [map_smul, ← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_eq_div,
      le_div_iff₀ hn] at hle
    linarith [mul_comm c ‖v‖]
  have hline : ∀ T ∈ ({T₀, T₁} : Set (Set X)), ∀ (φ : OpenPartialHomeomorph X E)
      (L : Submodule ℝ E), IsStraightened φ L T → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ A ⊆ φ.target,
      IsCompact A → ∃ c : ℝ, ∀ i t, ∀ y ∈ A, y ∈ L → ∀ v ∈ L, ∀ w ∈ L,
        ‖v‖ ≤ c * ‖chartCoeff φ (fun z => K i (par z)) ((σ, t), y) v - w‖ := by
    intro T hT φ L hφ σ hσ A hA hAc
    obtain ⟨c, hc⟩ := key φ L hφ.1 (htr T hT φ L hφ) A hA hAc
    exact ⟨c, fun i t y hy hyL v hv w hw => hc i _ (hparm ⟨hσ, mem_univ _⟩) y hy hyL v hv w hw⟩
  refine ⟨fun i z hz x v => hsq i _ (hcore (hparm hz)) x v, fun φ hφ y r hr hsub => ?_,
    fun φ L h => hline T₀ (Or.inl rfl) φ L h 0 ⟨le_rfl, zero_le_one⟩,
    fun φ L h => hline T₁ (Or.inr rfl) φ L h 1 ⟨zero_le_one, le_rfl⟩⟩
  choose ρ hρ hb using fun p : E => fun hp : p ∈ closedBall y r =>
    exists_familyBounds_piece hK hsm hpar hparm hφ hr hsub hp
  have hloc : ∀ (p : E) (hp : p ∈ closedBall y r),
      (S ×ˢ closedBall y r) ∩ (univ ×ˢ ball p (ρ p hp)) =
        (S ×ˢ (closedBall y r ∩ closedBall p (ρ p hp))) ∩ (univ ×ˢ ball p (ρ p hp)) := 
      fun p hp => by
    ext ⟨z, w⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and]
    exact ⟨fun h => ⟨⟨h.1.1, h.1.2, ball_subset_closedBall h.2⟩, h.2⟩,
      fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩⟩
  obtain ⟨s, hs⟩ := (isCompact_closedBall y r).elim_finite_subcover
    (fun p : closedBall y r => ball (p : E) (ρ p p.2)) (fun _ => isOpen_ball)
    fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, mem_ball_self (hρ _ _)⟩
  refine ⟨fun i => contDiffOn_of_locally_contDiffOn fun q hq =>
    ⟨univ ×ˢ ball q.2 (ρ q.2 hq.2), isOpen_univ.prod isOpen_ball,
      ⟨mem_univ _, mem_ball_self (hρ _ _)⟩, ?_⟩, fun k hk => ?_⟩
  · rw [hloc]
    exact ((hb q.2 hq.2).1 i).mono inter_subset_left
  · choose C hC using fun p : closedBall y r => (hb p p.2).2 k hk
    refine ⟨∑ p ∈ s, |C p|, fun i q hq => ?_⟩
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hs hq.2)
    have ho : IsOpen ((univ : Set (ℝ × ℝ)) ×ˢ ball (p : E) (ρ p p.2)) :=
      isOpen_univ.prod isOpen_ball
    have hmem : q ∈ (univ : Set (ℝ × ℝ)) ×ˢ ball (p : E) (ρ p p.2) := ⟨mem_univ _, hqp⟩
    rw [← iteratedFDerivWithin_inter_open ho hmem, hloc p p.2,
      iteratedFDerivWithin_inter_open ho hmem]
    exact (hC p i q ⟨hq.1, hq.2, ball_subset_closedBall hqp⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) hp))

end General

/-! ### The charts -/

/-- A compact subset of the punctured triangle lies in a core. -/
theorem exists_subset_triangleCore {B : Set ℂ} (hB : IsCompact B) (h : B ⊆ puncturedTriangle) :
    ∃ n, B ⊆ triangleCore n := by
  have hev : ∀ᶠ n : ℕ in atTop, ∀ v ∈ ({-I, -1, I} : Set ℂ), B ⊆ (ball v (1 / (n + 1 : ℝ)))ᶜ := by
    refine (toFinite ({-I, -1, I} : Set ℂ)).eventually_all.2 fun v hv => ?_
    obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.1
      (hB.isClosed.isOpen_compl.mem_nhds fun hb => (h hb).2 hv)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with n hn
    exact subset_compl_comm.1 ((ball_subset_ball hn.le).trans hδB)
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨n, subset_inter (fun z hz => (h hz).1) (subset_iInter₂ hn)⟩

/-- The coordinate of a point of the closed strip lies over `[0, 1]`. -/
theorem re_coord_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    ((p.1 : ℂ) + p.2 * I).re ∈ Icc (0 : ℝ) 1 := by
  rw [re_coord]; exact hp.1

/-- **The map into the punctured triangle in a chart** whose punctures are the origin and, if
`η` is true, `(1, 0)`: away from these it is the chart up to the time `a` and keeps `s` and the
two half lines beyond. -/
theorem exists_chartParameter (ι : Type*) (η : Bool) {r : ℂ} (hr : ‖r‖ = 1)
    (havoid : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ≠ (0, 0) → (η = true → p ≠ (1, 0)) →
      discChart r (p.1 + p.2 * I) ∉ triangleVertices)
    {ε a : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (ha : 1 ≤ a) :
    ∃ (n : ℕ) (par : ℝ × ℝ → ℂ), MapsTo par (Icc (0 : ℝ) 1 ×ˢ univ) (triangleCore n) ∧
      HasUniformDerivBounds ⊤ (fun _ : ι => par) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ε < dist z (0, 0) →
        (η = true → ε < dist z (1, 0)) → ∃ u : ℝ, par z = discChart r (z.1 + u * I) ∧
          (|z.2| ≤ a → u = z.2) ∧ (a ≤ z.2 → a ≤ u) ∧ (z.2 ≤ -a → u ≤ -a) := by
  obtain ⟨ρ, B, hBc, hBS, h0, h1, hmaps, hρ, hagree⟩ :=
    exists_punctureRetraction ι η hε hε4 ha
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set f : ℝ × ℝ → ℂ := fun p => discChart r (p.1 + p.2 * I) with hf
  have hfd : ContDiffOn ℝ ∞ f S := fun p hp => by
    refine (contDiffAt_const.mul ((StripDisc.contDiffAt_stripMap ?_).comp p
      (f := fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * I) ?_)).contDiffWithinAt
    · exact exp_pi_I_mul_add_I_ne_zero (re_coord_mem hp).1 (re_coord_mem hp).2
    · exact ((ofRealCLM.contDiff.comp contDiff_fst).add
        ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffAt
  have hfB : f '' B ⊆ puncturedTriangle := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨mem_closedBall_zero_iff.2 (norm_discChart_le hr (re_coord_mem (hBS hp))),
      havoid p (hBS hp) (fun h => h0 (h ▸ hp)) fun hη h => h1 hη (h ▸ hp)⟩
  obtain ⟨n, hn⟩ := exists_subset_triangleCore (hBc.image_of_continuousOn
    (hfd.continuousOn.mono hBS)) hfB
  refine ⟨n, f ∘ ρ, fun z hz => hn ⟨ρ z, hmaps hz, rfl⟩, ?_, fun z hz hz0 hz1 => ?_⟩
  · have hSu := uniqueDiffOn_closedStrip
    obtain ⟨R, hR⟩ := (hBc.image continuous_snd).isBounded.subset_closedBall 0
    set Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(|R| + 1)) (|R| + 1) with hQ
    have hBQ : B ⊆ Q := fun p hp => by
      have hpR := hR ⟨p, hp, rfl⟩
      rw [mem_closedBall, Real.dist_eq, sub_zero] at hpR
      exact ⟨(hBS hp).1, abs_le.1 (hpR.trans (by linarith [le_abs_self R]))⟩
    have hQu : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc zero_lt_one).prod
      (uniqueDiffOn_Icc (by linarith [abs_nonneg R]))
    exact (HasUniformDerivBounds.of_contDiffOn_isCompact hfd hSu
      (isCompact_Icc.prod isCompact_Icc) (prod_mono subset_rfl (subset_univ _)) subset_rfl
      hQu).comp hρ hQu hSu fun _ z hz => hBQ (hmaps hz)
  · obtain ⟨h1', h2, h3, h4⟩ := hagree z hz hz0 hz1
    exact ⟨(ρ z).2, by simp only [Function.comp_apply, hf, h1'], h2, h3, h4⟩

/-- The quotient that defines the ends is `e^{-π t}` on the strip. -/
theorem norm_quotient_stripMap {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    ‖1 + I * stripMap w‖ = Real.exp (-(π * w.im)) * ‖1 - I * stripMap w‖ := by
  have hE := exp_pi_I_mul_add_I_ne_zero hw.1 hw.2
  have h := congrArg (‖·‖) (halfPlanePoint_stripMap hE)
  have hne : ‖1 - I * stripMap w‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 => stripMap_ne_neg_I hE
    (by linear_combination I * h0 + stripMap w * I_mul_I)
  simp only [halfPlanePoint, norm_div, norm_mul, norm_I, one_mul, norm_exp] at h
  rw [div_eq_iff hne] at h
  rw [h]
  simp

/-- A point of the strip before `-T` lies in the incoming end. -/
theorem stripMap_mem_incomingEnd {T : ℝ} {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) (h : w.im < -T) :
    stripMap w ∈ incomingEnd T := by
  have hpos : 0 < ‖1 - I * stripMap w‖ := norm_pos_iff.2 fun h0 =>
    stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)
      (by linear_combination I * h0 + stripMap w * I_mul_I)
  show Real.exp (π * T) * _ < _
  rw [norm_quotient_stripMap hw]
  exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])) hpos

/-- A point of the strip after `T` lies in the outgoing end. -/
theorem stripMap_mem_outgoingEnd {T : ℝ} {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) (h : T < w.im) :
    stripMap w ∈ outgoingEnd T := by
  have hpos : 0 < ‖1 - I * stripMap w‖ := norm_pos_iff.2 fun h0 =>
    stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)
      (by linear_combination I * h0 + stripMap w * I_mul_I)
  show Real.exp (π * T) * ‖1 + I * stripMap w‖ < _
  rw [norm_quotient_stripMap hw, ← mul_assoc, ← Real.exp_add]
  calc Real.exp (π * T + -(π * w.im)) * ‖1 - I * stripMap w‖ < 1 * ‖1 - I * stripMap w‖ :=
        mul_lt_mul_of_pos_right (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])) hpos
    _ = _ := one_mul _

/-- The chart at `-1` avoids the vertices off `(0, 0)` and `(1, 0)`. -/
theorem cornerChart_notMem_vertices {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (h0 : p ≠ (0, 0)) (h1 : p ≠ (1, 0)) : discChart (-I) (p.1 + p.2 * I) ∉ triangleVertices := by
  have hw := re_coord_mem hp
  have hone : stripMap 1 = 1 := by
    have he : cexp (π * I * 1) = -1 := by rw [mul_one, exp_pi_mul_I]
    rw [stripMap, he, div_eq_iff (fun h => by simpa using congrArg Complex.im h)]
    linear_combination I_mul_I
  simp only [triangleVertices, discChart, mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨fun h => h1 ?_, fun h => stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2) ?_,
    fun h => h0 ?_⟩
  · have h' : stripMap ((p.1 : ℂ) + p.2 * I) = stripMap 1 := by
      rw [hone]; linear_combination I * h + (stripMap ((p.1 : ℂ) + p.2 * I) - 1) * I_mul_I
    have h'' := congrArg stripInv h'
    rw [stripInv_stripMap hw, stripInv_stripMap (by simp)] at h''
    exact Prod.ext (by simpa using congrArg Complex.re h'') (by simpa using congrArg Complex.im h'')
  · linear_combination I * h + stripMap ((p.1 : ℂ) + p.2 * I) * I_mul_I
  · have h' := (stripMap_eq_neg_one_iff hw).1
      (by linear_combination I * h + (stripMap ((p.1 : ℂ) + p.2 * I) + 1) * I_mul_I)
    exact Prod.ext (by simpa using congrArg Complex.re h') (by simpa using congrArg Complex.im h')

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (A : MultiAnalyticData D)

/-- The nearly symmetric structures are totally real for every torus, in every chart that
straightens it. -/
theorem totallyReal_curve {F : ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hF : IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric fun _ => F)
    (j : Fin N) {φ : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ)}
    {L : Submodule ℝ (Fin D.d → ℂ)}
    (hφ : IsStraightened φ L (torus (range ∘ D.curve j))) {y : Fin D.d → ℂ} (hy : y ∈ φ.target)
    (hyL : y ∈ L) {v : Fin D.d → ℂ} (hv : v ∈ L)
    (hmem : chartCoeff φ (fun _ => F) ((0, 0), y) v ∈ L) : v = 0 := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 D.two_le
  obtain ⟨i, hij⟩ := exists_ne j
  exact (A.pairData i j hij).totallyReal_upper (J := fun _ => F) hF hφ hy hyL hv hmem

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {a b c : Fin N} (hab : a ≠ b)
  {Jab Jbc Jac : ι → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {K : ι → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : Continuous K)
  (hfam : ∀ o, IsTriangleFamily (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c)
    A.marked A.nearDiagonal A.metric (Jab o) (Jbc o) (Jac o) T (K o))

include hK hfam in
/-- Read through a map into a core, the families are a family for compactness for any two of the
tori. -/
theorem isStructureFamily_comp {par : ℝ × ℝ → ℂ} {n : ℕ}
    (hparm : MapsTo par (Icc (0 : ℝ) 1 ×ˢ univ) (triangleCore n))
    (hpar : HasUniformDerivBounds ⊤ (fun _ : ι => par) (Icc (0 : ℝ) 1 ×ˢ univ)) (i j : Fin N) :
    IsStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      fun o w => K o (par w) := by
  have hpath : ∀ o, ∀ q ∈ puncturedTriangle, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      A.nearDiagonal A.metric fun _ => K o q := fun o q hq => ((hfam o).2.1 q hq).1.2
  refine isStructureFamily_comp_family hK (fun o => contDiffOn_coefficients_family (hfam o).1)
    (fun o q hq x v => (hpath o q hq).1.1 0 ⟨le_rfl, zero_le_one⟩ x v) hpar hparm ?_
  rintro T' (rfl | rfl) φ L hφ o q hq y hy hyL v hv hmem
  · exact A.totallyReal_curve (hpath o q hq) i hφ hy hyL hv hmem
  · exact A.totallyReal_curve (hpath o q hq) j hφ hy hyL hv hmem

include hK hfam in
/-- **The families in the two charts of the strip.** -/
theorem exists_structureFamily {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ι → ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x,
      (∀ i j, IsStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) J) ∧
        ∀ o, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ε < dist z (0, 0) →
          J o z = K o (discChart 1 (z.1 + z.2 * I)) := by
  have havoid : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ≠ (0, 0) →
      discChart 1 (p.1 + p.2 * I) ∉ triangleVertices := fun p hp h0 => by
    rw [discChart, one_mul]
    exact stripMap_notMem_vertices (re_coord_mem hp) fun h => h0
      (Prod.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h))
  obtain ⟨n, par, hparm, hpar, hagree⟩ := exists_chartParameter ι false norm_one
    (fun p hp h0 _ => havoid p hp h0) (lt_min hε (by norm_num : (0 : ℝ) < 1 / 4))
    (min_le_right _ _) (show (1 : ℝ) ≤ |T| + 2 by linarith [abs_nonneg T])
  refine ⟨fun o w => K o (par w), fun i j => A.isStructureFamily_comp hK hfam hparm hpar i j,
    fun o z hz hzε => ?_⟩
  obtain ⟨u, hu, hmid, hhi, hlo⟩ :=
    hagree z hz ((min_le_left _ _).trans_lt hzε) (fun h => absurd h (by simp))
  have hzu : ((z.1, u) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hz.1, mem_univ _⟩
  have hpt : ∀ w : ℝ, w ≠ 0 → discChart 1 ((z.1 : ℂ) + w * I) ∈ puncturedTriangle := fun w hw =>
    ⟨mem_closedBall_zero_iff.2 (norm_discChart_le norm_one (re_coord_mem (p := (z.1, w))
      ⟨hz.1, mem_univ _⟩)), havoid (z.1, w) ⟨hz.1, mem_univ _⟩ fun h => hw (congrArg Prod.snd h)⟩
  have hsc : ∀ w : ℝ, stripCoordinate (discChart 1 ((z.1 : ℂ) + w * I)) = z.1 := fun w => by
    simpa using stripCoordinate_inv_mul_discChart (r := 1) norm_one
      (re_coord_mem (p := (z.1, w)) ⟨hz.1, mem_univ _⟩)
  have hre : ∀ w : ℝ, ((z.1 : ℂ) + w * I).re ∈ Icc (0 : ℝ) 1 := fun w =>
    re_coord_mem (p := (z.1, w)) ⟨hz.1, mem_univ _⟩
  show K o (par z) = _
  rw [hu]
  rcases le_or_gt |z.2| (|T| + 2) with h | h
  · rw [hmid h]
  have hT := le_abs_self T
  have hT' := neg_abs_le T
  rcases lt_abs.1 h with hgt | hlt
  · have hu' := hhi hgt.le
    have hout : ∀ w : ℝ, |T| + 2 ≤ w → discChart 1 ((z.1 : ℂ) + w * I) ∈ outgoingEnd T :=
      fun w hw => by
      rw [discChart, one_mul]
      exact stripMap_mem_outgoingEnd (hre w) (by simp; linarith)
    rw [(hfam o).2.2.2.2 _ (hpt u (by linarith [abs_nonneg T])) (hout u hu'),
      (hfam o).2.2.2.2 _ (hpt z.2 (by linarith [abs_nonneg T])) (hout z.2 hgt.le), hsc, hsc]
  · have hu' := hlo (by linarith)
    have hin : ∀ w : ℝ, w ≤ -(|T| + 2) → discChart 1 ((z.1 : ℂ) + w * I) ∈ incomingEnd T :=
      fun w hw => by
      rw [discChart, one_mul]
      exact stripMap_mem_incomingEnd (hre w) (by simp; linarith)
    rw [(hfam o).2.2.1 _ (hpt u (by linarith [abs_nonneg T])) (hin u hu'),
      (hfam o).2.2.1 _ (hpt z.2 (by linarith [abs_nonneg T])) (hin z.2 (by linarith)), hsc, hsc]

include hK hfam in
/-- **The families in the chart at `-1`.** -/
theorem exists_structureFamily_corner {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ι → ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x,
      (∀ i j, IsStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) J) ∧
        ∀ o, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ε < dist z (0, 0) → ε < dist z (1, 0) →
          z.2 ≤ 0 → J o z = K o (discChart (-I) (z.1 + z.2 * I)) := by
  have hr : ‖(-I : ℂ)‖ = 1 := by simp
  obtain ⟨n, par, hparm, hpar, hagree⟩ := exists_chartParameter ι true hr
    (fun p hp h0 h1 => cornerChart_notMem_vertices hp h0 (h1 rfl))
    (lt_min hε (by norm_num : (0 : ℝ) < 1 / 4)) (min_le_right _ _)
    (show (1 : ℝ) ≤ |T| + 2 by linarith [abs_nonneg T])
  refine ⟨fun o w => K o (par w), fun i j => A.isStructureFamily_comp hK hfam hparm hpar i j,
    fun o z hz hz0 hz1 hneg => ?_⟩
  obtain ⟨u, hu, hmid, -, hlo⟩ := hagree z hz ((min_le_left _ _).trans_lt hz0)
    fun _ => (min_le_left _ _).trans_lt hz1
  have hre : ∀ w : ℝ, ((z.1 : ℂ) + w * I).re ∈ Icc (0 : ℝ) 1 := fun w =>
    re_coord_mem (p := (z.1, w)) ⟨hz.1, mem_univ _⟩
  have hrot : ∀ w : ℝ, I * discChart (-I) ((z.1 : ℂ) + w * I) = stripMap ((z.1 : ℂ) + w * I) :=
    fun w => by rw [discChart]; linear_combination -stripMap ((z.1 : ℂ) + w * I) * I_mul_I
  have hsc : ∀ w : ℝ,
      stripCoordinate (I * discChart (-I) ((z.1 : ℂ) + w * I)) = z.1 := fun w => by
    rw [hrot]
    simpa [discChart] using stripCoordinate_inv_mul_discChart (r := 1) norm_one (hre w)
  have hpt : ∀ w : ℝ, w ≠ 0 → discChart (-I) ((z.1 : ℂ) + w * I) ∈ puncturedTriangle := fun w hw =>
    ⟨mem_closedBall_zero_iff.2 (norm_discChart_le hr (hre w)),
      cornerChart_notMem_vertices (p := (z.1, w)) ⟨hz.1, mem_univ _⟩
        (fun h => hw (congrArg Prod.snd h)) fun h => hw (congrArg Prod.snd h)⟩
  show K o (par z) = _
  rw [hu]
  rcases le_or_gt |z.2| (|T| + 2) with h | h
  · rw [hmid h]
  rw [abs_of_nonpos hneg] at h
  have hu' := hlo (by linarith)
  have hin : ∀ w : ℝ, w ≤ -(|T| + 2) →
      I * discChart (-I) ((z.1 : ℂ) + w * I) ∈ incomingEnd T := fun w hw => by
    rw [hrot]
    exact stripMap_mem_incomingEnd (hre w) (by simp; linarith [neg_abs_le T, le_abs_self T])
  rw [(hfam o).2.2.2.1 _ (hpt u (by linarith [abs_nonneg T])) (hin u hu'),
    (hfam o).2.2.2.1 _ (hpt z.2 (by linarith [abs_nonneg T])) (hin z.2 (by linarith)), hsc, hsc]

end MultiAnalyticData

end FloerAnalysis
