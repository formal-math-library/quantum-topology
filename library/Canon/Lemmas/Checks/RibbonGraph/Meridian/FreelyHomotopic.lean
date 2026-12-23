import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.Checks.RibbonGraph.Meridian.DiagramDiscs
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Lemmas.RibbonGraph.GermStraighten
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.RibbonGraph.Meridian

/-!
# The meridians of an edge of a ribbon graph are freely homotopic

`RibbonGraphB.InManifold.IsMeridian` asks for an embedded disc that the graph meets in one point of
the edge.  Any two such discs, at any two points of the edge, its ends included, have boundaries
that are freely homotopic in the complement of the graph.  So the meridian of an edge is one class
of closed curves, and a cohomology class of degree one has one value on it.

* `Checks.RibbonGraph.homotopic_of_isMeridian`
* `Checks.RibbonGraph.evalLoop_eq_of_isMeridian`
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonGraphB.InManifold Module
open AlgebraicTopology
open scoped ContDiff Manifold Topology

universe v u w

noncomputable section

namespace Checks.RibbonGraph

/-- The images of the standard basis under the differential of a map of space that preserves the
orientation form a right-handed basis. -/
theorem det3_pos_of_preservesAt {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) f p) :
    0 < det3 (fderiv ℝ f p (1, 0, 0)) (fderiv ℝ f p (0, 1, 0)) (fderiv ℝ f p (0, 0, 1)) := by
  have h1 := det_spaceBasis fun i => fderiv ℝ f p (Basis.ofEquivFun spaceCoord i)
  rw [spaceBasis_apply.1, spaceBasis_apply.2.1, spaceBasis_apply.2.2] at h1
  have h2 := (Basis.ofEquivFun spaceCoord).det_comp
    (fderiv ℝ f p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) (Basis.ofEquivFun spaceCoord)
  rw [Basis.det_self, mul_one] at h2
  rw [← h1]
  exact (det_fderiv_pos_of_preservesAt h).trans_eq h2.symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A smooth map of space into a manifold that preserves orientation near the origin, read in the
embedding of a drawing around its value there. -/
theorem exists_reading (P : Drawing C o) {β : ℝ × ℝ × ℝ → M}
    (hβ : ∀ᶠ q in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ β q)
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β 0)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ P.nhd) (h0 : β 0 = P.chart p) :
    ∃ G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, G 0 = p ∧ ContDiffAt ℝ ∞ G 0 ∧
      (∀ᶠ q in 𝓝 0, G q ∈ P.nhd ∧ P.chart (G q) = β q) ∧
      0 < det3 (fderiv ℝ G 0 (1, 0, 0)) (fderiv ℝ G 0 (0, 1, 0)) (fderiv ℝ G 0 (0, 0, 1)) := by
  have hP := P.preservesAt_chart p hp
  have : FiniteDimensional ℝ E := by
    obtain ⟨A, -, -⟩ := hP
    let A' : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] E := A
    exact A'.finiteDimensional
  have hs : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ P.chart q := by
    filter_upwards [P.isOpen_nhd.mem_nhds hp] with q hq
    exact (P.contMDiffOn_chart q hq).contMDiffAt (P.isOpen_nhd.mem_nhds hq)
  have hφ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ P.chart p :=
    hP.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint hs
  have hβ0 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ β 0 := hβ.self_of_nhds
  have hG0 : hφ.localInverse (β 0) = p := by
    rw [h0]
    exact hφ.localInverse_left_inv hφ.localInverse_mem_target
  have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (hφ.localInverse ∘ β) 0 := by
    refine ContMDiffAt.comp 0 ?_ hβ0
    rw [h0]
    exact hφ.localInverse_contMDiffAt
  have hGβ : ∀ᶠ q in 𝓝 0, (hφ.localInverse ∘ β) q ∈ P.nhd ∧
      P.chart ((hφ.localInverse ∘ β) q) = β q := by
    filter_upwards [hG.continuousAt.preimage_mem_nhds (P.isOpen_nhd.mem_nhds
        (by rwa [Function.comp_apply, hG0])),
      hβ0.continuousAt.preimage_mem_nhds (hφ.localInverse_open_source.mem_nhds
        (h0 ▸ hφ.localInverse_mem_source))] with q h1 h2
    exact ⟨h1, hφ.localInverse_right_inv h2⟩
  refine ⟨hφ.localInverse ∘ β, hG0, contMDiffAt_iff_contDiffAt.1 hG, hGβ,
    det3_pos_of_preservesAt ?_⟩
  have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
      P.chart ((hφ.localInverse ∘ β) 0) := by
    rwa [Function.comp_apply, hG0]
  refine h1.of_comp_left ?_ ?_ (hG.mdifferentiableAt (by simp))
  · exact ho.congr_of_eventuallyEq (by filter_upwards [hGβ] with q hq using hq.2.symm)
  · rw [Function.comp_apply, hG0]
    exact hs.self_of_nhds.mdifferentiableAt (by simp)

/-- A meridian of an edge, read in the embedding of a drawing: it is homotopic in the complement of
the graph to the small circles of a disc that crosses the ribbon from below to above and meets the
diagram in its centre only. -/
theorem exists_reading_of_isMeridian (P : Drawing C o) {ρ : Fin P.diagram.graph.ribbons}
    {μ : C(Circle, ↥(P.graph.support)ᶜ)} (h : P.graph.IsMeridian (P.edge ρ) μ) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, G 0 = P.diagram.strand ρ t ∧
      ContDiffAt ℝ 1 G 0 ∧
      0 < det3 (fderiv ℝ G 0 (1, 0, 0)) (fderiv ℝ G 0 (0, 1, 0)) (fderiv ℝ G 0 (0, 0, 1)) ∧
      0 < det3 (fderiv ℝ G 0 (1, 0, 0)) (fderiv ℝ G 0 (0, 1, 0))
        (outward (P.diagram.graph.dir ρ) • deriv (P.diagram.strand ρ) t) ∧
      (∀ᶠ ζ in 𝓝 (0 : ℂ), G (plane ζ) ∈ P.diagram.support → ζ = 0) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, HomotopicOff P.graph.support (fun z => (μ z : M))
        fun z => P.chart (G (plane (r * z))) := by
  obtain ⟨N, β, hN, hdisc, hβ, hinj, ho, hmeet, ⟨X, a, ν, -, hx, ha, hmem⟩, hμ⟩ := h
  have h0N : (0 : ℝ × ℝ × ℝ) ∈ N := hdisc 0 (by simp)
  replace hdisc : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, plane w ∈ N := hdisc
  replace hmeet : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, β (plane w) ∈ P.graph.support → w = 0 := hmeet
  replace hμ : ∀ z : Circle, (μ z : M) = β (plane z) := hμ
  have hβs : ∀ᶠ q in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ β q := by
    filter_upwards [hN.mem_nhds h0N] with q hq
    exact (hβ q hq).contMDiffAt (hN.mem_nhds hq)
  obtain ⟨r, t, ht, b, hb, b', -, c', hz⟩ := P.mem_strands_graph_iff.1 hmem
  have hβ0 : β 0 = P.chart (P.diagram.strand r t) := congrArg Sigma.fst hz
  obtain rfl : r = ρ := P.eq_of_mem_edge ⟨_, ⟨t, ht, rfl⟩, hβ0.symm⟩ hx
  obtain ⟨G, hG0, hG, hGβ, hdet⟩ := exists_reading P hβs (ho 0 h0N) (P.strand_mem_nhd r ht) hβ0
  have hpc : Continuous plane := by
    unfold plane
    fun_prop
  have hplane : Tendsto plane (𝓝 0) (𝓝 0) := hpc.tendsto 0
  refine ⟨t, ht, G, hG0, hG.of_le (by simp), hdet, ?_, ?_, ?_⟩
  · have h1 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0 a : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r t)
          ((b * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) t) :=
      congrArg (fun z => (z.2.1 : E)) hz
    have hpd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r t) :=
      ((P.contMDiffOn_chart _ (P.strand_mem_nhd r ht)).contMDiffAt
        (P.isOpen_nhd.mem_nhds (P.strand_mem_nhd r ht))).mdifferentiableAt (by simp)
    have h2 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0 a : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r t) (fderiv ℝ G 0 a) := by
      rw [← mfderiv_comp_apply_of_eq hG0 hpd (hG.differentiableAt (by simp))]
      have h3 : P.chart ∘ G =ᶠ[𝓝 0] β := by filter_upwards [hGβ] with q hq using hq.2
      rw [h3.mfderiv_eq]
      rfl
    obtain ⟨A, hA, -⟩ := P.preservesAt_chart _ (P.strand_mem_nhd r ht)
    have h3 := A.injective ((hA _).trans ((h1.symm.trans h2).symm.trans (hA _).symm))
    have h4 := det3_map (fderiv ℝ G 0) a
    rw [h3, mul_smul, det3_smul_right] at h4
    exact pos_of_mul_pos_right (h4 ▸ mul_pos ha hdet) hb.le
  · filter_upwards [hplane.eventually hGβ, Metric.closedBall_mem_nhds (0 : ℂ) one_pos]
      with ζ h1 h2 h3
    refine hmeet ζ h2 ?_
    rw [← h1.2]
    exact (P.chart_mem_support_iff h1.1).2 h3
  · obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hplane.eventually hGβ)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hη one_pos)] with r' hr
    have hnorm : ∀ (k : ℝ) (z : Circle), 0 < k → ‖(k * z : ℂ)‖ = k := fun k z hk => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hk.le]
    have hk : ∀ s : unitInterval, 0 < 1 - (s : ℝ) + s * r' ∧ 1 - (s : ℝ) + s * r' ≤ 1 := by
      intro s
      have h1 : r' < 1 := hr.2.trans_le (min_le_right _ _)
      have h2 : (s : ℝ) * (1 - r') ≤ 1 * (1 - r') :=
        mul_le_mul_of_nonneg_right s.2.2 (by linarith)
      have h3 : 0 ≤ (s : ℝ) * (1 - r') := mul_nonneg s.2.1 (by linarith)
      exact ⟨by linarith [hr.1], by linarith⟩
    have hdk : ∀ (s : unitInterval) (z : Circle),
        ((1 - (s : ℝ) + s * r' : ℝ) * z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun s z => by
      rw [mem_closedBall_zero_iff, hnorm _ _ (hk s).1]
      exact (hk s).2
    have key := HomotopicOff.of_family (B := P.graph.support)
      (H := fun s z => β (plane ((1 - (s : ℝ) + s * r' : ℝ) * z))) ?_ fun s z hs => ?_
    · have e0 : (fun z : Circle => β (plane ((1 - ((0 : unitInterval) : ℝ) +
          ((0 : unitInterval) : ℝ) * r' : ℝ) * z))) = fun z => (μ z : M) :=
        funext fun z => by simp [hμ]
      have e1 : (fun z : Circle => β (plane ((1 - ((1 : unitInterval) : ℝ) +
          ((1 : unitInterval) : ℝ) * r' : ℝ) * z))) =
          fun z : Circle => P.chart (G (plane (r' * z))) :=
        funext fun z => by
          rw [(hball (by
            rw [dist_zero_right, hnorm _ _ hr.1]
            exact hr.2.trans_le (min_le_left _ _))).2]
          simp
      rwa [e0, e1] at key
    · exact hβ.continuousOn.comp_continuous (hpc.comp (by fun_prop)) fun p => hdisc _ (hdk p.1 p.2)
    · have h1 := hmeet _ (hdk s z) hs
      have h2 := hnorm _ z (hk s).1
      rw [h1, norm_zero] at h2
      exact (hk s).1.ne h2

/-- A meridian of an edge of a drawn graph is homotopic, in the complement of the graph, to the
images of the small circles around any inner point of the ribbon that turn by the right-hand
rule. -/
theorem homotopicOff_meridian (P : Drawing C o) {ρ : Fin P.diagram.graph.ribbons}
    {μ : C(Circle, ↥(P.graph.support)ᶜ)} (h : P.graph.IsMeridian (P.edge ρ) μ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {u v : ℝ × ℝ × ℝ}
    (huv : 0 < det3 u v (outward (P.diagram.graph.dir ρ) • deriv (P.diagram.strand ρ) s)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, HomotopicOff P.graph.support (fun z => (μ z : M))
      (P.chart ∘ flatCircle (P.diagram.strand ρ s) u v r) := by
  obtain ⟨t, ht, G, hG0, hG, hdet, hpos, hmeet, hμ⟩ := exists_reading_of_isMeridian P h
  have key : ∀ᶠ r : ℝ in 𝓝[>] 0, HomotopicOff (P.nhd \ P.diagram.support)ᶜ
      (fun z => G (plane (r * z))) (flatCircle (P.diagram.strand ρ s) u v r) := by
    by_cases hρ : P.diagram.graph.annular ρ = true
    · exact homotopicOff_annularDisc P.diagram ρ P.isOpen_nhd P.support_subset_nhd hρ ht hs hG0 hG
        hpos huv
    by_cases ht' : t ∈ Ioo (0 : ℝ) 1
    · exact homotopicOff_innerDisc P.diagram ρ P.isOpen_nhd P.support_subset_nhd ht' hs hG0 hG
        hpos huv
    obtain ⟨e, rfl⟩ : ∃ e, t = level e := by
      rcases ht.1.eq_or_lt with h0 | h0
      · exact ⟨false, h0.symm⟩
      · exact ⟨true, ht.2.eq_of_not_lt fun h1 => ht' ⟨h0, h1⟩⟩
    obtain ⟨c, top, hleg⟩ : ∃ c top, (ρ, e) ∈ P.diagram.graph.legs c top := by
      by_contra! hfree
      obtain ⟨top, a, ha, -⟩ := P.diagram.free_end (ρ, e) ⟨by simpa using hρ, hfree⟩
      cases top <;> simp [Boundary.empty] at ha
    exact homotopicOff_endDisc P.diagram ρ P.isOpen_nhd P.support_subset_nhd hleg hs hG0 hG hdet
      hpos hmeet huv
  filter_upwards [hμ, key] with r h1 h2
  refine h1.trans (h2.map (φ := P.chart) ?_ ?_) <;> rw [compl_compl]
  · exact P.continuousOn_chart.mono sdiff_subset
  · exact fun q hq h => hq.2 ((P.chart_mem_support_iff hq.1).1 h)

/-- **Any two meridians of an edge are freely homotopic** in the complement of the ribbon graph. -/
theorem homotopic_of_isMeridian {T : InManifold C o} {e : Set M} {μ μ' : C(Circle, ↥(T.support)ᶜ)}
    (h : T.IsMeridian e μ) (h' : T.IsMeridian e μ') : μ.Homotopic μ' := by
  have hX := h
  obtain ⟨-, -, -, -, -, -, -, -, ⟨X, -, -, ⟨P, ρ, rfl, rfl, rfl⟩, -⟩, -⟩ := hX
  obtain ⟨u, v, -, huv, -⟩ := P.diagram.exists_transverse_disc_at ρ (s₀ := 1 / 2)
    ⟨by norm_num, by norm_num⟩ isOpen_univ (mem_univ _)
  obtain ⟨r, h1, h2⟩ := ((homotopicOff_meridian P h ⟨by norm_num, by norm_num⟩ huv).and
    (homotopicOff_meridian P h' ⟨by norm_num, by norm_num⟩ huv)).exists
  obtain ⟨F, F', hF, hF', hFF⟩ := h1.trans h2.symm
  obtain rfl : F = μ := ContinuousMap.ext fun z => Subtype.ext (hF z)
  obtain rfl : F' = μ' := ContinuousMap.ext fun z => Subtype.ext (hF' z)
  exact hFF

/-- A class of degree one of the complement of a ribbon graph has the same value on all meridians of
an edge. -/
theorem evalLoop_eq_of_isMeridian {T : InManifold C o} {e : Set M} {A : Type*} [AddCommGroup A]
    (c : singularCohomologyB ℤ ↥(T.support)ᶜ A 1) {μ μ' : C(Circle, ↥(T.support)ᶜ)}
    (h : T.IsMeridian e μ) (h' : T.IsMeridian e μ') :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) c =
      singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ') c := by
  let d : C(ULift.{w} Circle, Circle) := ⟨ULift.down, continuous_uliftDown⟩
  let γ : Path (ULift.up (1 : Circle)) (ULift.up 1) :=
    ((FundamentalGroup.circleLoop (ContinuousMap.id Circle)).map continuous_uliftUp :)
  have key : ∀ ν : C(Circle, ↥(T.support)ᶜ),
      singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop ν) c =
        singularCohomologyB.evalLoop ℤ A γ (singularCohomologyB.map ℤ A 1 (ν.comp d) c) :=
    fun ν => (singularCohomologyB.evalLoop_map (ν.comp d) γ c).symm
  rw [key, key, singularCohomologyB.map_eq_of_homotopic ℤ A 1
    ((homotopic_of_isMeridian h h').comp (.refl d))]

end Checks.RibbonGraph
