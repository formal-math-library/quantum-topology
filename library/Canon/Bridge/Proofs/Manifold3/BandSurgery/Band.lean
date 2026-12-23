/-
Surgery of a surface along a band from one of its sides to the same side.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.ModelSurface
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regular
import Mathlib.Analysis.Convex.PathConnected

/-!
# Surgery along a band at the boundary

A chart along an arc of the boundary with both ends on a surface and both approaching from the
positive side of a level of it carries the model of surgery along a band: the surface is changed
inside the chart alone, where two half discs are replaced by the half tube round the arc. The
result is again a smooth two-sided surface, connected if the surface is.

## Main results

* `Canon.SurgeryBand.isSmoothTwoSidedSurface_surface`
* `Canon.SurgeryBand.isConnected_surface`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

open BandModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}

/-- A direction in a chart, in the hyperplane at points of the boundary, comes from a tangent
vector, tangent to the boundary there, with the same derivatives. -/
theorem exists_mfderiv_eq_of_chart [IsManifold (𝓡∂ 3) ∞ M] {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : M} (hx : x ∈ e.source)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ ∞ φ) {f : M → ℝ}
    (hf : ∀ᶠ y in 𝓝 x, f y = φ (e y).1) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : (e x).1 0 = 0 → w 0 = 0) :
    ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v = fderiv ℝ φ (e x).1 w := by
  set p := (e x).1 with hp
  let line : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight w
  let γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun u => p + line u
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.add line.contDiff
  have hγ0 : γ 0 = p := by simp [γ]
  have htarget : ∀ q, q ∈ (e.extend (𝓡∂ 3)).target ↔
      q ∈ range (𝓡∂ 3) ∧ (𝓡∂ 3).symm q ∈ e.target := fun q => by
    rw [OpenPartialHomeomorph.extend_target, mem_inter_iff, mem_preimage, and_comm]
  have hmem : ∀ᶠ u in 𝓝 0, γ u ∈ (e.extend (𝓡∂ 3)).target := by
    have h1 : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), γ u ∈ range (𝓡∂ 3) := by
      simp only [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq]
      rcases (show (0 : ℝ) ≤ p 0 from (e x).2).eq_or_lt' with h | h
      · exact Eventually.of_forall fun u => by simp [γ, line, h, hw h]
      · have hc : ContinuousAt (fun u => γ u 0) 0 :=
          (show Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 by fun_prop).continuousAt.comp
            hγ.continuous.continuousAt
        have := hc.eventually (eventually_gt_nhds (show 0 < γ 0 0 by rwa [hγ0]))
        exact this.mono fun u hu => le_of_lt hu
    have h2 : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), (𝓡∂ 3).symm (γ u) ∈ e.target := by
      refine ((𝓡∂ 3).continuous_symm.comp hγ.continuous).continuousAt.eventually
        (e.open_target.mem_nhds ?_)
      rw [comp_apply, hγ0, hp, show (e x).1 = (𝓡∂ 3) (e x) from rfl, ModelWithCorners.left_inv]
      exact e.map_source hx
    filter_upwards [h1, h2] with u hu hu' using (htarget _).2 ⟨hu, hu'⟩
  let ψ : EuclideanSpace ℝ (Fin 2) → M := (e.extend (𝓡∂ 3)).symm ∘ γ
  have hψ0 : ψ 0 = x := by
    show (e.extend (𝓡∂ 3)).symm (γ 0) = x
    rw [hγ0]
    exact e.extend_left_inv hx
  have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) ψ 0 := by
    have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) ∞ ψ
        (γ ⁻¹' (e.extend (𝓡∂ 3)).target) 0 :=
      (contMDiffOn_extend_symm he _ (by rw [← OpenPartialHomeomorph.extend_target']
                                        exact hmem.self_of_nhds)).comp 0
        hγ.contMDiff.contMDiffAt.contMDiffWithinAt fun u hu => by
          rw [← OpenPartialHomeomorph.extend_target']
          exact hu
    exact (h1.contMDiffAt hmem).mdifferentiableAt (by simp)
  refine ⟨mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) ψ 0
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)), fun hb => ?_, ?_⟩
  · refine mfderiv_apply_zero_of_eventually_mem_boundary hψd ?_ _
    have hz : p 0 = 0 := (mem_boundary_iff_chart_zero e hx).1 hb
    filter_upwards [hmem] with u hu
    have hs : ψ u ∈ e.source := by
      rw [← e.extend_source (I := 𝓡∂ 3)]
      exact (e.extend (𝓡∂ 3)).map_target hu
    refine (mem_boundary_iff_chart_zero e hs).2 ?_
    have h := (e.extend (𝓡∂ 3)).right_inv hu
    show ((e.extend (𝓡∂ 3)) (ψ u)) 0 = 0
    rw [show (e.extend (𝓡∂ 3)) (ψ u) = γ u from h]
    simp [γ, line, hz, hw hz]
  · have hco : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun y => (e y).1) x :=
      (𝓡∂ 3).contMDiff.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas he hx)
    have hfd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f x :=
      ((hφ.contMDiff.contMDiffAt.comp x hco).congr_of_eventuallyEq hf).mdifferentiableAt (by simp)
    have hcomp : (f ∘ ψ) =ᶠ[𝓝 0] φ ∘ γ := by
      filter_upwards [hmem, (hψd.continuousAt.tendsto).eventually (hψ0.symm ▸ hf)] with u hu hu'
      show f (ψ u) = φ (γ u)
      rw [hu']
      exact congrArg φ ((e.extend (𝓡∂ 3)).right_inv hu)
    have hd : HasFDerivAt (φ ∘ γ) ((fderiv ℝ φ p).comp line) 0 := by
      refine HasFDerivAt.comp 0 ?_ (line.hasFDerivAt.const_add p)
      rw [hγ0]
      exact ((hφ.differentiable (by simp)) p).hasFDerivAt
    have h := (hψ0.symm ▸ hfd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (ψ 0)).hasMFDerivAt.comp 0
      hψd.hasMFDerivAt
    have huniq := h.mfderiv.symm.trans ((hcomp.mfderiv_eq).trans
      (hd.hasMFDerivAt.mfderiv))
    have := DFunLike.congr_fun huniq (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    rw [hψ0] at this
    refine this.trans ?_
    show fderiv ℝ φ p (line (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = _
    simp [line]

/-- The chart and the level for surgery of a surface along a band from its positive side to
itself. -/
structure SurgeryBand (S : Set M) where
  /-- The domain of the level. -/
  dom : Set M
  /-- The level. -/
  level : M → ℝ
  /-- The chart along the band. -/
  chart : OpenPartialHomeomorph M (EuclideanHalfSpace 3)
  /-- The margin at the ends. -/
  margin : ℝ
  isOpen_dom : IsOpen dom
  smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ level dom
  eq_zero : S = {x ∈ dom | level x = 0}
  regular : ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) level x v ≠ (0 : ℝ)
  mem_atlas : chart ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M
  margin_pos : 0 < margin
  margin_lt : margin < 1 / 2
  target_eq : chart.target =
    {p | p.1 1 ∈ Ioo (-margin) (1 + margin) ∧ radiusSq p.1 < 1}
  level_eq : ∀ x ∈ chart.source, x ∈ dom →
    (chart x).1 1 < margin ∧ level x = (chart x).1 1 ∨
      1 - margin < (chart x).1 1 ∧ level x = 1 - (chart x).1 1
  mem_of_end : ∀ x ∈ chart.source, (chart x).1 1 = 0 ∨ (chart x).1 1 = 1 → x ∈ S

namespace SurgeryBand

variable (B : SurgeryBand S)

/-- The coordinates along the band. -/
def coord (x : M) : EuclideanSpace ℝ (Fin 3) := (B.chart x).1

/-- The level after surgery. -/
def fn (x : M) : ℝ :=
  open scoped Classical in
  if x ∈ B.chart.source then BandModel.fn B.margin (B.coord x) else B.level x

/-- The part of the chart where the level changes. -/
def core : Set M :=
  B.chart.symm ''
    {p | p.1 1 ∈ Icc (-(B.margin / 2)) (1 + B.margin / 2) ∧ radiusSq p.1 ≤ 1 / 2}

/-- The surgered surface. -/
def surface : Set M := {x | x ∈ B.dom ∪ B.chart.source ∧ B.fn x = 0}

theorem coord_mem {x : M} (hx : x ∈ B.chart.source) :
    B.coord x 1 ∈ Ioo (-B.margin) (1 + B.margin) ∧ radiusSq (B.coord x) < 1 :=
  B.target_eq.le (B.chart.map_source hx)

theorem mem_iff_of_source {x : M} (hx : x ∈ B.chart.source) :
    x ∈ S ↔ B.coord x 1 = 0 ∨ B.coord x 1 = 1 := by
  refine ⟨fun h => ?_, B.mem_of_end x hx⟩
  obtain ⟨hd, h0⟩ := B.eq_zero.le h
  rcases B.level_eq x hx hd with ⟨-, h'⟩ | ⟨-, h'⟩
  · exact .inl (h'.symm.trans h0)
  · exact .inr (by linarith [show B.level x = 1 - B.coord x 1 from h'])

theorem coreModel_subset_target :
    {p : EuclideanHalfSpace 3 | p.1 1 ∈ Icc (-(B.margin / 2)) (1 + B.margin / 2) ∧
      radiusSq p.1 ≤ 1 / 2} ⊆ B.chart.target := fun p hp => B.target_eq.ge
  ⟨⟨by linarith [hp.1.1, B.margin_pos], by linarith [hp.1.2, B.margin_pos]⟩, by linarith [hp.2]⟩

theorem core_subset : B.core ⊆ B.chart.source :=
  image_subset_iff.2 fun _ hp => B.chart.map_target (B.coreModel_subset_target hp)

theorem mem_core_iff {x : M} : x ∈ B.core ↔ x ∈ B.chart.source ∧
    B.coord x 1 ∈ Icc (-(B.margin / 2)) (1 + B.margin / 2) ∧ radiusSq (B.coord x) ≤ 1 / 2 := by
  refine ⟨fun h => ⟨B.core_subset h, ?_⟩, fun ⟨hx, h⟩ => ⟨_, h, B.chart.left_inv hx⟩⟩
  obtain ⟨p, hp, rfl⟩ := h
  rwa [coord, B.chart.right_inv (B.coreModel_subset_target hp)]

theorem isCompact_image_symm {s : Set (EuclideanHalfSpace 3)} (hs : IsClosed s)
    (hsub : s ⊆ {p : EuclideanHalfSpace 3 |
      p.1 1 ∈ Icc (-(B.margin / 2)) (1 + B.margin / 2) ∧ radiusSq p.1 ≤ 1 / 2}) :
    IsCompact (B.chart.symm '' s) := by
  have hb : IsCompact (Subtype.val ⁻¹' {p : EuclideanSpace ℝ (Fin 3) |
      0 ≤ p 0 ∧ p 1 ∈ Icc (-(B.margin / 2)) (1 + B.margin / 2) ∧ radiusSq p ≤ 1} :
        Set (EuclideanHalfSpace 3)) :=
    (IsClosed.isClosedEmbedding_subtypeVal
      (isClosed_Ici.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
        p 0))).isCompact_preimage isCompact_box
  exact (hb.of_isClosed_subset hs fun p hp =>
    ⟨p.2, (hsub hp).1, (hsub hp).2.trans (by norm_num)⟩).image_of_continuousOn
      (B.chart.continuousOn_symm.mono (hsub.trans B.coreModel_subset_target))

theorem isClosed_coreModel :
    IsClosed {p : EuclideanHalfSpace 3 | p.1 1 ∈ Icc (-(B.margin / 2)) (1 + B.margin / 2) ∧
      radiusSq p.1 ≤ 1 / 2} :=
  (isClosed_Icc.preimage (by fun_prop : Continuous fun p : EuclideanHalfSpace 3 => p.1 1)).inter
    (isClosed_Iic.preimage (contDiff_radiusSq.continuous.comp continuous_subtype_val))

theorem isCompact_core : IsCompact B.core :=
  B.isCompact_image_symm B.isClosed_coreModel subset_rfl

theorem isClosed_core [T2Space M] : IsClosed B.core := B.isCompact_core.isClosed

theorem fn_of_source {x : M} (hx : x ∈ B.chart.source) :
    B.fn x = BandModel.fn B.margin (B.coord x) := if_pos hx

/-- Off the core the level is unchanged. -/
theorem fn_eq_level {x : M} (hx : x ∈ B.dom) (hc : x ∉ B.core) : B.fn x = B.level x := by
  by_cases hs : x ∈ B.chart.source
  · rw [B.fn_of_source hs, fn_eq_of_notMem_core B.margin_pos ((not_and_or.1 fun h =>
      hc (B.mem_core_iff.2 ⟨hs, h⟩)).imp_right fun h => (not_le.1 h).le)]
    rcases B.level_eq x hs hx with ⟨h, e⟩ | ⟨h, e⟩
    · rw [e, coord, crossLevel_of_le B.margin_lt h.le]
    · rw [e, coord, crossLevel_of_ge B.margin_lt h.le]
  · exact if_neg hs

theorem mem_surface_iff_of_source {x : M} (hx : x ∈ B.chart.source) :
    x ∈ B.surface ↔ B.chart x ∈ BandModel.surface B.margin := by
  show _ ∧ B.fn x = 0 ↔ _
  rw [B.fn_of_source hx, and_iff_right (mem_union_right B.dom hx)]
  exact (and_iff_right (B.coord_mem hx).2).symm.trans (and_iff_right (B.coord_mem hx).1).symm

/-- Off the core the surface is unchanged. -/
theorem mem_surface_iff_of_notMem_core {x : M} (hc : x ∉ B.core) : x ∈ B.surface ↔ x ∈ S := by
  by_cases hs : x ∈ B.chart.source
  · rw [B.mem_iff_of_source hs]
    show _ ∧ B.fn x = 0 ↔ _
    rw [B.fn_of_source hs, fn_eq_of_notMem_core B.margin_pos ((not_and_or.1 fun h =>
      hc (B.mem_core_iff.2 ⟨hs, h⟩)).imp_right fun h => (not_le.1 h).le)]
    constructor
    · rintro ⟨-, h⟩
      have hm : B.coord x 1 ∈ Icc (0 : ℝ) 1 := by
        by_contra hn
        exact (crossLevel_neg B.margin_pos B.margin_lt hn).ne h
      by_contra! hn
      exact (crossLevel_pos ⟨hm.1.lt_of_ne' hn.1, hm.2.lt_of_ne hn.2⟩).ne' h
    · rintro (h | h) <;> rw [h]
      exacts [⟨.inr hs, crossLevel_zero B.margin_pos B.margin_lt⟩,
        ⟨.inr hs, crossLevel_one B.margin_pos B.margin_lt⟩]
  · have hfn : B.fn x = B.level x := if_neg hs
    show _ ∧ B.fn x = 0 ↔ _
    rw [hfn, mem_union, or_iff_left hs]
    exact ⟨fun h => B.eq_zero.ge h, fun h => B.eq_zero.le h⟩

/-- The surgered surface is closed. -/
theorem isClosed_surface [T2Space M] (hS : IsClosed S) : IsClosed B.surface := by
  let O : Set M := B.chart.source ∩ B.chart ⁻¹'
    {p | p.1 1 ∈ Ioo (-(B.margin / 2)) (1 + B.margin / 2) ∧ radiusSq p.1 < 1 / 2}
  have hO : IsOpen O := B.chart.isOpen_inter_preimage
    ((isOpen_Ioo.preimage (by fun_prop : Continuous fun p : EuclideanHalfSpace 3 => p.1 1)).inter
      (isOpen_Iio.preimage (contDiff_radiusSq.continuous.comp continuous_subtype_val)))
  have hOc : O ⊆ B.core := fun x hx =>
    B.mem_core_iff.2 ⟨hx.1, Ioo_subset_Icc_self hx.2.1, le_of_lt hx.2.2⟩
  let A : Set (EuclideanHalfSpace 3) := {p | (p.1 1 ∈ Icc (-(B.margin / 2)) (1 + B.margin / 2) ∧
    radiusSq p.1 ≤ 1 / 2) ∧ BandModel.fn B.margin p.1 = 0}
  have hA : IsClosed (B.chart.symm '' A) :=
    (B.isCompact_image_symm (B.isClosed_coreModel.inter (isClosed_singleton.preimage
      (contDiff_fn.continuous.comp continuous_subtype_val))) fun p hp => hp.1).isClosed
  rw [show B.surface = (S \ O) ∪ B.chart.symm '' A from ?_]
  · exact (hS.sdiff hO).union hA
  ext x
  by_cases hc : x ∈ B.core
  · obtain ⟨hs, hm⟩ := B.mem_core_iff.1 hc
    rw [mem_union, show x ∈ B.chart.symm '' A ↔ B.fn x = 0 from ?_]
    · refine ⟨fun h => .inr h.2, fun h => ⟨.inr hs, h.elim (fun hSO => ?_) id⟩⟩
      have hend := (B.mem_iff_of_source hs).1 hSO.1
      have hr : 1 / 2 ≤ radiusSq (B.coord x) := le_of_not_gt fun hlt => hSO.2 ⟨hs, by
        rcases hend with h0 | h0 <;>
          exact ⟨by show B.coord x 1 ∈ _; rw [h0]; constructor <;> linarith [B.margin_pos], hlt⟩⟩
      rw [B.fn_of_source hs]
      exact (fn_eq_zero_iff B.margin_pos B.margin_lt).2 (.inl ⟨hend, hr⟩)
    · constructor
      · rintro ⟨p, hp, rfl⟩
        rw [B.fn_of_source hs, coord, B.chart.right_inv (B.coreModel_subset_target hp.1)]
        exact hp.2
      · exact fun h => ⟨_, ⟨hm, (B.fn_of_source hs).symm.trans h⟩, B.chart.left_inv hs⟩
  · rw [B.mem_surface_iff_of_notMem_core hc]
    refine ⟨fun h => .inl ⟨h, fun h' => hc (hOc h')⟩, ?_⟩
    rintro (h | ⟨p, hp, rfl⟩)
    · exact h.1
    · exact absurd ⟨p, hp.1, rfl⟩ hc

theorem isOpen_ambient : IsOpen (B.dom ∪ B.chart.source) :=
  B.isOpen_dom.union B.chart.open_source

theorem fn_eventuallyEq_of_source {x : M} (hx : x ∈ B.chart.source) :
    B.fn =ᶠ[𝓝 x] fun y => BandModel.fn B.margin (B.coord y) :=
  eventually_of_mem (B.chart.open_source.mem_nhds hx) fun _ hy => B.fn_of_source hy

theorem fn_eventuallyEq_of_notMem [T2Space M] {x : M} (hx : x ∈ B.dom) (hc : x ∉ B.core) :
    B.fn =ᶠ[𝓝 x] B.level :=
  eventually_of_mem ((B.isOpen_dom.sdiff B.isClosed_core).mem_nhds ⟨hx, hc⟩) fun _ hy =>
    B.fn_eq_level hy.1 hy.2

theorem contMDiffAt_coord {x : M} (hx : x ∈ B.chart.source) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B.coord x :=
  (𝓡∂ 3).contMDiff.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas B.mem_atlas hx)

/-- The surgered level is smooth. -/
theorem contMDiffOn_fn [T2Space M] :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ B.fn (B.dom ∪ B.chart.source) := by
  intro x hx
  by_cases hs : x ∈ B.chart.source
  · exact ((contDiff_fn.contMDiff.contMDiffAt.comp x (B.contMDiffAt_coord hs)).congr_of_eventuallyEq
      (B.fn_eventuallyEq_of_source hs)).contMDiffWithinAt
  · have hd : x ∈ B.dom := hx.resolve_right hs
    exact ((B.smooth.contMDiffAt (B.isOpen_dom.mem_nhds hd)).congr_of_eventuallyEq
      (B.fn_eventuallyEq_of_notMem hd fun hc => hs (B.core_subset hc))).contMDiffWithinAt

/-- The surgered level is regular on the surface. -/
theorem regular_fn [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {x : M} (hx : x ∈ B.surface) :
    ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) B.fn x v ≠ (0 : ℝ) := by
  by_cases hs : x ∈ B.chart.source
  · obtain ⟨w, hw, hne⟩ := exists_deriv_fn_ne_zero B.margin_pos B.margin_lt
      (p := B.coord x) ((B.fn_of_source hs).symm.trans hx.2)
    obtain ⟨v, hv, heq⟩ := exists_mfderiv_eq_of_chart B.mem_atlas hs contDiff_fn
      (B.fn_eventuallyEq_of_source hs) hw
    exact ⟨v, hv, fun h => hne (heq.symm.trans h)⟩
  · have hc : x ∉ B.core := fun hc => hs (B.core_subset hc)
    have hxS := (B.mem_surface_iff_of_notMem_core hc).1 hx
    obtain ⟨v, hv, hne⟩ := B.regular x hxS
    exact ⟨v, hv, by rwa [(B.fn_eventuallyEq_of_notMem (B.eq_zero.le hxS).1 hc).mfderiv_eq]⟩

/-- The surgered surface is a smooth two-sided surface. -/
theorem isSmoothTwoSidedSurface_surface [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] (hS : IsClosed S) :
    IsSmoothTwoSidedSurface B.surface :=
  ⟨B.isClosed_surface hS, _, B.fn, B.isOpen_ambient, B.contMDiffOn_fn, rfl,
    fun _ hx => B.regular_fn hx⟩

theorem surface_inter_source :
    B.surface ∩ B.chart.source = B.chart.symm '' BandModel.surface B.margin := by
  ext x
  constructor
  · exact fun ⟨hx, hs⟩ => ⟨_, (B.mem_surface_iff_of_source hs).1 hx, B.chart.left_inv hs⟩
  · rintro ⟨p, hp, rfl⟩
    have ht : p ∈ B.chart.target := B.target_eq.ge ⟨hp.1, hp.2.1⟩
    exact ⟨(B.mem_surface_iff_of_source (B.chart.map_target ht)).2
      (by rwa [B.chart.right_inv ht]), B.chart.map_target ht⟩

theorem isConnected_surface_inter_source : IsConnected (B.surface ∩ B.chart.source) := by
  rw [B.surface_inter_source]
  have := contractibleSpace_surface B.margin_pos B.margin_lt
  exact (isConnected_iff_connectedSpace.2 (inferInstance)).image _
    (B.chart.continuousOn_symm.mono fun p hp => B.target_eq.ge ⟨hp.1, hp.2.1⟩)

/-- The surgered surface is connected. -/
theorem isConnected_surface [T2Space M] (hS : IsClosed S) (hc : IsConnected S) :
    IsConnected B.surface := by
  obtain ⟨a, haF, has⟩ := B.isConnected_surface_inter_source.nonempty
  refine isConnected_iff_connectedSpace.2 (@ConnectedSpace.mk _ _ ?_ ⟨⟨a, haF⟩⟩)
  rw [preconnectedSpace_iff_clopen]
  suffices key : ∀ s : Set B.surface, IsClopen s → (⟨a, haF⟩ : B.surface) ∈ s → s = univ by
    intro s hs
    by_cases h : (⟨a, haF⟩ : B.surface) ∈ s
    · exact .inr (key s hs h)
    · exact .inl (compl_univ_iff.1 (key sᶜ hs.compl h))
  intro s hs ha
  by_contra hne
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem s).1 hne
  -- the chart part lies in `s`
  have hA : ∀ z : B.surface, (z : M) ∈ B.chart.source → z ∈ s := fun z hz => by
    have hpre : IsPreconnected (Subtype.val ⁻¹' (B.surface ∩ B.chart.source) : Set B.surface) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 inter_subset_left]
        exact B.isConnected_surface_inter_source.isPreconnected)
    exact hpre.subset_isClopen hs ⟨⟨a, haF⟩, ⟨haF, has⟩, ha⟩ ⟨z.2, hz⟩
  set t : Set M := Subtype.val '' sᶜ
  have htc : IsClosed t :=
    ((B.isClosed_surface hS).isClosedEmbedding_subtypeVal).isClosedMap _ hs.compl.isClosed
  obtain ⟨V, hV, hVs⟩ := isOpen_induced_iff.1 hs.compl.isOpen
  have hts : t = S ∩ (V \ B.core) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hcw : (w : M) ∉ B.core := fun h => hw (hA w (B.core_subset h))
      exact ⟨(B.mem_surface_iff_of_notMem_core hcw).1 w.2, hVs.ge hw, hcw⟩
    · rintro ⟨hzS, hzV, hzc⟩
      exact ⟨⟨z, (B.mem_surface_iff_of_notMem_core hzc).2 hzS⟩, hVs.le hzV, rfl⟩
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hc.isPreconnected
  have hclopen : IsClopen (Subtype.val ⁻¹' t : Set S) := by
    refine ⟨htc.preimage continuous_subtype_val, ?_⟩
    have : (Subtype.val ⁻¹' t : Set S) = Subtype.val ⁻¹' (V \ B.core) := by
      ext z
      simp [hts]
    exact this ▸ (hV.sdiff B.isClosed_core).preimage continuous_subtype_val
  have hymem : (y : M) ∈ t := mem_image_of_mem _ hy
  have hnonempty : (Subtype.val ⁻¹' t : Set S).Nonempty :=
    ⟨⟨y, (hts.le hymem).1⟩, hymem⟩
  have huniv := hclopen.eq_univ hnonempty
  -- the surface meets the chart
  have ht : (⟨!₂[0, 0, 0], by simp⟩ : EuclideanHalfSpace 3) ∈ B.chart.target :=
    B.target_eq.ge ⟨by constructor <;> simp <;> linarith [B.margin_pos], by simp [radiusSq]⟩
  have h0 : B.chart.symm ⟨!₂[0, 0, 0], by simp⟩ ∈ S :=
    B.mem_of_end _ (B.chart.map_target ht) (.inl (by rw [B.chart.right_inv ht]; simp))
  obtain ⟨w, hw, hwe⟩ := (huniv.ge (mem_univ (⟨_, h0⟩ : S)) : _ ∈ t)
  refine hw (hA w ?_)
  rw [show (w : M) = B.chart.symm ⟨!₂[0, 0, 0], by simp⟩ from hwe]
  exact B.chart.map_target ht

end SurgeryBand

end Canon

end
