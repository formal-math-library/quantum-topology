/-
A strip of the boundary along a returning arc, with a straight level at its ends.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.ArcChart
import Canon.Bridge.Proofs.Manifold3.BandSurgery.BoundaryProduct
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regular

/-!
# A strip along a returning arc

At the rim the level of a slab that agrees with a collar has a direction of the boundary in which
it changes, so it is a coordinate of the boundary there. Along an arc of the boundary with its
ends on the surface a chart of the boundary straightens it to a multiple of the distance to the
nearer of two lines.

## Main results

* `Canon.CutFrame.exists_tangent_regular`
* `Canon.CutFrame.exists_boundaryStrip`
-/

noncomputable section

open Set Filter Function Topology
open Manifold.BoundaryChart
open scoped Manifold ContDiff unitInterval

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)
private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The differential of a map into the boundary is tangent to the boundary. -/
theorem mfderiv_apply_zero_of_mapsTo_boundary {g : M → M} {x : M}
    (hg : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) g x) (hb : ∀ᶠ z in 𝓝 x, g z ∈ (𝓡∂ 3).boundary M)
    (u : E₃) : (show E₃ from mfderiv (𝓡∂ 3) (𝓡∂ 3) g x u) 0 = 0 := by
  set c := extChartAt (𝓡∂ 3) (g x)
  set c' := extChartAt (𝓡∂ 3) x
  have hd : HasFDerivWithinAt (c ∘ g ∘ c'.symm) (mfderiv (𝓡∂ 3) (𝓡∂ 3) g x)
      (range (𝓡∂ 3)) (c' x) := hg.hasMFDerivAt.2
  have hxs : c'.symm (c' x) = x := c'.left_inv (mem_extChartAt_source x)
  have h0 : EuclideanSpace.proj (0 : Fin 3) ∘ c ∘ g ∘ c'.symm =ᶠ[𝓝[range (𝓡∂ 3)] (c' x)]
      fun _ => (0 : ℝ) := by
    have hl : Tendsto c'.symm (𝓝[range (𝓡∂ 3)] (c' x)) (𝓝 x) := by
      have h := ((continuousAt_extChartAt_symm x : ContinuousAt c'.symm (c' x))).tendsto
      rw [hxs] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [hl.eventually ((hg.continuousAt.eventually
      ((extChartAt_source_mem_nhds (g x) : c.source ∈ 𝓝 (g x)))).and hb)] with w ⟨hs, hw⟩
    refine (mem_boundary_iff_chart_zero (chartAt (EuclideanHalfSpace 3) (g x)) ?_).1 hw
    rw [← extChartAt_source (𝓡∂ 3)]
    exact hs
  have hmem : c' x ∈ range (𝓡∂ 3) := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have h1 := ((𝓡∂ 3).uniqueDiffWithinAt_image (x := chartAt (EuclideanHalfSpace 3) x x)).eq
    ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasFDerivWithinAt (c' x) hd)
    ((hasFDerivWithinAt_const (0 : ℝ) (c' x) _).congr_of_eventuallyEq h0
      (h0.eq_of_nhdsWithin hmem))
  exact DFunLike.congr_fun h1 u

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- At the rim the level changes along the boundary. -/
theorem CutFrame.exists_tangent_regular {S : Set M} (D : CutFrame S) {x : M} (hx : x ∈ S) :
    ∃ v : E₃, (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level x v ≠ (0 : ℝ) := by
  have hxs : x ∈ range D.slab := ⟨_, D.slab_zero ⟨x, hx⟩⟩
  obtain ⟨u, hu⟩ := D.regular x hxs
  by_cases hb : x ∈ (𝓡∂ 3).boundary M
  · have hb' : x ∈ manifoldBoundary 3 M := by
      rw [manifoldBoundary_eq_boundary]; exact hb
    set p : manifoldBoundary 3 M × Ico (0 : ℝ) 1 := (⟨x, hb'⟩, ⟨0, le_rfl, one_pos⟩)
    have hp : D.collar p = x := D.isCollar.apply_zero _
    have hev : D.level =ᶠ[𝓝 x] D.level ∘ D.proj :=
      (hp ▸ D.level_proj p D.depth_pos.le hxs).mono fun z hz => hz.symm
    have hpx : D.proj x = x := by
      conv_lhs => rw [← hp]
      exact D.isCollar.proj_apply p
    have hrc : range D.collar ∈ 𝓝 x :=
      D.isCollar.isOpenEmbedding.isOpen_range.mem_nhds (hp ▸ mem_range_self p)
    have hdp := (D.isCollar.smooth_proj.contMDiffAt hrc).mdifferentiableAt (by simp)
    have hdl : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.proj x) := by
      rw [hpx]
      exact (D.smooth_level.contMDiffAt (D.isOpenEmbedding.isOpen_range.mem_nhds hxs)
        ).mdifferentiableAt (by simp)
    refine ⟨mfderiv (𝓡∂ 3) (𝓡∂ 3) D.proj x u,
      fun _ => mfderiv_apply_zero_of_mapsTo_boundary hdp ?_ u, fun h => hu ?_⟩
    · filter_upwards [hrc] with z hz
      obtain ⟨q, rfl⟩ := hz
      rw [D.isCollar.proj_apply, ← manifoldBoundary_eq_boundary]
      exact q.1.2
    · rw [hev.mfderiv_eq, mfderiv_comp x hdl hdp]
      show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.proj x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) D.proj x u) = _
      rw [hpx]
      exact h
  · exact ⟨u, fun h => absurd h hb, hu⟩

/-- A function with a direction of change along the boundary is a coordinate of a chart of it. -/
theorem exists_boundaryLevelChart [T2Space M] {U : Set M} {f : M → ℝ} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U) (a : (𝓡∂ 3).boundary M) (ha : (a : M) ∈ U)
    (hreg : ∃ v : E₃, ((a : M) ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f a v ≠ (0 : ℝ)) :
    letI : ChartedSpace E₂ ((𝓡∂ 3).boundary M) := boundaryChartedSpace 3 M
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ ((𝓡∂ 3).boundary M), a ∈ c.source ∧
      ∀ z ∈ c.source, (z : M) ∈ U ∧ c z 1 = f z := by
  classical
  let : ChartedSpace E₂ ((𝓡∂ 3).boundary M) := boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := isManifold_boundary 3 M
  obtain ⟨e, he, hae, heU, hef⟩ := exists_levelChart hU hf ha hreg
  let j : E₂ →L[ℝ] E₃ := Manifold.BoundaryChartChange.insertZeroL 3
  let q : E₃ →L[ℝ] E₂ := Manifold.BoundaryChartChange.dropZeroL 3
  have hj : ∀ w, j w 0 = 0 ∧ q (j w) = w := fun w => by
    have h := dropZero_smul_add_insertZero 0 w
    rw [zero_smul, zero_add] at h
    exact h
  let lift : E₂ → EuclideanHalfSpace 3 := fun w => ⟨j w, (hj w).1.ge⟩
  have hlift : Continuous lift := j.continuous.subtype_mk _
  have hb : ∀ w, lift w ∈ e.target → e.symm (lift w) ∈ (𝓡∂ 3).boundary M := fun w hw => by
    rw [mem_boundary_iff_chart_zero e (e.map_target hw), e.right_inv hw]
    exact (hj w).1
  have hqj : ∀ z : (𝓡∂ 3).boundary M, (z : M) ∈ e.source → lift (q (e z).1) = e z := fun z hz => by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    have h2 : ∀ v : E₃, q v = !₂[v 1, v 2] := dropZero_three
    fin_cases i
    · exact (hj _).1.trans ((mem_boundary_iff_chart_zero e hz).1 z.2).symm
    · exact congrArg (fun w : E₂ => w 0) ((hj (q (e z).1)).2.trans (h2 _)) |> fun h => by
        simpa [h2] using h
    · exact congrArg (fun w : E₂ => w 1) ((hj (q (e z).1)).2.trans (h2 _)) |> fun h => by
        simpa [h2] using h
  let inv : E₂ → (𝓡∂ 3).boundary M := fun w =>
    if h : lift w ∈ e.target then ⟨e.symm (lift w), hb w h⟩ else a
  have hinv : ∀ w, lift w ∈ e.target → (inv w : M) = e.symm (lift w) := fun w hw => by
    simp only [inv, dif_pos hw]
  let c : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) E₂ :=
  { toFun := fun z => q (e z).1
    invFun := inv
    source := Subtype.val ⁻¹' e.source
    target := lift ⁻¹' e.target
    map_source' := fun z hz => by
      show lift (q (e z).1) ∈ e.target
      rw [hqj z hz]
      exact e.map_source hz
    map_target' := fun w hw => by
      show (inv w : M) ∈ e.source
      rw [hinv w hw]
      exact e.map_target hw
    left_inv' := fun z hz => by
      refine Subtype.ext ?_
      rw [hinv _ (by rw [hqj z hz]; exact e.map_source hz), hqj z hz, e.left_inv hz]
    right_inv' := fun w hw => by
      show q (e (inv w : M)).1 = w
      rw [hinv w hw, e.right_inv hw]
      exact (hj w).2
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage hlift
    continuousOn_toFun := (q.continuous.comp continuous_subtype_val).comp_continuousOn
      (e.continuousOn.comp continuous_subtype_val.continuousOn fun z hz => hz)
    continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
      ((e.continuousOn_symm.comp hlift.continuousOn fun w hw => hw).congr hinv) }
  refine ⟨c, c.mem_maximalAtlas_of_contMDiffOn ?_ ?_, hae, fun z hz => ⟨heU hz, ?_⟩⟩
  · exact (q.contDiff.contMDiff.comp (𝓡∂ 3).contMDiff).comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).comp (contMDiff_subtypeVal (n := 3) _
        (chartsRestrict_boundaryChartedSpace 3 M)).contMDiffOn fun z hz => hz)
  · intro w hw
    refine (contMDiffAt_boundary_codRestrict (f := inv) ?_).contMDiffWithinAt
    have hs : ContMDiffOn (𝓡 2) (𝓡∂ 3) ∞ (e.symm ∘ (𝓡∂ 3).symm ∘ j) c.target :=
      (contMDiffOn_chart_symm_model he).comp j.contDiff.contMDiff.contMDiffOn fun u hu => by
        refine ⟨?_, (hj u).1.ge⟩
        show (𝓡∂ 3).symm (lift u).1 ∈ e.target
        rw [show (𝓡∂ 3).symm (lift u).1 = lift u from (𝓡∂ 3).left_inv (lift u)]
        exact hu
    refine (hs.contMDiffAt (c.open_target.mem_nhds hw)).congr_of_eventuallyEq
      (eventually_of_mem (c.open_target.mem_nhds hw) fun u hu => ?_)
    show (inv u : M) = _
    rw [hinv u hu]
    exact congrArg e.symm ((𝓡∂ 3).left_inv (lift u)).symm
  · show Manifold.BoundaryStatement.dropZero 3 (e z).1 1 = f z
    rw [dropZero_three]
    exact hef _ hz

/-- **The strip along a returning arc**: a chart of the boundary in which the arc is homotopic
to the segment of the axis between two lines of the surface, and near each line the level is a
multiple of the distance to it, the multiples of one absolute value. -/
theorem CutFrame.exists_boundaryStrip [T2Space M] {S : Set M} (D : CutFrame S) (hS : IsClosed S)
    {a b : manifoldBoundary 3 M} (δ : Path a b) (hδ : Injective δ)
    (hfree : ∀ t, (δ t : M) ∈ S → t = 0 ∨ t = 1) (ha : (a : M) ∈ S) (hb : (b : M) ∈ S) :
    letI : ChartedSpace E₂ ((𝓡∂ 3).boundary M) := boundaryChartedSpace 3 M
    ∃ (Θ : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) E₂) (m κ₀ κ₁ : ℝ),
      (ContMDiffOn (𝓡 2) (𝓡 2) ∞ Θ Θ.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ Θ.symm Θ.target) ∧
      0 < m ∧ m < 1 / 2 ∧ κ₀ ≠ 0 ∧ |κ₁| = |κ₀| ∧
      Θ.target = {p | p 0 ∈ Ioo (-m) (1 + m) ∧ p 1 ∈ Ioo (-1 : ℝ) 1} ∧
      (∀ p ∈ Θ.target, (Θ.symm p : M) ∈ S ↔ p 0 = 0 ∨ p 0 = 1) ∧
      (∀ p ∈ Θ.target, |p 0| < m →
        (Θ.symm p : M) ∈ range D.slab ∧ D.level (Θ.symm p : M) = κ₀ * p 0) ∧
      (∀ p ∈ Θ.target, |1 - p 0| < m →
        (Θ.symm p : M) ∈ range D.slab ∧ D.level (Θ.symm p : M) = κ₁ * (1 - p 0)) ∧
      ∃ ax : Path a b, (∀ t : I, (ax t : M) = Θ.symm !₂[(t : ℝ), 0]) ∧ ax.Homotopic δ := by
  let : ChartedSpace E₂ ((𝓡∂ 3).boundary M) := boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := isManifold_boundary 3 M
  let κ : manifoldBoundary 3 M ≃ₜ (𝓡∂ 3).boundary M :=
    Homeomorph.setCongr manifoldBoundary_eq_boundary
  have hsl : IsOpen (range D.slab) := D.isOpenEmbedding.isOpen_range
  have hlev : ∀ z ∈ range D.slab, z ∈ S ↔ D.level z = 0 := fun z hz => by
    obtain ⟨p, rfl⟩ := hz
    rw [D.level_slab]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact congrArg (fun q : S × Ioo (-3 : ℝ) 3 => (q.2 : ℝ))
        (D.isOpenEmbedding.injective (D.slab_zero ⟨_, h⟩).symm : p = (⟨_, h⟩, ⟨0, by norm_num⟩))
    · rw [show p = (p.1, ⟨0, by norm_num⟩) from Prod.ext rfl (Subtype.ext h), D.slab_zero]
      exact p.1.2
  have hchart : ∀ z : (𝓡∂ 3).boundary M, (z : M) ∈ S →
      ∃ e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ ((𝓡∂ 3).boundary M), z ∈ e.source ∧
        ∀ y ∈ e.source, (y : M) ∈ range D.slab ∧ e y 1 = D.level y := fun z hz =>
    exists_boundaryLevelChart hsl D.smooth_level z ⟨_, D.slab_zero ⟨_, hz⟩⟩
      (D.exists_tangent_regular hz)
  obtain ⟨e₀, he₀, hae, he₀l⟩ := hchart (κ a) ha
  obtain ⟨e₁, he₁, hbe, he₁l⟩ := hchart (κ b) hb
  obtain ⟨c, hc, hct, hcR, seg, hseg, hsegδ⟩ := exists_arcChart
    (R := {z : (𝓡∂ 3).boundary M | (z : M) ∈ S}) (hS.preimage continuous_subtype_val) ha hb
    (δ.map κ.continuous) (κ.injective.comp hδ) (fun t ht => hfree t ht)
    he₀ hae (fun y hy => by rw [(he₀l y hy).2]; exact hlev _ (he₀l y hy).1)
    he₁ hbe (fun y hy => by rw [(he₁l y hy).2]; exact hlev _ (he₁l y hy).1)
  have hcc : Continuous c.symm := continuousOn_univ.1 (hct ▸ c.continuousOn_symm)
  have hcsrc : ∀ v, c.symm v ∈ c.source := fun v => c.map_target (hct ▸ mem_univ v)
  have hc0 : c.symm !₂[0, 0] = κ a := by simpa using (hseg 0).symm
  have hc1 : c.symm !₂[0, 1] = κ b := by simpa using (hseg 1).symm
  have hcs : ContMDiff (𝓡 2) (𝓡 2) ∞ c.symm :=
    contMDiffOn_univ.1 (hct ▸ contMDiffOn_symm_of_mem_maximalAtlas hc)
  let V : Set E₂ := (fun v => (c.symm v : M)) ⁻¹' range D.slab
  let L : E₂ → ℝ := fun v => D.level (c.symm v : M)
  have hV : IsOpen V := hsl.preimage (continuous_subtype_val.comp hcc)
  have hL : ContDiffOn ℝ ∞ L V := contMDiffOn_iff_contDiffOn.1 <| D.smooth_level.comp
    (((contMDiff_subtypeVal (n := 3) _ (chartsRestrict_boundaryChartedSpace 3 M)).comp
      hcs).contMDiffOn) fun v hv => hv
  have hzero : ∀ v ∈ V, L v = 0 ↔ v 1 = 0 ∨ v 1 = 1 := fun v hv => by
    rw [← hlev _ hv]
    have h := hcR _ (hcsrc v)
    rwa [c.right_inv (hct ▸ mem_univ v)] at h
  have hd : ∀ v₀, ∀ e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ ((𝓡∂ 3).boundary M),
      c.symm v₀ ∈ e.source → (∀ y ∈ e.source, (y : M) ∈ range D.slab ∧ e y 1 = D.level y) →
      fderiv ℝ L v₀ ≠ 0 := by
    intro v₀ e he hv₀ hel h0
    set w₀ := e (c.symm v₀)
    have hw₀ : w₀ ∈ e.target := e.map_source hv₀
    have hes : e.symm w₀ = c.symm v₀ := e.left_inv hv₀
    set h : E₂ → E₂ := c ∘ e.symm
    have hh : DifferentiableAt ℝ h w₀ :=
      (((contMDiffAt_of_mem_maximalAtlas hc (hes ▸ hcsrc v₀)).comp w₀
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hw₀))
        ).contDiffAt).differentiableAt (by simp)
    have hhw : h w₀ = v₀ := by
      show c (e.symm w₀) = v₀
      rw [hes, c.right_inv (hct ▸ mem_univ v₀)]
    have hLh : (fun w : E₂ => w 1) =ᶠ[𝓝 w₀] L ∘ h := by
      have h1 : ∀ᶠ w in 𝓝 w₀, e.symm w ∈ c.source :=
        (e.continuousAt_symm hw₀).eventually (c.open_source.mem_nhds (hes ▸ hcsrc v₀))
      filter_upwards [e.open_target.mem_nhds hw₀, h1] with w hw hwc
      show w 1 = D.level (c.symm (c (e.symm w)) : M)
      rw [c.left_inv hwc, ← (hel _ (e.map_target hw)).2, e.right_inv hw]
    have hLd : DifferentiableAt ℝ L (h w₀) := by
      rw [hhw]
      exact (hL.contDiffAt (hV.mem_nhds (hel _ hv₀).1)).differentiableAt (by simp)
    have h2 : HasFDerivAt (fun w : E₂ => w 1) (0 : E₂ →L[ℝ] ℝ) w₀ := by
      have := hLd.hasFDerivAt.comp w₀ hh.hasFDerivAt
      rw [hhw, h0, ContinuousLinearMap.zero_comp] at this
      exact this.congr_of_eventuallyEq hLh
    have h3 := congrArg (fun T : E₂ →L[ℝ] ℝ => T (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (h2.unique (EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ).hasFDerivAt)
    simp at h3
  obtain ⟨Ψ, m, κ₀, κ₁, hm, hm2, hκ, hκκ, hΨ, hΨ', hΨt, hlines, h0, h1, hax⟩ :=
    exists_straightStrip hV hL
      (show (c.symm !₂[0, 0] : M) ∈ range D.slab from hc0 ▸ (he₀l _ hae).1)
      (show (c.symm !₂[0, 1] : M) ∈ range D.slab from hc1 ▸ (he₁l _ hbe).1) hzero
      ⟨hd _ e₀ he₀ (hc0 ▸ hae) he₀l, hd _ e₁ he₁ (hc1 ▸ hbe) he₁l⟩
  have ht : (c ≫ₕ Ψ).target = Ψ.target :=
    inter_eq_left.2 fun p _ => hct ▸ mem_univ _
  have hmem : ∀ t : I, (!₂[(t : ℝ), 0] : E₂) ∈ Ψ.target := fun t => by
    rw [hΨt]
    exact ⟨⟨by simp; linarith [t.2.1], by simp; linarith [t.2.2]⟩, by simp⟩
  have hend : ∀ t : I, (t = 0 → Ψ.symm !₂[(t : ℝ), 0] = !₂[0, 0]) ∧
      (t = 1 → Ψ.symm !₂[(t : ℝ), 0] = !₂[0, 1]) := fun t => by
    have hx := hax _ (hmem t) (by simp)
    constructor <;> rintro rfl <;> ext i <;> fin_cases i
    · exact hx
    · simpa using (hlines _ (hmem 0)).1.2 (by simp)
    · exact hx
    · simpa using (hlines _ (hmem 1)).2.2 (by simp)
  let P : Path (!₂[0, 0] : E₂) !₂[0, 1] :=
    ⟨⟨fun t : I => Ψ.symm !₂[(t : ℝ), 0],
      Ψ.continuousOn_symm.comp_continuous (by fun_prop) hmem⟩, (hend 0).1 rfl, (hend 1).2 rfl⟩
  let Q : Path (!₂[0, 0] : E₂) !₂[0, 1] :=
    ⟨⟨fun t : I => !₂[0, (t : ℝ)], by fun_prop⟩, by simp, by simp⟩
  let g : C(E₂, manifoldBoundary 3 M) := ⟨fun v => κ.symm (c.symm v), κ.symm.continuous.comp hcc⟩
  have hga : a = g !₂[0, 0] := by show a = κ.symm _; rw [hc0, κ.symm_apply_apply]
  have hgb : b = g !₂[0, 1] := by show b = κ.symm _; rw [hc1, κ.symm_apply_apply]
  refine ⟨c ≫ₕ Ψ, m, κ₀, κ₁, ⟨?_, ?_⟩, hm, hm2, hκ, hκκ, ht.trans hΨt, fun p hp => ?_,
    fun p hp => h0 p (ht ▸ hp), fun p hp => h1 p (ht ▸ hp), (P.map g.continuous).cast hga hgb,
    fun t => rfl, ?_⟩
  · exact hΨ.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas hc).mono inter_subset_left)
      fun z hz => hz.2
  · rw [ht]
    exact hcs.comp_contMDiffOn hΨ'.contMDiffOn
  · rw [ht] at hp
    have h := hcR _ (hcsrc (Ψ.symm p))
    rw [c.right_inv (hct ▸ mem_univ _), (hlines p hp).1, (hlines p hp).2] at h
    exact h
  · have hPQ := (SimplyConnectedSpace.paths_homotopic P Q).map g
    have e : (Q.map g.continuous).cast hga hgb = (seg.map κ.symm.continuous).cast
        (κ.symm_apply_apply a).symm (κ.symm_apply_apply b).symm :=
      Path.ext (funext fun t => congrArg κ.symm (hseg t).symm)
    have hδ' : ((δ.map κ.continuous).map κ.symm.continuous).cast (κ.symm_apply_apply a).symm
        (κ.symm_apply_apply b).symm = δ :=
      Path.ext (funext fun t => κ.symm_apply_apply (δ t))
    have h2 := hsegδ.map (⟨κ.symm, κ.symm.continuous⟩ : C((𝓡∂ 3).boundary M, manifoldBoundary 3 M))
    refine (hPQ.pathCast hga hgb).trans ?_
    rw [e, ← hδ']
    exact h2.pathCast _ _

end Canon

end
