/-
Coordinates on the boundary of the cut next to a copy of the surface.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.CutBoundary
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Coordinates next to a copy

At a boundary point of the copy `side σ` the boundary of the cut has coordinates `(a, τ)`: along
the boundary of the copy, and outwards along the fibres for `τ ≥ 0`, into the copy for `τ ≤ 0`.
In them the coordinate across the annuli is smooth, and where it is `±1` it increases or decreases
strictly in `a`, the fibres running along the edge.

## Main results

* `Sutured.DecomposingSurface.exists_sideChart`: the coordinates.
* `Sutured.DecomposingSurface.exists_edgeSlope`: the coordinate across the annuli at an edge.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace SuturedManifold

/-- The coordinate across the annuli as a function on `M`. -/
def heightAcross (γ : SuturedManifold o) : M → ℝ :=
  extend (Subtype.val : (𝓡∂ 3).boundary M → M) γ.boundaryCoordinate 0

theorem heightAcross_val (y : (𝓡∂ 3).boundary M) :
    γ.heightAcross y = γ.boundaryCoordinate y :=
  Subtype.val_injective.extend_apply _ _ y

theorem heightAcross_collar (i : Fin γ.numAnnuli) (p : Circle × ℝ) :
    γ.heightAcross (γ.collar i p) = Profile.saturate p.2 :=
  (heightAcross_val (γ.collarToBoundary i p)).trans (γ.boundaryCoordinate_apply i p)

/-- On the boundary the three parts are read off the coordinate across the annuli. -/
theorem heightAcross_iff (hT : γ.tori = ∅) {y : M} (hy : y ∈ (𝓡∂ 3).boundary M) :
    (y ∈ γ.annuli ↔ |γ.heightAcross y| ≤ 1) ∧ (y ∈ γ.rPlus ↔ 1 ≤ γ.heightAcross y) ∧
      (y ∈ γ.rMinus ↔ γ.heightAcross y ≤ -1) := by
  by_cases hr : ∃ i p, γ.collar i p = y
  · obtain ⟨i, p, rfl⟩ := hr
    rw [heightAcross_collar, γ.mem_rPlus_iff, γ.mem_rMinus_iff]
    have hA : γ.collar i p ∈ γ.annuli ↔ |p.2| ≤ 1 := by
      refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, p, abs_le.1 h, rfl⟩⟩
      obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 h
      obtain rfl : j = i := by
        by_contra hne
        exact disjoint_left.1 (γ.collar_disjoint hne) ⟨q, rfl⟩ ⟨p, he.symm⟩
      exact (γ.collar_isEmbedding j).injective he ▸ abs_le.2 hq
    rw [hA]
    rcases le_or_gt |p.2| (3 / 2) with h | h
    · rw [Profile.saturate_of_abs_le h]
      exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    · rcases le_abs.1 h.le with hp | hp
      · have hs : 1 < Profile.saturate p.2 :=
          (Profile.one_lt_saturate_iff.2 (by linarith))
        refine ⟨iff_of_false (by linarith) (not_le.2 (hs.trans_le (le_abs_self _))), ?_, ?_⟩
        exacts [iff_of_true (by linarith) hs.le, iff_of_false (by linarith) (by linarith)]
      · have hs : Profile.saturate p.2 < -1 :=
          (Profile.saturate_lt_neg_one_iff.2 (by linarith))
        refine ⟨iff_of_false (by linarith) (not_le.2 ?_), ?_, ?_⟩
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
        exacts [iff_of_false (by linarith) (by linarith), iff_of_true (by linarith) hs.le]
  · have hcore : (⟨y, hy⟩ : (𝓡∂ 3).boundary M) ∉ γ.collarCore := fun h => by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
      exact hr ⟨i, p, congrArg Subtype.val hp⟩
    have hA : y ∉ γ.annuli := fun h => by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
      exact hr ⟨i, p, hp⟩
    obtain ⟨h₁, h₂⟩ := γ.boundaryCoordinate_of_notMem_collarCore hcore
    rw [show γ.heightAcross y = γ.boundaryCoordinate ⟨y, hy⟩ from heightAcross_val ⟨y, hy⟩]
    rcases γ.mem_rPlus_or_rMinus_of_notMem_collarCore hT hcore with hp | hm
    · have hn := disjoint_left.1 γ.disjoint_rPlus_rMinus hp
      rw [h₁ hp]
      norm_num [hA, show y ∈ γ.rPlus from hp, hn]
    · have hn := disjoint_right.1 γ.disjoint_rPlus_rMinus hm
      rw [h₂ hm]
      norm_num [hA, show y ∈ γ.rMinus from hm, hn]

end SuturedManifold

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

theorem tube_mem_boundary_iff (p : S.Surface × ℝ) :
    S.tube p ∈ (𝓡∂ 3).boundary M ↔ p.1 ∈ (𝓡∂ 2).boundary S.Surface :=
  S.isDecomposingTube.2.2.2.1 p

/-- The point of the half plane at depth `ρ` (at least zero) and position `a`. -/
def halfPoint (ρ a : ℝ) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm !₂[max ρ 0, a]

theorem val_halfPoint (ρ a : ℝ) : (halfPoint ρ a).1 = !₂[max ρ 0, a] :=
  Manifold.HalfSpace.val_symm (by simp)

theorem continuous_halfPoint : Continuous fun p : ℝ × ℝ => halfPoint p.1 p.2 := by
  refine (𝓡∂ 2).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  exacts [continuous_fst.max continuous_const, continuous_snd]

theorem halfPoint_coords (x : EuclideanHalfSpace 2) : halfPoint (x.1 0) (x.1 1) = x := by
  refine Subtype.ext ?_
  rw [val_halfPoint]
  ext i
  fin_cases i <;> simp [max_eq_left x.2]

omit [CompactSpace M] [T2Space M] in
/-- Coordinates of a surface with boundary at a boundary point: position along the boundary and,
negatively, depth, the upper half plane folded onto the boundary. -/
theorem exists_foldedChart {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {b₀ : F}
    (hb₀ : b₀ ∈ (𝓡∂ 2).boundary F) :
    ∃ (δ : ℝ) (ι : ℝ × ℝ → F) (κ : F → ℝ) (U : Set F), 0 < δ ∧ ι 0 = b₀ ∧
      ContinuousOn ι (Metric.ball 0 δ) ∧
      (∀ v, 0 ≤ v.2 → ι v = ι (v.1, 0)) ∧
      (∀ v ∈ Metric.ball (0 : ℝ × ℝ) δ, ι v ∈ (𝓡∂ 2).boundary F ↔ 0 ≤ v.2) ∧
      (∀ v ∈ Metric.ball (0 : ℝ × ℝ) δ, ∀ w ∈ Metric.ball (0 : ℝ × ℝ) δ, ι v = ι w →
        v.1 = w.1 ∧ max (-v.2) 0 = max (-w.2) 0) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun v : ℝ × ℝ => ι (v.1, 0))
        (Metric.ball 0 δ) ∧
      IsOpen U ∧ b₀ ∈ U ∧ κ b₀ = 0 ∧ ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ κ U ∧
      ∀ b ∈ U, b ∈ (𝓡∂ 2).boundary F → ι (κ b, 0) = b := by
  set e := chartAt (EuclideanHalfSpace 2) b₀
  set a₀ := (e b₀).1 1
  have hb₀e : b₀ ∈ e.source := mem_chart_source _ _
  have hbd : ∀ b ∈ e.source, b ∈ (𝓡∂ 2).boundary F ↔ (e b).1 0 = 0 := fun b hb => by
    rw [show b ∈ (𝓡∂ 2).boundary F ↔ (𝓡∂ 2).IsBoundaryPoint b from Iff.rfl,
      Brouwer.isBoundaryPoint_iff_of_mem_source (𝓡∂ 2) e hb,
      frontier_range_modelWithCornersEuclideanHalfSpace]
    exact eq_comm
  have he0 : e b₀ = halfPoint 0 a₀ := by
    rw [← halfPoint_coords (e b₀), (hbd b₀ hb₀e).1 hb₀]
  let pre : ℝ × ℝ → EuclideanHalfSpace 2 := fun v => halfPoint (-v.2) (a₀ + v.1)
  let pre' : ℝ × ℝ → EuclideanHalfSpace 2 := fun v => halfPoint 0 (a₀ + v.1)
  have hprec : Continuous pre :=
    continuous_halfPoint.comp (continuous_snd.neg.prodMk (continuous_const.add continuous_fst))
  have hprec' : Continuous pre' :=
    continuous_halfPoint.comp (continuous_const.prodMk (continuous_const.add continuous_fst))
  have hpre0 : pre 0 = e b₀ ∧ pre' 0 = e b₀ := by simp [pre, pre', he0]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (hprec.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds
      (hpre0.1.symm ▸ e.map_source hb₀e)))
    (hprec'.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds
      (hpre0.2.symm ▸ e.map_source hb₀e))))
  have hfold : ∀ v : ℝ × ℝ, 0 ≤ v.2 → pre v = pre' v := fun v h =>
    Subtype.ext (by simp [pre, pre', val_halfPoint, h])
  have hflat : ∀ v : ℝ × ℝ, pre (v.1, 0) = pre' v := fun v => by simp [pre, pre']
  refine ⟨δ, e.symm ∘ pre, fun b => (e b).1 1 - a₀, e.source, hδ, ?_, ?_, ?_, ?_, ?_, ?_,
    e.open_source, hb₀e, sub_self _, ?_, ?_⟩
  · simp only [comp_apply, hpre0.1, e.left_inv hb₀e]
  · exact e.continuousOn_symm.comp hprec.continuousOn fun v hv => (hball hv).1
  · intro v hv
    simp only [comp_apply, hfold v hv, hflat]
  · intro v hv
    rw [comp_apply, hbd _ (e.map_target (hball hv).1), e.right_inv (hball hv).1, val_halfPoint]
    simp
  · intro v hv w hw h
    have hp := congrArg (fun q : EuclideanHalfSpace 2 => (q.1 0, q.1 1))
      (e.symm.injOn (hball hv).1 (hball hw).1 h)
    simp [pre, val_halfPoint] at hp
    exact ⟨hp.2, hp.1⟩
  · refine (ContMDiffOn.comp (contMDiffOn_chart_symm (I := 𝓡∂ 2) (x := b₀))
      (Manifold.HalfSpace.contMDiff_symm_comp
        (p := fun v : ℝ × ℝ => !₂[max (0 : ℝ) 0, a₀ + v.1]) ?_ fun v => by simp).contMDiffOn
      fun v hv => (hball hv).2).congr fun v _ => ?_
    · refine (contDiff_euclidean.2 fun i => ?_).contMDiff
      fin_cases i <;> simp <;> fun_prop
    · simp only [comp_apply, hflat]
      rfl
  · exact ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contMDiff.comp_contMDiffOn
      ((𝓡∂ 2).contMDiff.comp_contMDiffOn (contMDiffOn_chart (I := 𝓡∂ 2) (x := b₀)))).sub
      contMDiffOn_const
  · intro b hb hbb
    have hp : pre ((e b).1 1 - a₀, 0) = e b := by
      conv_rhs => rw [← halfPoint_coords (e b), (hbd b hb).1 hbb]
      simp [pre]
    simp only [comp_apply, hp, e.left_inv hb]

/-- A curve of the boundary through a point of a copy lifts to the coordinates there. -/
theorem exists_sideLift {σ : ℤˣ} {b₀ : S.Surface} {ι : ℝ × ℝ → S.Surface} {κ : S.Surface → ℝ}
    {U : Set S.Surface} (hU : IsOpen U) (hb₀U : b₀ ∈ U) (hκ0 : κ b₀ = 0)
    (hκs : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ κ U)
    (hκ : ∀ b ∈ U, b ∈ (𝓡∂ 2).boundary S.Surface → ι (κ b, 0) = b)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hsσ : ((σ : ℤ) : ℝ) = s) {c : ℝ → M} {t₀ : ℝ}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c) (hct : c t₀ = S.tube (b₀, -((σ : ℤ) : ℝ)))
    (hcb : ∀ t, c t ∈ (𝓡∂ 3).boundary M) :
    ∃ ξ : ℝ → ℝ × ℝ, ξ t₀ = 0 ∧ DifferentiableAt ℝ ξ t₀ ∧
      (fun v : ℝ × ℝ => S.tube (ι (v.1, 0), -s * (1 + v.2))) ∘ ξ =ᶠ[𝓝 t₀] c := by
  have : Nonempty (S.Surface × ℝ) := ⟨(b₀, 0)⟩
  have hinv := Manifold.contMDiffOn_invFun_of_isOpenEmbedding S.isOpenEmbedding_tube
    S.isDecomposingTube.1 S.isDecomposingTube.2.2.1
  have hopen := S.isOpenEmbedding_tube.isOpen_range
  have hcr : c t₀ ∈ range S.tube := hct ▸ mem_range_self _
  let q : ℝ → S.Surface × ℝ := fun t => invFun S.tube (c t)
  have hq : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ q t₀ :=
    ((hinv (c t₀) hcr).contMDiffAt (hopen.mem_nhds hcr)).comp t₀ (hc t₀)
  have hq0 : q t₀ = (b₀, -s) := by
    show invFun S.tube (c t₀) = _
    rw [hct, hsσ]
    exact leftInverse_invFun S.injective_tube _
  have hqU : (q t₀).1 ∈ U := by rw [hq0]; exact hb₀U
  have hs2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  refine ⟨fun t => (κ (q t).1, -s * (q t).2 - 1), ?_, ?_, ?_⟩
  · simp only [hq0, hκ0, Prod.mk_eq_zero, true_and]
    linear_combination hs2
  · have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => κ (q t).1) t₀ :=
      ((hκs.contMDiffAt (hU.mem_nhds hqU))).comp t₀ (contMDiffAt_fst.comp t₀ hq)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => (q t).2) t₀ := contMDiffAt_snd.comp t₀ hq
    exact (h1.contDiffAt.prodMk ((contDiffAt_const.mul h2.contDiffAt).sub contDiffAt_const)
      ).differentiableAt (by simp)
  · filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds (hopen.mem_nhds hcr),
      (continuousAt_fst.comp hq.continuousAt).preimage_mem_nhds (hU.mem_nhds hqU)] with t htr htU
    have htube : S.tube (q t) = c t := invFun_eq htr
    have hb : (q t).1 ∈ (𝓡∂ 2).boundary S.Surface :=
      (S.tube_mem_boundary_iff _).1 (htube.symm ▸ hcb t)
    show S.tube (ι (κ (q t).1, 0), -s * (1 + (-s * (q t).2 - 1))) = c t
    rw [hκ (q t).1 htU hb, show -s * (1 + (-s * (q t).2 - 1)) = (q t).2 by
      linear_combination (q t).2 * hs2]
    exact htube

/-- **Coordinates next to a copy.** -/
theorem exists_sideChart {σ : ℤˣ} {x : M} (hx : x ∈ S.side σ) (hxb : x ∈ (𝓡∂ 3).boundary M) :
    ∃ (δ : ℝ) (g G : ℝ × ℝ → M), 0 < δ ∧ g 0 = x ∧
      ContinuousOn g (Metric.ball 0 δ) ∧ InjOn g (Metric.ball 0 δ) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ G (Metric.ball 0 δ) ∧
      (∀ v ∈ Metric.ball (0 : ℝ × ℝ) δ, G v ∈ (𝓡∂ 3).boundary M ∧ g v ∈ S.cutBoundary) ∧
      (∀ v, 0 ≤ v.2 → g v = G v) ∧
      (∀ v ∈ Metric.ball (0 : ℝ × ℝ) δ, v.2 < 0 → g v ∉ (𝓡∂ 3).boundary M) ∧
      (∀ v ∈ Metric.ball (0 : ℝ × ℝ) δ, (g v ∈ S.side σ ↔ v.2 ≤ 0) ∧ g v ∉ S.side (-σ)) ∧
      (∀ v ∈ Metric.ball (0 : ℝ × ℝ) δ, v.2 ∈ Icc (-1 : ℝ) 0 →
        (G v ∈ γ.rPlus ↔ G (v.1, 0) ∈ γ.rPlus) ∧ (G v ∈ γ.rMinus ↔ G (v.1, 0) ∈ γ.rMinus) ∧
          (G v ∈ γ.annuli ↔ G (v.1, 0) ∈ γ.annuli)) ∧
      ∀ (c : ℝ → M) (t₀ : ℝ), ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c → c t₀ = x →
        (∀ t, c t ∈ (𝓡∂ 3).boundary M) →
          ∃ ξ : ℝ → ℝ × ℝ, ξ t₀ = 0 ∧ DifferentiableAt ℝ ξ t₀ ∧ G ∘ ξ =ᶠ[𝓝 t₀] c := by
  obtain ⟨b₀, rfl⟩ := S.mem_side_iff.1 hx
  have hb₀ : b₀ ∈ (𝓡∂ 2).boundary S.Surface := (S.tube_mem_boundary_iff _).1 hxb
  obtain ⟨δ, ι, κ, U, hδ, hι0, hιc, hfold, hιb, hιi, hιs, hU, hb₀U, hκ0, hκs, hκ⟩ :=
    exists_foldedChart hb₀
  let s : ℝ := ((σ : ℤ) : ℝ)
  have hs : s = 1 ∨ s = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [s]
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hball : ∀ v ∈ Metric.ball (0 : ℝ × ℝ) (min δ 1),
      v ∈ Metric.ball (0 : ℝ × ℝ) δ ∧ ((v.1, 0) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) δ ∧ |v.2| < 1 := by
    intro v hv
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_min_iff] at hv
    refine ⟨?_, ?_, (le_max_right _ _).trans_lt hv.2⟩
    · rw [mem_ball_zero_iff, Prod.norm_def]
      exact hv.1
    · rw [mem_ball_zero_iff, Prod.norm_def, norm_zero]
      exact max_lt ((le_max_left _ _).trans_lt hv.1) hδ
  have hbb : ∀ v ∈ Metric.ball (0 : ℝ × ℝ) (min δ 1), ι (v.1, 0) ∈ (𝓡∂ 2).boundary S.Surface :=
    fun v hv => (hιb _ (hball v hv).2.1).2 le_rfl
  refine ⟨min δ 1, fun v => S.tube (ι v, -s * (1 + max v.2 0)),
    fun v => S.tube (ι (v.1, 0), -s * (1 + v.2)), lt_min hδ one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · show S.tube (ι 0, -s * (1 + max (0 : ℝ × ℝ).2 0)) = _
    simp [hι0, s]
  · refine S.isOpenEmbedding_tube.continuous.comp_continuousOn
      ((hιc.mono fun v hv => (hball v hv).1).prodMk ?_)
    exact (continuous_const.mul
      (continuous_const.add (continuous_snd.max continuous_const))).continuousOn
  · intro v hv w hw hvw
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (S.injective_tube hvw)
    have hm : max v.2 0 = max w.2 0 := add_left_cancel (mul_left_cancel₀ (neg_ne_zero.2 hs0) h₂)
    obtain ⟨e₁, e₂⟩ := hιi v (hball v hv).1 w (hball w hw).1 h₁
    refine Prod.ext e₁ ?_
    rw [← max_zero_sub_max_neg_zero_eq_self v.2, ← max_zero_sub_max_neg_zero_eq_self w.2, hm, e₂]
  · refine S.isDecomposingTube.1.comp_contMDiffOn ((hιs.mono fun v hv => (hball v hv).1).prodMk ?_)
    exact (contDiff_const.mul (contDiff_const.add contDiff_snd)).contMDiff.contMDiffOn
  · intro v hv
    refine ⟨(S.tube_mem_boundary_iff _).2 (hbb v hv), ?_⟩
    by_cases h : 0 ≤ v.2
    · refine Or.inl ⟨S.tube_mem_cut_iff.2 fun ht => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ : -1 < -s * (1 + max v.2 0) ∧ -s * (1 + max v.2 0) < 1 := ht
        rw [max_eq_left h] at h1 h2
        rcases hs with h' | h' <;> rw [h'] at h1 h2 <;> linarith
      · refine (S.tube_mem_boundary_iff _).2 ?_
        show ι v ∈ _
        rw [hfold v h]
        exact hbb v hv
    · refine Or.inr ?_
      have hmem : S.tube (ι v, -s * (1 + max v.2 0)) ∈ S.side σ :=
        S.tube_mem_side_iff.2 (by simp [max_eq_right (not_le.1 h).le, s])
      rcases Int.units_eq_one_or σ with rfl | rfl
      exacts [Or.inl hmem, Or.inr hmem]
  · intro v h
    show S.tube _ = S.tube _
    rw [hfold v h, max_eq_left h]
  · intro v hv hlt hb
    have hb' : ι v ∈ (𝓡∂ 2).boundary S.Surface :=
      (S.tube_mem_boundary_iff (ι v, -s * (1 + max v.2 0))).1 hb
    exact hlt.not_ge ((hιb v (hball v hv).1).1 hb')
  · intro v hv
    have hlt := abs_lt.1 (hball v hv).2.2
    refine ⟨?_, fun h => ?_⟩
    · refine S.tube_mem_side_iff.trans ?_
      show -s * (1 + max v.2 0) = -s ↔ v.2 ≤ 0
      rw [mul_right_eq_self₀, or_iff_left (neg_ne_zero.2 hs0), add_eq_left, max_eq_right_iff]
    · have h' : -s * (1 + max v.2 0) = -(((-σ : ℤˣ) : ℤ) : ℝ) := S.tube_mem_side_iff.1 h
      rw [show (((-σ : ℤˣ) : ℤ) : ℝ) = -s by simp [s]] at h'
      rcases hs with h'' | h'' <;> rw [h''] at h' <;> linarith [le_max_right v.2 0]
  · intro v hv hv'
    have ht : -s * (1 + v.2) ∈ Icc (-1 : ℝ) 1 := by
      rcases hs with h | h <;> rw [h] <;> constructor <;> linarith [hv'.1, hv'.2]
    have ht' : -s * (1 + 0) ∈ Icc (-1 : ℝ) 1 := by
      rcases hs with h | h <;> rw [h] <;> norm_num
    have hA := S.isDecomposingTube.2.2.2.2.2.1 _ (hbb v hv) _ ht
    have hB := S.isDecomposingTube.2.2.2.2.2.1 _ (hbb v hv) _ ht'
    exact ⟨hA.1.trans hB.1.symm, hA.2.1.trans hB.2.1.symm, hA.2.2.trans hB.2.2.symm⟩
  · exact fun c t₀ hc hct hcb => S.exists_sideLift hU hb₀U hκ0 hκs hκ hs rfl hc hct hcb

/-- **The coordinate across the annuli at an edge.**  Where the boundary of a copy meets an edge,
the coordinate across the annuli is strictly monotone along it, uniformly next to it. -/
theorem exists_edgeSlope (hT : γ.tori = ∅) {x : M} {δ : ℝ} (hδ : 0 < δ) {G : ℝ × ℝ → M}
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ G (Metric.ball 0 δ))
    (hGb : ∀ v ∈ Metric.ball (0 : ℝ × ℝ) δ, G v ∈ (𝓡∂ 3).boundary M) (hG0 : G 0 = x)
    (hfib : ∀ v ∈ Metric.ball (0 : ℝ × ℝ) δ, v.2 ∈ Icc (-1 : ℝ) 0 →
      (G v ∈ γ.rPlus ↔ G (v.1, 0) ∈ γ.rPlus) ∧ (G v ∈ γ.rMinus ↔ G (v.1, 0) ∈ γ.rMinus) ∧
        (G v ∈ γ.annuli ↔ G (v.1, 0) ∈ γ.annuli))
    (hlift : ∀ (c : ℝ → M) (t₀ : ℝ), ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c → c t₀ = x →
      (∀ t, c t ∈ (𝓡∂ 3).boundary M) →
        ∃ ξ : ℝ → ℝ × ℝ, ξ t₀ = 0 ∧ DifferentiableAt ℝ ξ t₀ ∧ G ∘ ξ =ᶠ[𝓝 t₀] c)
    (hx : |γ.heightAcross x| = 1) :
    ∃ ε > 0, ε ≤ δ ∧ ContinuousOn (γ.heightAcross ∘ G) (Metric.ball 0 ε) ∧
      ∀ τ, |τ| < ε → InjOn (fun a => γ.heightAcross (G (a, τ))) (Ioo (-ε) ε) := by
  set φ := γ.heightAcross ∘ G
  have hball : IsOpen (Metric.ball (0 : ℝ × ℝ) δ) := Metric.isOpen_ball
  have hφs : ContDiffOn ℝ ∞ φ (Metric.ball 0 δ) := fun v hv => by
    obtain ⟨y₀⟩ : Nonempty ((𝓡∂ 3).boundary M) := ⟨⟨G v, hGb v hv⟩⟩
    classical
    let Γ : ℝ × ℝ → (𝓡∂ 3).boundary M := fun w =>
      if h : G w ∈ (𝓡∂ 3).boundary M then ⟨G w, h⟩ else y₀
    have hΓ : ∀ w ∈ Metric.ball (0 : ℝ × ℝ) δ, (Γ w : M) = G w := fun w hw => by
      simp [Γ, dif_pos (hGb w hw)]
    have hΓs : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Γ (Metric.ball 0 δ) v :=
      (Manifold.contMDiffWithinAt_boundary_iff (m := 2) (cs := boundaryCharts M)
        (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)).2
        ((hG v hv).congr hΓ (hΓ v hv))
    exact (((γ.contMDiff_boundaryCoordinate hT) (Γ v)).comp_contMDiffWithinAt v hΓs).congr
      (fun w hw => by
        simp only [φ, comp_apply, ← hΓ w hw, SuturedManifold.heightAcross_val])
      (by simp only [φ, comp_apply, ← hΓ v hv, SuturedManifold.heightAcross_val])
      |>.contDiffWithinAt
  have hd0 : HasFDerivAt φ (fderiv ℝ φ 0) 0 :=
    ((hφs.differentiableOn (by simp)).differentiableAt (hball.mem_nhds
      (Metric.mem_ball_self hδ))).hasFDerivAt
  -- the fibre runs along the edge
  have hτ : fderiv ℝ φ 0 (0, 1) = 0 := by
    have hline : HasDerivAt (fun τ : ℝ => φ (0, τ)) (fderiv ℝ φ 0 (0, 1)) 0 := by
      refine (show HasFDerivAt φ (fderiv ℝ φ 0) ((fun τ : ℝ => ((0 : ℝ), τ)) 0) from hd0
        ).comp_hasDerivAt (0 : ℝ) ?_
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    have hmin : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
    have hconst : EqOn (fun τ : ℝ => φ (0, τ)) (fun _ => γ.heightAcross x)
        (Icc (-min (δ / 2) 1) 0) := fun τ hτ => by
      have hv : ((0 : ℝ), τ) ∈ Metric.ball (0 : ℝ × ℝ) δ := by
        rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_nonpos hτ.2]
        exact max_lt hδ (by linarith [hτ.1, min_le_left (δ / 2) 1])
      obtain ⟨hp, hm, hA⟩ := hfib _ hv ⟨by linarith [hτ.1, min_le_right (δ / 2) 1], hτ.2⟩
      rw [show ((((0 : ℝ), τ) : ℝ × ℝ).1, (0 : ℝ)) = 0 from rfl, hG0] at hp hm hA
      obtain ⟨a1, p1, m1⟩ := γ.heightAcross_iff hT (hGb _ hv)
      obtain ⟨a2, p2, m2⟩ := γ.heightAcross_iff hT (hG0 ▸ hGb 0 (Metric.mem_ball_self hδ))
      rw [a1, a2] at hA
      rw [p1, p2] at hp
      rw [m1, m2] at hm
      have hle := abs_le.1 (hA.2 hx.le)
      show γ.heightAcross (G (0, τ)) = γ.heightAcross x
      rcases (abs_eq zero_le_one).1 hx with h | h
      · linarith [hp.2 h.ge, hle.2]
      · linarith [hm.2 h.le, hle.1]
    exact (uniqueDiffOn_Icc (by linarith) 0 ⟨by linarith, le_rfl⟩).eq_deriv _
      hline.hasDerivWithinAt
      ((hasDerivWithinAt_const (0 : ℝ) _ (γ.heightAcross x)).congr hconst
        (hconst ⟨by linarith, le_rfl⟩))
  -- across the edge the coordinate grows at rate one
  have hne : fderiv ℝ φ 0 ≠ 0 := by
    have hxA : x ∈ γ.annuli :=
      ((γ.heightAcross_iff hT (hG0 ▸ hGb 0 (Metric.mem_ball_self hδ))).1).2 hx.le
    obtain ⟨i, ⟨z, t₀⟩, ht₀, rfl⟩ := mem_iUnion.1 hxA
    obtain ⟨ξ, hξ0, hξd, hξ⟩ := hlift (fun t => γ.collar i (z, t)) t₀
      ((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) rfl
      fun t => γ.collar_subset i (mem_range_self _)
    intro h0
    have h1 : HasDerivAt (φ ∘ ξ) 0 t₀ := by
      have := (show HasFDerivAt φ (fderiv ℝ φ 0) (ξ t₀) by rw [hξ0]; exact hd0).comp_hasDerivAt
        t₀ hξd.hasDerivAt
      rwa [h0, zero_apply] at this
    have h2 : φ ∘ ξ =ᶠ[𝓝 t₀] fun t => t := by
      filter_upwards [hξ, (isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |t₀| < 3 / 2 by linarith [abs_le.2 ht₀])] with t ht ht'
      show γ.heightAcross ((G ∘ ξ) t) = t
      rw [ht, γ.heightAcross_collar, Profile.saturate_of_abs_le ht'.le]
    exact zero_ne_one (h1.unique ((hasDerivAt_id t₀).congr_of_eventuallyEq h2))
  have ha : fderiv ℝ φ 0 (1, 0) ≠ 0 := fun h => hne <| ContinuousLinearMap.ext fun v => by
    rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
      map_smul, map_smul, h, hτ]
    simp
  have hcont : ContinuousAt (fun v => fderiv ℝ φ v (1, 0)) 0 :=
    ((hφs.continuousOn_fderiv_of_isOpen hball (by simp)).continuousAt
      (hball.mem_nhds (Metric.mem_ball_self hδ))).clm_apply continuousAt_const
  obtain ⟨ε, hε, hεd⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (hball.mem_nhds (Metric.mem_ball_self hδ)) (hcont.eventually_ne ha))
  refine ⟨min ε δ, lt_min hε hδ, min_le_right _ _,
    hφs.continuousOn.mono (Metric.ball_subset_ball (min_le_right _ _)), fun τ hτ' a haI b hbI hab => ?_⟩
  by_contra hne'
  wlog hlt : a < b generalizing a b with H
  · exact H b hbI a haI hab.symm (Ne.symm hne') (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne'))
  have hin : ∀ c ∈ Icc a b, ((c, τ) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε := fun c hc => by
    rw [mem_ball_zero_iff, Prod.norm_def]
    refine max_lt ?_ (hτ'.trans_le (min_le_left _ _))
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [haI.1, hbI.2, hc.1, hc.2, min_le_left ε δ]
  have hder : ∀ c ∈ Icc a b, HasDerivAt (fun c => φ (c, τ)) (fderiv ℝ φ (c, τ) (1, 0)) c :=
    fun c hc =>
      (((hφs.differentiableOn (by simp)).differentiableAt
        (hball.mem_nhds (hεd (hin c hc)).1)).hasFDerivAt).comp_hasDerivAt c
        ((hasDerivAt_id c).prodMk (hasDerivAt_const c τ))
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_zero hlt
    (fun c hc => (hder c hc).continuousAt.continuousWithinAt) hab
    fun c hc => hder c (Ioo_subset_Icc_self hc)
  exact (hεd (hin c (Ioo_subset_Icc_self hc))).2 hc'

end DecomposingSurface

end Sutured
