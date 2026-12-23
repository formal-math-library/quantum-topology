/-
The boundary of the curves with a band, near the node.
-/
import Canon.Lemmas.BareCurves.BoundaryPoints
import Canon.Lemmas.BareCurves.EdgeCoordinate
import Canon.Lemmas.BareCurves.NodeFamilies
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLink

/-!
# The boundary of a curve with a band

Near the points of a band the boundary of a curve has two windows, and the boundaries of the curves
with a band run there on a hyperbola.

## Main definitions

* `BareCurves.Band.leftWindow`, `BareCurves.Band.rightWindow`: the windows.
* `BareCurves.Band.leftCoord`, `BareCurves.Band.rightCoord`: the coordinates in them.

## Main results

* `BareCurves.IsEdgeDisc.isWindow`: windows from half discs.
* `BareCurves.Band.isNodeFamily`: the boundaries of the curves with a band.
* `BareCurves.Band.boundaryPoints_curve`: their framed points.

This file contains definitions for lemmas only.
-/

open Filter Function Homfly Manifold Metric Set SkeinCount Topology
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {n : ℕ}

section Window

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {S' : Type} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [BorderedRiemannSurface S'] {γ : Fin n → ℝ → S}

/-- **A window of the boundary** at a point where a curve is linear in holomorphic coordinates. -/
theorem IsEdgeDisc.isWindow (hγ : IsBoundaryLoops γ) {J : EndoField E X} {v : S' → X}
    {e : S → S'} (he : IsOrientedDiffeo e) (hv : IsEdgeHolomorphic J v) {ρ : ℝ} {α : ℂ → S}
    (hα : IsEdgeDisc ρ α) {φ : X → Fin 3 → ℂ} (k : Fin 3)
    (hφ : ∀ a ∈ halfDisc ρ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ φ (v (e (α a))))
    (hφJ : ∀ a ∈ halfDisc ρ, ∀ w,
      (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) φ (v (e (α a))) (J (v (e (α a))) w)) =
        Complex.I • (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) φ (v (e (α a))) w))
    (hφα : ∀ a ∈ halfDisc ρ, φ (v (e (α a))) = a • Pi.single k (1 : ℂ)) :
    IsWindow ρ (fun j => {s | γ j s ∈ α '' halfDisc ρ}) fun j s => (φ (v (e (γ j s))) k).re := by
  have hγb (j : Fin n) (s : ℝ) : γ j s ∈ (𝓡∂ 2).boundary S := ((hγ.1 j).2 s).2.1
  have hre {a : ℂ} (ha : a ∈ halfDisc ρ) : φ (v (e (α a))) k = a := by simp [hφα a ha]
  have key {j : Fin n} {s : ℝ} {a : ℂ} (ha : a ∈ halfDisc ρ) (h : α a = γ j s) :
      ((φ (v (e (γ j s))) k).re : ℂ) = a := by
    rw [← h, hre ha]
    exact Complex.ext rfl ((hα.mem_boundary_iff a ha).1 (h ▸ hγb j s)).symm
  have hcoord {j : Fin n} {s : ℝ} (hs : γ j s ∈ α '' halfDisc ρ) : ∃ b : ℝ → ℝ,
      (fun s => (φ (v (e (γ j s))) k).re) =ᶠ[𝓝 s] b ∧ ContDiffAt ℝ ∞ b s ∧ 0 < deriv b s := by
    obtain ⟨a, ha, h⟩ := hs
    have h1 := key ha h
    obtain ⟨b, -, h2, h3, h4⟩ := hα.exists_coordinate hγ he hv
      (x := Pi.single k (1 : ℂ)) (by simp) hφ hφJ hφα (h1.symm ▸ ha) (j := j) (s := s)
      (by rw [h1, h])
    refine ⟨b, h4.mono fun s' hs' => ?_, h2, h3⟩
    show (φ (v (e (γ j s'))) k).re = b s'
    rw [hs'.2, hre hs'.1, Complex.ofReal_re]
  refine ⟨fun j => ?_, fun j R hR => ?_, fun j s => ?_, fun j s hs => ?_, fun j s hs => ?_,
    fun j s hs => ?_, fun a ha => ?_⟩
  · have h1 := hα.isOpen_image isOpen_univ
    rw [inter_univ] at h1
    exact h1.preimage (hγ.1 j).1.continuous
  · have h1 : {a : ℂ | 0 ≤ a.im ∧ ‖a‖ ≤ R} ⊆ halfDisc ρ := fun a ha => ⟨ha.1, ha.2.trans_lt hR⟩
    have h2 : IsCompact {a : ℂ | 0 ≤ a.im ∧ ‖a‖ ≤ R} :=
      (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le continuous_norm continuous_const)) fun a ha => mem_closedBall_zero_iff.2 ha.2
    have h3 := (h2.image_of_continuousOn (hα.contMDiffOn.continuousOn.mono h1)).isClosed.preimage
      (hγ.1 j).1.continuous
    convert h3 using 1
    ext s
    constructor
    · rintro ⟨⟨a, ha, h⟩, hs⟩
      refine ⟨a, ⟨ha.1, ?_⟩, h⟩
      rw [← key ha h, Complex.norm_real]
      exact hs
    · rintro ⟨a, ha, h⟩
      refine ⟨⟨a, h1 ha, h⟩, ?_⟩
      have h4 := ha.2
      rw [← key (h1 ha) h, Complex.norm_real] at h4
      exact h4
  · have h1 : γ j (s + 1) = γ j s := ((hγ.1 j).2 s).1
    exact ⟨by simp only [mem_ofPred_eq, h1], by simp only [h1]⟩
  · obtain ⟨b, h1, h2, -⟩ := hcoord hs
    exact h2.congr_of_eventuallyEq h1
  · obtain ⟨b, h1, -, h3⟩ := hcoord hs
    rwa [h1.deriv_eq]
  · obtain ⟨a, ha, h⟩ := hs
    have h1 := ha.2
    rwa [← key ha h, Complex.norm_real] at h1
  · have ha' : (a : ℂ) ∈ halfDisc ρ := ⟨by simp, by rwa [Complex.norm_real]⟩
    obtain ⟨⟨j, s⟩, ⟨-, h⟩, -⟩ := hγ.2 _ ((hα.mem_boundary_iff a ha').2 (by simp))
    exact ⟨j, s, ⟨a, ha', h.symm⟩, Complex.ofReal_injective (key ha' h.symm)⟩

end Window

variable {F : Set ℂ} {J : ℝ → EndoField E X} {i : SkeinCount.thickening F → X} {t₀ : ℝ}
  {u : BareMap (range i)}

namespace Band

variable (B : Band J i t₀ u) (γ : Fin n → ℝ → u.carrier)

/-- The parameters of the boundary near the first point of a band. -/
def leftWindow (j : Fin n) : Set ℝ := {s | γ j s ∈ B.left '' halfDisc B.radius}

/-- The parameters of the boundary near the second point of a band. -/
def rightWindow (j : Fin n) : Set ℝ := {s | γ j s ∈ B.right '' halfDisc B.radius}

/-- The coordinate of the boundary near the first point. -/
def leftCoord (j : Fin n) (s : ℝ) : ℝ := (B.chart 0 (u.toFun (γ j s)) 0).re

/-- The coordinate of the boundary near the second point. -/
def rightCoord (j : Fin n) (s : ℝ) : ℝ := (B.chart 0 (u.toFun (γ j s)) 1).re

variable {γ}

/-- At the time of the node the curve is linear near both points. -/
theorem chart_left_right {a : ℂ} (ha : a ∈ halfDisc B.radius) :
    ((0, u.toFun (B.left a)) ∈ B.region ∧
      B.chart 0 (u.toFun (B.left a)) = a • Pi.single (0 : Fin 3) (1 : ℂ)) ∧
    (0, u.toFun (B.right a)) ∈ B.region ∧
      B.chart 0 (u.toFun (B.right a)) = a • Pi.single (1 : Fin 3) (1 : ℂ) := by
  have h0 : (0 : ℝ) ∈ ball 0 (B.radius ^ 2) := mem_ball_self (pow_pos B.radius_pos 2)
  have h1 : |(0 : ℝ)| ≤ B.radius * ‖a‖ := by
    rw [abs_zero]
    exact mul_nonneg B.radius_pos.le (norm_nonneg a)
  have h2 := B.path_left 0 h0 a ha h1
  have h3 := B.path_right 0 h0 a ha h1
  rw [B.path_zero] at h2 h3
  refine ⟨⟨h2.1, h2.2.trans ?_⟩, h3.1, h3.2.trans ?_⟩ <;> ext k <;> fin_cases k <;> simp

/-- **The windows** of the boundary near the node. -/
theorem isWindow_left_right {w : ℝ → u.carrier → X} (hw : IsEdgeMotion J t₀ u w)
    (hγ : IsBoundaryLoops γ) : IsWindow B.radius (B.leftWindow γ) (B.leftCoord γ) ∧
      IsWindow B.radius (B.rightWindow γ) (B.rightCoord γ) := by
  obtain ⟨v, e, hv, he, hve⟩ := hw.2.2.2.self_of_nhds
  rw [hw.2.1] at hve
  have hve (p : u.carrier) : v.toFun (e p) = u.toFun p := congrFun hve p
  have h1 {x : X} (hx : (0, x) ∈ B.region) :
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ (B.chart 0) x :=
    ((B.isFlatChart.contMDiffOn.contMDiffAt (B.isFlatChart.isOpen.mem_nhds hx)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id) :)
  have h2 {x : X} (hx : (0, x) ∈ B.region) (w : E) :
      (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart 0) x (J t₀ x w)) =
        Complex.I • (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart 0) x w) := by
    have h3 := B.isFlatChart.mfderiv_structure (0, x) hx w
    simp only [B.time_zero] at h3
    exact h3
  constructor
  · have h3 := B.isEdgeDisc_left.isWindow hγ he hv (φ := B.chart 0) 0
      (fun a ha => by rw [hve]; exact h1 (B.chart_left_right ha).1.1)
      (fun a ha w => by rw [hve]; exact h2 (B.chart_left_right ha).1.1 w)
      (fun a ha => by rw [hve]; exact (B.chart_left_right ha).1.2)
    simp only [hve] at h3
    exact h3
  · have h3 := B.isEdgeDisc_right.isWindow hγ he hv (φ := B.chart 0) 1
      (fun a ha => by rw [hve]; exact h1 (B.chart_left_right ha).2.1)
      (fun a ha w => by rw [hve]; exact h2 (B.chart_left_right ha).2.1 w)
      (fun a ha => by rw [hve]; exact (B.chart_left_right ha).2.2)
    simp only [hve] at h3
    exact h3

/-- A point of the boundary in the first half disc, by its coordinate. -/
theorem eq_left (hγ : IsBoundaryLoops γ) {j : Fin n} {s : ℝ} (hs : s ∈ B.leftWindow γ j) :
    (B.leftCoord γ j s : ℂ) ∈ halfDisc B.radius ∧ B.left (B.leftCoord γ j s) = γ j s := by
  obtain ⟨a, ha, h⟩ := hs
  have h1 : (B.leftCoord γ j s : ℂ) = a := by
    rw [leftCoord, ← h, (B.chart_left_right ha).1.2]
    refine Complex.ext (by simp) ((B.isEdgeDisc_left.mem_boundary_iff a ha).1 ?_).symm
    rw [h]
    exact ((hγ.1 j).2 s).2.1
  rw [h1]
  exact ⟨ha, h⟩

/-- A point of the boundary in the second half disc, by its coordinate. -/
theorem eq_right (hγ : IsBoundaryLoops γ) {j : Fin n} {s : ℝ} (hs : s ∈ B.rightWindow γ j) :
    (B.rightCoord γ j s : ℂ) ∈ halfDisc B.radius ∧ B.right (B.rightCoord γ j s) = γ j s := by
  obtain ⟨a, ha, h⟩ := hs
  have h1 : (B.rightCoord γ j s : ℂ) = a := by
    rw [rightCoord, ← h, (B.chart_left_right ha).2.2]
    refine Complex.ext (by simp) ((B.isEdgeDisc_right.mem_boundary_iff a ha).1 ?_).symm
    rw [h]
    exact ((hγ.1 j).2 s).2.1
  rw [h1]
  exact ⟨ha, h⟩

/-- Away from the node the boundary is not at the node. -/
theorem ne_node {j : Fin n} {s : ℝ} (hx : s ∈ B.leftWindow γ j → B.leftCoord γ j s ≠ 0)
    (hy : s ∈ B.rightWindow γ j → B.rightCoord γ j s ≠ 0) :
    γ j s ≠ B.left 0 ∧ γ j s ≠ B.right 0 := by
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, norm_zero.trans_lt B.radius_pos⟩
  constructor <;> intro h
  · refine hx ⟨0, h0, h.symm⟩ ?_
    simp [leftCoord, h, (B.chart_left_right h0).1.2]
  · refine hy ⟨0, h0, h.symm⟩ ?_
    simp [rightCoord, h, (B.chart_left_right h0).2.2]

/-- Away from the node the boundaries of the curves stay in a neighbourhood. -/
theorem eventually_path_mem {w : ℝ → u.carrier → X} (hw : IsEdgeMotion J t₀ u w)
    (hγ : IsBoundaryLoops γ) {U : Set X} (hU : IsOpen U)
    (huU : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, u.toFun p ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 0, ∀ j s, (s ∈ B.leftWindow γ j → ε ≤ |B.leftCoord γ j s|) →
      (s ∈ B.rightWindow γ j → ε ≤ |B.rightCoord γ j s|) → B.path r (γ j s) ∈ U := by
  obtain ⟨hA, hB⟩ := B.isWindow_left_right hw hγ
  have h1 : ∀ᶠ r in 𝓝 0, ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
      (s ∈ B.leftWindow γ j → ε ≤ |B.leftCoord γ j s|) →
      (s ∈ B.rightWindow γ j → ε ≤ |B.rightCoord γ j s|) → B.path r (γ j s) ∈ U := by
    refine eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually
      fun s _ => ?_
    by_cases h2 : s ∈ B.leftWindow γ j ∧ |B.leftCoord γ j s| < ε
    · filter_upwards [(continuous_snd.tendsto ((0 : ℝ), s)).eventually
        (((hA.isOpen j).mem_nhds h2.1 : _ ∈ 𝓝 s)),
        (continuous_snd.tendsto ((0 : ℝ), s)).eventually ((hA.contDiffAt j s
          h2.1).continuousAt.abs.eventually_lt continuousAt_const h2.2)] with q h3 h4 h5
      exact absurd (h5 h3) h4.not_ge
    by_cases h2' : s ∈ B.rightWindow γ j ∧ |B.rightCoord γ j s| < ε
    · filter_upwards [(continuous_snd.tendsto ((0 : ℝ), s)).eventually
        (((hB.isOpen j).mem_nhds h2'.1 : _ ∈ 𝓝 s)),
        (continuous_snd.tendsto ((0 : ℝ), s)).eventually ((hB.contDiffAt j s
          h2'.1).continuousAt.abs.eventually_lt continuousAt_const h2'.2)] with q h3 h4 _ h5
      exact absurd (h5 h3) h4.not_ge
    obtain ⟨h3, h4⟩ := B.ne_node (fun h3 h4 => h2 ⟨h3, by rwa [h4, abs_zero]⟩)
      fun h3 h4 => h2' ⟨h3, by rwa [h4, abs_zero]⟩
    have h5 : ContinuousAt (fun q : ℝ × ℝ => B.path q.1 (γ j q.2)) (0, s) :=
      ContinuousAt.comp (g := fun q : ℝ × u.carrier => B.path q.1 q.2)
        (f := fun q : ℝ × ℝ => (q.1, γ j q.2)) (B.contMDiffAt_path _ h3 h4).continuousAt
        (continuousAt_fst.prodMk ((hγ.1 j).1.continuous.continuousAt.comp continuousAt_snd))
    have h6 : B.path 0 (γ j s) ∈ U := by
      rw [B.path_zero]
      exact huU _ ((hγ.1 j).2 s).2.1
    exact (h5.eventually_mem (hU.mem_nhds h6)).mono fun q hq _ _ => hq
  filter_upwards [h1] with r hr j s hs hs'
  have h2 (s : ℝ) : γ j (s + 1) = γ j s := ((hγ.1 j).2 s).1
  have h3 : γ j (Int.fract s) = γ j s := by
    have h4 : Periodic (γ j) 1 := h2
    simpa using h4.sub_int_mul_eq (x := s) ⌊s⌋
  have h4 := hr j (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  simp only [leftWindow, rightWindow, leftCoord, rightCoord, mem_ofPred_eq, h3] at h4
  exact h4 hs hs'

/-- The curves are smooth maps of the old surface off the node. -/
theorem contMDiffAt_path_of_mem {r : ℝ} (hr : r ∈ Ioo 0 (B.radius ^ 2)) {p : u.carrier}
    (hp : p ∈ offDiscs B.radius r B.left B.right) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ (B.path r) p := by
  have h1 := (isOpen_offDiscs B.radius_pos B.isEdgeDisc_left B.isEdgeDisc_right hr.2).mem_nhds hp
  refine ((B.isClean r hr).1.contMDiffAt.comp p
    ((B.contMDiffOn_map r hr).contMDiffAt h1)).congr_of_eventuallyEq ?_
  filter_upwards [h1] with x hx using (B.curve_map r hr x hx).symm

/-- Away from the node the boundary is off the node. -/
theorem mem_offDiscs (hγ : IsBoundaryLoops γ) {r : ℝ} {j : Fin n} {s : ℝ}
    (hx : s ∈ B.leftWindow γ j → r < B.radius * |B.leftCoord γ j s|)
    (hy : s ∈ B.rightWindow γ j → r < B.radius * |B.rightCoord γ j s|) :
    γ j s ∈ offDiscs B.radius r B.left B.right := by
  refine fun a ha har => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : s ∈ B.leftWindow γ j := ⟨a, ha, h.symm⟩
    obtain ⟨h2, h3⟩ := B.eq_left hγ h1
    obtain rfl := B.isEdgeDisc_left.injOn h2 ha (h3.trans h)
    rw [Complex.norm_real] at har
    exact (hx h1).not_ge har
  · have h1 : s ∈ B.rightWindow γ j := ⟨a, ha, h.symm⟩
    obtain ⟨h2, h3⟩ := B.eq_right hγ h1
    obtain rfl := B.isEdgeDisc_right.injOn h2 ha (h3.trans h)
    rw [Complex.norm_real] at har
    exact (hy h1).not_ge har

/-- **The boundaries of the curves with a band** are closed curves near a node. -/
theorem isNodeFamily {w : ℝ → u.carrier → X} (hw : IsEdgeMotion J t₀ u w) (hγ : IsBoundaryLoops γ)
    {U : Set X} {κ : X → R3} (hU : IsOpen U) (hκ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, R3) ∞ κ U)
    (huU : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, u.toFun p ∈ U) {Θ V : ℝ × R3 → R3}
    (hΘ : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ Θ q)
    (hΘκ : ∀ q ∈ B.region, ∀ a b : ℝ, B.chart q.1 q.2 = ![(a : ℂ), (b : ℂ), 0] →
      κ q.2 = Θ (q.1, !₂[a, b, 0]))
    (hΘV : ∀ r p, Θ (r, p) = Θ (r, !₂[p 0, p 1, 0]) + p 2 • V (r, Θ (r, !₂[p 0, p 1, 0])))
    (hV : ∀ j s, ∀ᶠ q in 𝓝 (0, κ (u.toFun (γ j s))), ContDiffAt ℝ ∞ V q) :
    IsNodeFamily B.radius Θ V (fun r j s => κ (B.path r (γ j s))) (B.leftWindow γ) (B.rightWindow γ)
      (B.leftCoord γ) (B.rightCoord γ) := by
  obtain ⟨hA, hB⟩ := B.isWindow_left_right hw hγ
  have hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun := by
    have h1 := hw.1.comp ((contMDiff_const (c := t₀)).prodMk contMDiff_id)
    have h2 : (fun q : ℝ × u.carrier => w q.1 q.2) ∘ (fun p => (t₀, id p)) = u.toFun := hw.2.1
    rwa [h2] at h1
  refine ⟨hA, hB, fun j => disjoint_left.2 fun s hs hs' => disjoint_left.1 B.disjoint hs hs',
    fun r j s => congrArg (fun p => κ (B.path r p)) ((hγ.1 j).2 s).1,
    fun r hr j s hs hrs => ?_, fun r hr j s hs hrs => ?_, fun j s hx hy => ?_,
    fun ε hε => ?_, hΘ, fun j s => ?_, hΘV⟩
  · obtain ⟨h1, h2⟩ := B.eq_left hγ hs
    have h3 := B.path_left r (mem_ball_zero_iff.2 hr) _ h1 (by rwa [Complex.norm_real])
    rw [h2] at h3
    exact hΘκ _ h3.1 _ _ (h3.2.trans (by push_cast; rfl))
  · obtain ⟨h1, h2⟩ := B.eq_right hγ hs
    have h3 := B.path_right r (mem_ball_zero_iff.2 hr) _ h1 (by rwa [Complex.norm_real])
    rw [h2] at h3
    exact hΘκ _ h3.1 _ _ (h3.2.trans (by push_cast; rfl))
  · obtain ⟨h1, h2⟩ := B.ne_node hx hy
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun q : ℝ × ℝ => B.path q.1 (γ j q.2)) (0, s) :=
      ContMDiffAt.comp (g := fun q : ℝ × u.carrier => B.path q.1 q.2)
        (f := fun q : ℝ × ℝ => (q.1, γ j q.2)) (0, s) (B.contMDiffAt_path _ h1 h2)
        ((contDiff_fst.contMDiff (0, s)).prodMk
          (((hγ.1 j).1 s).comp ((0 : ℝ), s) (contDiff_snd.contMDiff (0, s))))
    have h4 : B.path 0 (γ j s) ∈ U := by
      rw [B.path_zero]
      exact huU _ ((hγ.1 j).2 s).2.1
    exact (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp
      (f := fun q : ℝ × ℝ => B.path q.1 (γ j q.2)) (0, s) (hκ.contMDiffAt (hU.mem_nhds h4))
        h3)).of_le (by simp)
  · have hρ := B.radius_pos
    filter_upwards [B.eventually_path_mem hw hγ hU huU hε, Iio_mem_nhds (mul_pos hρ hε),
      Iio_mem_nhds (pow_pos hρ 2)] with r h1 h2 h3 h0 j s hx hy
    have h4 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ (B.path r) (γ j s) := by
      rcases h0.eq_or_lt with rfl | h0
      · rw [B.path_zero]
        exact hus _
      · refine B.contMDiffAt_path_of_mem ⟨h0, h3⟩ (B.mem_offDiscs hγ (fun h5 => ?_) fun h5 => ?_)
        · exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left (hx h5) hρ.le)
        · exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left (hy h5) hρ.le)
    exact contMDiffAt_iff_contDiffAt.1 ((hκ.contMDiffAt (hU.mem_nhds (h1 j s hx hy))).comp s
      (h4.comp s ((hγ.1 j).1 s)))
  · simp only [B.path_zero]
    exact hV j s

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **The framed points of the boundary** of a curve with a band. -/
theorem boundaryPoints_curve (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hγ : IsBoundaryLoops γ)
    {U : Set X} {κ : X → R3} (hU : IsOpen U) (hκ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, R3) ∞ κ U)
    (hκi : ∀ m, i m ∈ U → κ (i m) = m) {δ r : ℝ} (hδ : 0 < δ) (hδρ : 8 * δ ≤ B.radius)
    (hr : r ∈ Ioc 0 (δ ^ 2)) (hrU : ∀ j s,
      (s ∈ B.leftWindow γ j → r < 8 * δ * |B.leftCoord γ j s|) →
      (s ∈ B.rightWindow γ j → r < 8 * δ * |B.rightCoord γ j s|) → B.path r (γ j s) ∈ U)
    (V : R3 → R3) :
    boundaryPoints (E := E) i (fun m => V m) (B.curve r).toFun =
      ⋃ j, framedPointsOn (fun s => κ (B.path r (γ j s))) (fun s => V (κ (B.path r (γ j s))))
        {s | (s ∈ B.leftWindow γ j → r < 8 * δ * |B.leftCoord γ j s|) ∧
          (s ∈ B.rightWindow γ j → r < 8 * δ * |B.rightCoord γ j s|)} := by
  have hr' : r ∈ Ioo 0 (B.radius ^ 2) := ⟨hr.1, by nlinarith [hr.2]⟩
  have hγb (j : Fin n) (s : ℝ) : γ j s ∈ (𝓡∂ 2).boundary u.carrier := ((hγ.1 j).2 s).2.1
  have hoff {j : Fin n} {s : ℝ} (hx : s ∈ B.leftWindow γ j → r < 8 * δ * |B.leftCoord γ j s|)
      (hy : s ∈ B.rightWindow γ j → r < 8 * δ * |B.rightCoord γ j s|) :
      γ j s ∈ offDiscs B.radius r B.left B.right :=
    B.mem_offDiscs hγ (fun h => (hx h).trans_le (mul_le_mul_of_nonneg_right hδρ (abs_nonneg _)))
      fun h => (hy h).trans_le (mul_le_mul_of_nonneg_right hδρ (abs_nonneg _))
  have hopen := isOpen_offDiscs B.radius_pos B.isEdgeDisc_left B.isEdgeDisc_right hr'.2
  have key {j : Fin n} {s : ℝ} (hx : s ∈ B.leftWindow γ j → r < 8 * δ * |B.leftCoord γ j s|)
      (hy : s ∈ B.rightWindow γ j → r < 8 * δ * |B.rightCoord γ j s|) :
      edgePoints (E := E) i V (B.curve r).toFun (B.map r (γ j s)) =
        framedPointsOn (fun s => κ (B.path r (γ j s))) (fun s => V (κ (B.path r (γ j s)))) {s} := by
    have h1 := hoff hx hy
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => B.path r (γ j s)) s :=
      (B.contMDiffAt_path_of_mem hr' h1).comp s ((hγ.1 j).1 s)
    have h3 := hrU j s hx hy
    refine edgePoints_eq hi hγ hopen h1 (B.contMDiffOn_map r hr') (B.preservesAt_map r hr')
      (fun p hp => (B.map_mem_boundary_iff r hr' p hp).2) (B.isClean r hr').1 V
      ((contMDiffAt_iff_contDiffAt.1 ((hκ.contMDiffAt (hU.mem_nhds h3)).comp s
        h2)).differentiableAt (by simp)) ?_
    filter_upwards [(hγ.1 j).1.continuous.continuousAt.eventually_mem (hopen.mem_nhds h1),
      h2.continuousAt.eventually_mem (hU.mem_nhds h3)] with s' h4 h5
    obtain ⟨m, hm⟩ := (B.curve r).mapsTo_boundary
      ((B.map_mem_boundary_iff r hr' _ h4).2 (hγb j s'))
    have h6 : i m = B.path r (γ j s') := hm.trans (B.curve_map r hr' _ h4)
    have h7 : κ (B.path r (γ j s')) = m := h6 ▸ hκi m (h6 ▸ h5)
    exact ⟨h7 ▸ m.2, by simpa only [h7] using hm⟩
  have hmem {j : Fin n} {s : ℝ} {q : R3 × R3 × R3}
      (hq : q ∈ edgePoints (E := E) i V (B.curve r).toFun (B.map r (γ j s)))
      (hx : s ∈ B.leftWindow γ j → r < 8 * δ * |B.leftCoord γ j s|)
      (hy : s ∈ B.rightWindow γ j → r < 8 * δ * |B.rightCoord γ j s|) :
      q ∈ ⋃ j, framedPointsOn (fun s => κ (B.path r (γ j s)))
        (fun s => V (κ (B.path r (γ j s))))
        {s | (s ∈ B.leftWindow γ j → r < 8 * δ * |B.leftCoord γ j s|) ∧
          (s ∈ B.rightWindow γ j → r < 8 * δ * |B.rightCoord γ j s|)} := by
    rw [key hx hy] at hq
    exact mem_iUnion.2 ⟨j, mem_framedPointsOn_iff.2 ⟨s, ⟨hx, hy⟩, hq⟩⟩
  have hbig {a b : ℝ} (hab : a * b = r) (ha : 0 ≤ a) (h : 8 * δ * a ≤ r) : r < 8 * δ * b := by
    have h1 : 0 < a := ha.lt_of_ne' fun h1 => by simp [← hab, h1] at hr
    have h2 : 8 * δ ≤ b := le_of_mul_le_mul_right (by linarith) h1
    nlinarith [hr.2]
  ext q
  constructor
  · rintro ⟨p, hp, hq⟩
    have hq : q ∈ edgePoints (E := E) i V (B.curve r).toFun p := hq
    obtain ⟨x, hx, rfl⟩ := B.surjOn_map r hr' (mem_univ p)
    obtain ⟨⟨j, s⟩, ⟨-, rfl⟩, -⟩ := hγ.2 x ((B.map_mem_boundary_iff r hr' x hx).1 hp)
    by_cases h1 : s ∈ B.leftWindow γ j ∧ 8 * δ * |B.leftCoord γ j s| ≤ r
    · obtain ⟨ha, ha'⟩ := B.eq_left hγ h1.1
      rw [← ha'] at hx hp hq
      obtain ⟨b, hb, hab, hrb, h2⟩ := B.exists_map_left_eq hr' ha
        ((left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint ha).1 hx)
      have hb' : B.right b ∈ offDiscs B.radius r B.left B.right := by
        rw [offDiscs_swap]
        exact (left_mem_offDiscs_iff B.isEdgeDisc_right B.disjoint.symm hb).2 hrb
      rw [h2] at hp hq
      obtain ⟨⟨j', s'⟩, ⟨-, h3⟩, -⟩ := hγ.2 _ ((B.map_mem_boundary_iff r hr' _ hb').1 hp)
      have h4 : s' ∈ B.rightWindow γ j' := ⟨b, hb, h3.symm⟩
      obtain ⟨h5, h6⟩ := B.eq_right hγ h4
      obtain rfl := B.isEdgeDisc_right.injOn h5 hb (h6.trans h3)
      rw [Complex.norm_real, Complex.norm_real] at hab
      rw [h6] at hq
      exact hmem hq (fun h7 => (disjoint_left.1 B.disjoint h7 h4).elim)
        fun _ => hbig hab (norm_nonneg _) h1.2
    by_cases h2 : s ∈ B.rightWindow γ j ∧ 8 * δ * |B.rightCoord γ j s| ≤ r
    · obtain ⟨hb, hb'⟩ := B.eq_right hγ h2.1
      rw [← hb'] at hx hp hq
      rw [offDiscs_swap] at hx
      obtain ⟨a, ha, hab, hra, h3⟩ := B.exists_map_right_eq hr' hb
        ((left_mem_offDiscs_iff B.isEdgeDisc_right B.disjoint.symm hb).1 hx)
      have ha' := (left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint ha).2 hra
      rw [h3] at hp hq
      obtain ⟨⟨j', s'⟩, ⟨-, h4⟩, -⟩ := hγ.2 _ ((B.map_mem_boundary_iff r hr' _ ha').1 hp)
      have h5 : s' ∈ B.leftWindow γ j' := ⟨a, ha, h4.symm⟩
      obtain ⟨h6, h7⟩ := B.eq_left hγ h5
      obtain rfl := B.isEdgeDisc_left.injOn h6 ha (h7.trans h4)
      rw [Complex.norm_real, Complex.norm_real, mul_comm] at hab
      rw [h7] at hq
      exact hmem hq (fun _ => hbig hab (norm_nonneg _) h2.2)
        fun h8 => (disjoint_left.1 B.disjoint h5 h8).elim
    · exact hmem hq (fun h3 => not_le.1 fun h4 => h1 ⟨h3, h4⟩)
        fun h3 => not_le.1 fun h4 => h2 ⟨h3, h4⟩
  · intro hq
    obtain ⟨j, hq⟩ := mem_iUnion.1 hq
    obtain ⟨s, ⟨hx, hy⟩, hq⟩ := mem_framedPointsOn_iff.1 hq
    rw [← key hx hy] at hq
    exact ⟨_, (B.map_mem_boundary_iff r hr' _ (hoff hx hy)).2 (hγb j s), hq⟩

end Band

end BareCurves
