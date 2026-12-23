/-
The disc at a node with a hole.
-/
import Canon.Lemmas.BareCurves.Neck.Commute
import Canon.Lemmas.BareCurves.Neck.FlatParts

/-!
# The disc at a node with a hole

## Main definitions

* `BareCurves.Hole.coord B`: the parameter of the points of the disc.
* `BareCurves.Hole.normalForm`: the coordinate of normal vectors.

## Main results

* `BareCurves.Hole.Turns.isFlatPart`: over the disc the rotation along the limit curve is constant
  in flat coordinates.
* `BareCurves.Hole.Turns.dbar_comp_coord`: holomorphic functions of the parameter are holomorphic.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J' : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)}

namespace Hole

/-- The normal part of `z` has the coordinates `c • (1, i, 0) + z 2 • (0, 0, 1)` with this `c`. -/
def normalForm : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.proj 0 - Complex.I • ContinuousLinearMap.proj 1)

theorem normalForm_apply (z : Fin 3 → ℂ) : normalForm z = (z 0 - Complex.I * z 1) / 2 := by
  change (2 : ℂ)⁻¹ * (z 0 - Complex.I * z 1) = _
  ring

variable (B : Hole J' i t₀ u)

/-- The parameter of the points of the disc. -/
def coord (p : u.carrier) : ℂ :=
  (B.chart 0 (u.toFun p) 0 + Complex.I * B.chart 0 (u.toFun p) 1) / 2

variable {a : ℂ}

theorem injOn_disc : InjOn B.disc (ball 0 B.radius) :=
  injOn_iff_injective.2 B.isOpenEmbedding_disc.injective

theorem chart_disc (ha : a ∈ ball 0 B.radius) : (0, u.toFun (B.disc a)) ∈ B.region ∧
    B.chart 0 (u.toFun (B.disc a)) = ![a, -Complex.I * a, 0] := by
  have h := B.path_disc 0 (mem_ball_self (pow_pos B.radius_pos 2)) a ha (by
    rw [abs_zero]
    exact mul_nonneg B.radius_pos.le (norm_nonneg a))
  rwa [B.path_zero, Complex.ofReal_zero, zero_div, add_zero, sub_zero] at h

theorem coord_disc (ha : a ∈ ball 0 B.radius) : B.coord (B.disc a) = a := by
  rw [coord, (B.chart_disc ha).2]
  change (a + Complex.I * (-Complex.I * a)) / 2 = a
  linear_combination -a / 2 * Complex.I_mul_I

theorem disc_mem_image_iff {O : Set ℂ} (hO : O ⊆ ball 0 B.radius) (ha : a ∈ ball 0 B.radius) :
    B.disc a ∈ B.disc '' O ↔ a ∈ O :=
  B.injOn_disc.mem_image_iff hO ha

/-- Closed discs are closed. -/
theorem isClosed_image_disc {s : ℝ} (hs : s < B.radius) : IsClosed (B.disc '' closedBall 0 s) := by
  have := u.borderedRiemannSurface.toT2Space
  exact ((isCompact_closedBall 0 s).image_of_continuousOn
    (B.contMDiffOn_disc.continuousOn.mono (closedBall_subset_ball hs))).isClosed

/-- Every component has points off the disc. -/
theorem connectedComponent_inter_nonempty {s : ℝ} (hs : s < B.radius) (hs0 : 0 ≤ s)
    (p : u.carrier) : (connectedComponent p ∩ (B.disc '' closedBall 0 s)ᶜ).Nonempty := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  obtain ⟨c, hsc, hc⟩ := exists_between hs
  have hc0 : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg (hs0.trans hsc.le)]
  have hc' : (c : ℂ) ∈ ball 0 B.radius := mem_ball_zero_iff.2 (hc0.trans_lt hc)
  by_contra h
  obtain ⟨a, ha, hap⟩ := not_not.1 fun h2 => h ⟨p, mem_connectedComponent, h2⟩
  have h1 : IsPreconnected (B.disc '' ball 0 B.radius) :=
    (convex_ball 0 B.radius).isPreconnected.image _ B.contMDiffOn_disc.continuousOn
  refine h ⟨B.disc c, ?_, fun h2 => ?_⟩
  · exact h1.subset_connectedComponent ⟨a, closedBall_subset_ball hs ha, hap⟩ ⟨c, hc', rfl⟩
  · rw [B.disc_mem_image_iff (closedBall_subset_ball hs) hc', mem_closedBall_zero_iff, hc0] at h2
    exact hsc.not_ge h2

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {B} {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}

/-- Over the disc the rotation along the limit curve is constant in flat coordinates. -/
theorem Turns.isFlatPart (T : B.Turns N W) : IsFlatPart (J' t₀) i u.toFun T.limit (B.chart 0)
    ![1, Complex.I, 0] (fun _ => normalForm) (B.disc '' ball 0 T.size) where
  isOpen := B.isOpen_image_disc isOpen_ball (ball_subset_ball T.size_lt.le)
  exists_isFlatChart := by
    refine ⟨fun r => J' (B.time r), B.chart, B.region, 0, congrArg J' B.time_zero, rfl,
      B.isFlatChart, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (B.chart_disc (ball_subset_ball T.size_lt.le ha)).1
  turn_apply := by
    rintro _ ⟨a, ha, rfl⟩ v z
    rw [T.limit_disc a ha, normalForm_apply]
  eventually_eq _ _ := .of_forall fun _ => rfl
  form_apply _ _ := by
    rw [normalForm_apply, normalForm_apply]
    constructor
    · change (1 - Complex.I * Complex.I) / 2 = 1
      rw [Complex.I_mul_I]
      norm_num
    · simp
  apply_two := rfl
  im_eq_zero := by
    rintro _ ⟨a, ha, rfl⟩ h
    exact absurd (B.disc_mem_interior a (ball_subset_ball T.size_lt.le ha))
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.not.2 (not_not.2 h))

section Functions

variable (T : B.Turns N W) (hu : IsBorderedCurve (J' t₀) i u.toFun) {p : u.carrier}
  (hp : p ∈ B.disc '' ball 0 T.size)
include hu hp

/-- Smooth functions of the parameter are smooth. -/
theorem Turns.contMDiffAt_comp_coord {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℂ → V} (hF : ContDiffAt ℝ ∞ F (B.coord p)) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, V) ∞ (fun q => F (B.coord q)) p := by
  let k (y : Fin 3 → ℂ) : ℂ := (y 0 + Complex.I * y 1) / 2
  have hk : ContDiffAt ℝ ∞ k (B.chart 0 (u.toFun p)) := by
    simp only [k]
    fun_prop
  exact ContMDiffAt.comp (g := fun y => F (k y)) (f := fun q => B.chart 0 (u.toFun q)) p
    (ContDiffAt.comp (g := F) (f := k) _ hF hk).contMDiffAt
    (T.isFlatPart.contMDiffAt_chart hu.contMDiff hp)

/-- Holomorphic functions of the parameter are holomorphic. -/
theorem Turns.dbar_comp_coord {F : ℂ → Fin 3 → ℂ} (hF : DifferentiableAt ℂ F (B.coord p)) :
    MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => F (B.coord q)) p ∧
      dbar (fun q => F (B.coord q)) p = 0 := by
  let k (y : Fin 3 → ℂ) : ℂ := (y 0 + Complex.I * y 1) / 2
  have hk : DifferentiableAt ℂ k (B.chart 0 (u.toFun p)) := by
    simp only [k]
    fun_prop
  have h := DifferentiableAt.comp (g := F) (f := k) _ hF hk
  exact ⟨MDifferentiableAt.comp (g := fun y => F (k y)) (f := fun q => B.chart 0 (u.toFun q)) p
    (h.restrictScalars ℝ).mdifferentiableAt
    ((T.isFlatPart.contMDiffAt_chart hu.contMDiff hp).mdifferentiableAt (by simp)),
    T.isFlatPart.dbar_comp_eq_zero hu hp h⟩

end Functions

end Hole

end BareCurves
