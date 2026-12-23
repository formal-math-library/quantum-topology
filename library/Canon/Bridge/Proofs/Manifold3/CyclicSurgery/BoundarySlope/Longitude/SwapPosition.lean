/-
A straight position with the two pieces exchanged.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.StageFrontier

/-!
# A straight position with the two pieces exchanged

Turning the torus by half a period exchanges the two pieces of a straight position and of its
parametrised solid part.  The two stages with all the sectors of one piece filled cover the space
and meet in the surface of either.

## Main definitions

* `CyclicSurgery.TubedPosition.swap`, `CyclicSurgery.TubedPosition.SolidParam.swap`

## Main results

* `CyclicSurgery.TubedPosition.exists_flat_chart_swap`: flatness is kept.
* `CyclicSurgery.TubedPosition.SolidParam.stage_union_swap_stage`, `stage_inter_swap_stage`
-/

open Set Metric Topology Real

noncomputable section

namespace CyclicSurgery.TubedPosition

variable {W : Type*} [TopologicalSpace W] (P : TubedPosition W)

/-- Half a period turns the height test round. -/
theorem exp_pi_div_num_pow : ((Circle.exp (π / P.num) : Circle) : ℂ) ^ P.num = -1 := by
  have h : (P.num : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.num_pos.ne'
  rw [Circle.coe_exp, ← Complex.exp_nat_mul, show (P.num : ℂ) *
    (((π / P.num : ℝ) : ℂ) * Complex.I) = π * Complex.I by push_cast; field_simp]
  exact Complex.exp_pi_mul_I

/-- The height after half a period. -/
theorem im_mul_exp_pow (θ : Circle) :
    (((θ * Circle.exp (π / P.num) : Circle) : ℂ) ^ P.num).im = -((θ : ℂ) ^ P.num).im := by
  rw [Circle.coe_mul, mul_pow, P.exp_pi_div_num_pow, mul_neg_one, Complex.neg_im]

/-- The turn of the chart. -/
def turn : (Circle × Circle) × ℝ ≃ₜ (Circle × Circle) × ℝ :=
  ((Homeomorph.refl Circle).prodCongr (Homeomorph.mulRight (Circle.exp (π / P.num)))).prodCongr
    (Homeomorph.refl ℝ)

/-- The straight position with the pieces exchanged. -/
def swap : TubedPosition W where
  solid := P.solid
  pieceOne := P.pieceTwo
  pieceTwo := P.pieceOne
  isClosed_solid := P.isClosed_solid
  isClosed_pieceOne := P.isClosed_pieceTwo
  isClosed_pieceTwo := P.isClosed_pieceOne
  union_eq_univ := by rw [union_right_comm]; exact P.union_eq_univ
  num := P.num
  num_pos := P.num_pos
  chart := P.chart ∘ P.turn
  isOpenEmbedding_chart := P.isOpenEmbedding_chart.comp P.turn.isOpenEmbedding
  chart_mem_solid q := P.chart_mem_solid _
  chart_mem_pieceOne q := by
    rw [Function.comp_apply, P.chart_mem_pieceTwo]
    show 0 ≤ q.2 ∧ 0 ≤ (((q.1.2 * Circle.exp (π / P.num) : Circle) : ℂ) ^ P.num).im ↔ _
    rw [P.im_mul_exp_pow, neg_nonneg]
  chart_mem_pieceTwo q := by
    rw [Function.comp_apply, P.chart_mem_pieceOne]
    show 0 ≤ q.2 ∧ (((q.1.2 * Circle.exp (π / P.num) : Circle) : ℂ) ^ P.num).im ≤ 0 ↔ _
    rw [P.im_mul_exp_pow, neg_nonpos]
  solid_inter := by
    rw [EquivLike.range_comp, union_comm P.pieceTwo]
    exact P.solid_inter

/-- The exchanged position has the same surface. -/
theorem swap_surface : P.swap.surface = P.surface := inter_comm _ _

/-- The exchanged position is flat where the position is. -/
theorem exists_flat_chart_swap
    (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
      ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0)) :
    ∀ x ∈ P.swap.surface, x ∉ range P.swap.chart →
      ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source,
          (y ∈ P.swap.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.swap.outer ↔ (Φ y).2 ≤ 0) := by
  intro x hx hxc
  have hxc' : x ∉ range P.chart := fun h => hxc (by
    rw [show P.swap.chart = P.chart ∘ P.turn from rfl, EquivLike.range_comp]
    exact h)
  rw [P.swap_surface] at hx
  obtain ⟨Φ, hxΦ, hΦ⟩ := hflat x hx hxc'
  have hxs : x ∉ P.solid := fun h => hxc' (P.solid_inter ⟨h, .inl hx.1⟩)
  let Ψ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (Φ.restrOpen P.solidᶜ P.isClosed_solid.isOpen_compl).trans
      ((Homeomorph.refl (EuclideanSpace ℝ (Fin 2))).prodCongr
        (Homeomorph.neg ℝ)).toOpenPartialHomeomorph
  have hsrc : ∀ y, y ∈ Ψ.source ↔ y ∈ Φ.source ∧ y ∉ P.solid := fun y => by simp [Ψ]
  refine ⟨Ψ, (hsrc x).2 ⟨hxΦ, hxs⟩, fun y hy => ?_⟩
  obtain ⟨hyΦ, hys⟩ := (hsrc y).1 hy
  have hval : (Ψ y).2 = -(Φ y).2 := rfl
  obtain ⟨h1, h2⟩ := hΦ y hyΦ
  rw [hval, neg_nonneg, neg_nonpos]
  refine ⟨?_, ?_⟩
  · rw [← h2]
    exact ⟨Or.inr, fun h => h.resolve_left hys⟩
  · rw [← h1]
    exact ⟨fun h => h.resolve_left hys, Or.inr⟩

namespace SolidParam

variable {P} (E : P.SolidParam)

/-- The exchanged parametrisation of the solid part. -/
protected def swap : P.swap.SolidParam where
  hat x := E.hat (x.1, x.2 * Circle.exp (π / P.num))
  isOpenEmbedding_hat := E.isOpenEmbedding_hat.comp ((Homeomorph.refl ℂ).prodCongr
    (Homeomorph.mulRight (Circle.exp (π / P.num)))).isOpenEmbedding
  hat_radial q := E.hat_radial (P.turn q)
  hat_mem_solid x := E.hat_mem_solid _
  solid_subset := fun y hy => by
    obtain ⟨x, rfl⟩ := E.solid_subset hy
    exact ⟨(x.1, x.2 * (Circle.exp (π / P.num))⁻¹), by simp⟩

theorem swap_hat (z : ℂ) (θ : Circle) :
    E.swap.hat (z, θ) = E.hat (z, θ * Circle.exp (π / P.num)) := rfl

/-- An angle is of the second piece when half a period before it is one of the first. -/
theorem mul_inv_mem_negAngles {θ : Circle} :
    θ * (Circle.exp (π / P.num))⁻¹ ∈ negAngles P.num ↔ 0 ≤ ((θ : ℂ) ^ P.num).im := by
  have h := P.im_mul_exp_pow (θ * (Circle.exp (π / P.num))⁻¹)
  rw [inv_mul_cancel_right] at h
  show ((((θ * (Circle.exp (π / P.num))⁻¹ : Circle) : ℂ)) ^ P.num).im ≤ 0 ↔ _
  constructor <;> intro h' <;> linarith

/-- A point of the parametrisation in the exchanged stage. -/
theorem hat_mem_swap_stage (z : ℂ) (θ : Circle) :
    E.hat (z, θ) ∈ E.swap.stage (negAngles P.num) ↔ 0 ≤ ((θ : ℂ) ^ P.num).im := by
  have e : E.hat (z, θ) = E.swap.hat (z, θ * (Circle.exp (π / P.num))⁻¹) := by
    rw [E.swap_hat, inv_mul_cancel_right]
  rw [e]
  refine (E.swap.hat_mem_stage (A := negAngles P.num) _ subset_rfl).trans ?_
  exact ⟨fun h => mul_inv_mem_negAngles.1 h.1,
    fun h => ⟨mul_inv_mem_negAngles.2 h, .inr (mul_inv_mem_negAngles.2 h)⟩⟩

/-- The two full stages cover. -/
theorem stage_union_swap_stage :
    E.stage (negAngles P.num) ∪ E.swap.stage (negAngles P.num) = univ := by
  refine eq_univ_of_forall fun y => ?_
  rcases (P.union_eq_univ.ge (mem_univ y)) with (h | h) | h
  · obtain ⟨⟨z, θ⟩, rfl⟩ := E.solid_subset h
    rcases le_total ((θ : ℂ) ^ P.num).im 0 with hθ | hθ
    · exact .inl (.inr ⟨(z, θ), ⟨mem_closedBall_zero_iff.2 ((E.hat_mem_solid _).1 h), hθ⟩, rfl⟩)
    · exact .inr ((E.hat_mem_swap_stage z θ).2 hθ)
  · exact .inl (E.pieceOne_subset_stage h)
  · exact .inr (E.swap.pieceOne_subset_stage h)

/-- The two full stages meet in the surface of the first. -/
theorem stage_inter_swap_stage :
    E.stage (negAngles P.num) ∩ E.swap.stage (negAngles P.num) =
      E.stageSurface (negAngles P.num) := by
  ext y
  by_cases hr : y ∈ range E.hat
  swap
  · have hr' : y ∉ range E.swap.hat := fun ⟨x, hx⟩ => hr ⟨_, hx⟩
    rw [mem_inter_iff, E.mem_stage_iff_of_notMem_range hr, E.swap.mem_stage_iff_of_notMem_range hr',
      E.mem_stageSurface_iff_of_notMem_range hr]
    rfl
  obtain ⟨⟨z, θ⟩, rfl⟩ := hr
  rw [mem_inter_iff, E.hat_mem_stage _ subset_rfl, E.hat_mem_swap_stage, E.hat_mem_stageSurface]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    have h0 : ((θ : ℂ) ^ P.num).im = 0 := le_antisymm h1 h2
    rcases le_total 1 ‖z‖ with hz | hz
    exacts [.inl ⟨hz, h0⟩, .inr (.inr ⟨hz, h1, h0⟩)]
  · rintro (⟨-, h0⟩ | ⟨-, h⟩ | ⟨-, -, h0⟩)
    · exact ⟨⟨h0.le, .inr h0.le⟩, h0.ge⟩
    · exact absurd h.1 h.2
    · exact ⟨⟨h0.le, .inr h0.le⟩, h0.ge⟩

end SolidParam

end CyclicSurgery.TubedPosition

end
