/-
Lifts of open discs over closed discs, and squeezes of rescaled thickenings.
-/
import Canon.Lemmas.DiscEmbedding.Dual.DualPosition
import Canon.Lemmas.DiscEmbedding.Dual.SheetLift
import Canon.Lemmas.DiscEmbedding.FibreReparam
import Canon.Lemmas.DiscEmbedding.Tower.FirstStageSheets

/-!
# Both ends of disc embedding over a covering

A lift of the open disc of a disc to a covering extends over the closed disc.  A rescaled
thickening squeezed in the fibres is, over the circle, the original thickening composed with one
squeeze of the plane that keeps the centre and the axis.

## Main results

* `DiscEmbedding.exists_closedDisc_lift`: lifts of open discs extend.
* `DiscEmbedding.exists_fibreSqueeze`: the squeeze over the original thickening.
-/

open Set Metric Function OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] {p : E → M}

/-- The lift of an open disc through a covering extends over the closed disc. -/
theorem exists_closedDisc_lift (hp : IsCoveringMap p) {f : Plane → M}
    (hf : ContinuousOn f (closedBall 0 1)) {fl : Plane → E} (hfl : Continuous fl)
    (h : ∀ x, p (fl x) = f (univUnitBall x)) :
    ∃ fc : Plane → E, ContinuousOn fc (closedBall 0 1) ∧
      (∀ x ∈ closedBall (0 : Plane) 1, p (fc x) = f x) ∧ ∀ x, fc (univUnitBall x) = fl x := by
  obtain ⟨ρ, hρ, hρs, hρe⟩ := exists_retraction_closedBall
  have hu : ∀ y : Plane, univUnitBall y ∈ closedBall (0 : Plane) 1 := fun y =>
    ball_subset_closedBall (univUnitBall.map_source (mem_univ y))
  obtain ⟨fc, hfc, hpfc, h0⟩ := exists_continuousOn_lift_of_isCoveringMap hp isOpen_univ
    convex_univ (hf.comp_continuous hρ hρs).continuousOn (mem_univ (univUnitBall (0 : Plane)))
    (e₀ := fl 0) (by
      rw [h, comp_apply, hρe _ (hu 0)])
  refine ⟨fc, hfc.mono (subset_univ _), fun x hx => ?_, fun x => ?_⟩
  · rw [hpfc x (mem_univ x), comp_apply, hρe x hx]
  · refine congrFun (hp.eq_of_comp_eq (g₁ := fc ∘ univUnitBall)
      ((continuousOn_univ.1 hfc).comp (contDiff_univUnitBall (n := ⊤)).continuous) hfl
      (funext fun y => ?_) 0 h0) x
    show p (fc _) = p (fl y)
    rw [hpfc _ (mem_univ _), h, comp_apply,
      hρe _ (hu y)]

omit [TopologicalSpace M] in
/-- **One squeeze**: a rescaled thickening squeezed in the fibres is, over the circle, the
original thickening composed with an injection of the plane that keeps the centre and the axis. -/
theorem exists_fibreSqueeze {F F' : Plane × Plane → M} (h : IsRescaledNearRim F F') {c : ℝ}
    (hc : 0 < c) :
    ∃ r : Plane → Plane, Continuous r ∧ Injective r ∧ r 0 = 0 ∧ (∀ v, r v 1 = 0 ↔ v 1 = 0) ∧
      ∀ x v, ‖x‖ = 1 → F' (x, c • univUnitBall v) = F (x, r v) := by
  obtain ⟨δ, σ, hδ, hσ, hi, hr, hF⟩ := h
  refine ⟨fun v => σ (c • univUnitBall v),
    hσ.continuous.comp ((contDiff_univUnitBall (n := ⊤)).continuous.const_smul c),
    (injective_of_rayPreserving (hσ.differentiable (by simp)) hi hr).comp
      ((smul_right_injective _ hc.ne').comp fun v w hvw =>
        univUnitBall.injOn (mem_univ v) (mem_univ w) hvw), ?_, fun v => ?_,
    fun x v hx => hF x (by linarith) hx.le _⟩
  · obtain ⟨a, -, ha⟩ := hr (c • univUnitBall 0)
    dsimp only
    rw [ha]
    simp
  · obtain ⟨a, ha, hav⟩ := hr (c • univUnitBall v)
    have hs : (0 : ℝ) < (√(1 + ‖v‖ ^ 2))⁻¹ := by positivity
    dsimp only
    rw [hav]
    simp [univUnitBall_apply, hc.ne', hs.ne', ha.ne']

end DiscEmbedding

end
