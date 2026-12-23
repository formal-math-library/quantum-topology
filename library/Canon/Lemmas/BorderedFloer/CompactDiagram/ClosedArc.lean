/-
The arcs of a compact diagram as curves on the circle.
-/
import Canon.Lemmas.BorderedFloer.CompactDiagram.RadialCollar
import Canon.Lemmas.BorderedFloer.Gluing.RayArc
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel

/-!
# Arcs on the circle

An arc from boundary to boundary, parametrised by the circle that is cut open at the parameter one.
It is smooth away from that parameter, with the tangent lines of the arc.

## Main definitions

* `BorderedFloer.CompactBorderedDiagram.loop`: the arcs on the circle.

## Main results

* `BorderedFloer.CompactBorderedDiagram.contMDiffAt_loop`: smoothness and the tangent lines.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace BorderedFloer

open Gluing (circleAngle exp_circleAngle circleAngle_mem circleAngle_exp continuousAt_circleAngle)

/-- The angle is a local diffeomorphism away from the cut. -/
theorem isLocalDiffeomorphAt_circleAngle {u : Circle} (hu : u ≠ 1) :
    IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ circleAngle u := by
  have hmem := circleAngle_mem u
  have hlt : circleAngle u < 2 * π := lt_of_le_of_ne hmem.2 fun h => hu (by
    rw [← exp_circleAngle u, h, Circle.exp_two_pi])
  have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (circleAngle ∘ Circle.exp) (circleAngle u) := by
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph (circleAngle u)) ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hmem.1, hlt⟩] with a ha
    exact (circleAngle_exp ha).symm
  have h' := IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorph_circleExp (circleAngle u)) h
  rwa [exp_circleAngle] at h'

namespace CompactBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (D : CompactBorderedDiagram Z)

/-- The arc `i` on the circle, with its end at the parameter one. -/
def loop (i : Fin (2 * k)) (u : Circle) : D.Surface :=
  D.arc i (circleAngle u / (2 * π))

/-- The parameter of the arc lies in `(0, 1]`. -/
theorem loopTime_mem (u : Circle) : circleAngle u / (2 * π) ∈ Ioc (0 : ℝ) 1 := by
  have h := circleAngle_mem u
  exact ⟨div_pos h.1 Real.two_pi_pos, (div_le_one Real.two_pi_pos).2 h.2⟩

/-- The parameter of the arc is one exactly at the cut. -/
theorem loopTime_eq_one_iff {u : Circle} : circleAngle u / (2 * π) = 1 ↔ u = 1 := by
  rw [div_eq_one_iff_eq Real.two_pi_pos.ne']
  constructor
  · intro h
    rw [← exp_circleAngle u, h, Circle.exp_two_pi]
  · rintro rfl
    simp only [circleAngle, Circle.coe_one, Complex.arg_neg_one]
    ring

/-- The arc on the circle meets the boundary at the parameter one. -/
theorem isBoundaryPoint_loop {i : Fin (2 * k)} {u : Circle} :
    (𝓡∂ 2).IsBoundaryPoint (D.loop i u) ↔ u = 1 := by
  have h := loopTime_mem u
  rw [loop, ((D.arc_spec.1 i).2.2.1 _ (Ioc_subset_Icc_self h)).2, loopTime_eq_one_iff,
    or_iff_right h.1.ne']

/-- Away from the cut the arc runs in the interior. -/
theorem isInteriorPoint_loop {i : Fin (2 * k)} {u : Circle} (hu : u ≠ 1) :
    (𝓡∂ 2).IsInteriorPoint (D.loop i u) :=
  ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 (D.isBoundaryPoint_loop.not.2 hu)

/-- The arc on the circle runs on the arc. -/
theorem loop_mem_arcSet (i : Fin (2 * k)) (u : Circle) : D.loop i u ∈ D.arcSet i :=
  mem_image_of_mem _ (Ioc_subset_Icc_self (loopTime_mem u))

/-- The arc on the circle is simple. -/
theorem injective_loop (i : Fin (2 * k)) : Injective (D.loop i) := fun u v h => by
  have h1 := (D.arc_spec.1 i).2.1 (Ioc_subset_Icc_self (loopTime_mem u))
    (Ioc_subset_Icc_self (loopTime_mem v)) h
  rw [div_left_inj' Real.two_pi_pos.ne'] at h1
  rw [← exp_circleAngle u, h1, exp_circleAngle]

/-- The points of the arc on the circle that are not on the boundary. -/
theorem mem_range_loop {i : Fin (2 * k)} {x : D.Surface} (hx : (𝓡∂ 2).IsInteriorPoint x) :
    x ∈ range (D.loop i) ↔ x ∈ D.arcSet i := by
  constructor
  · rintro ⟨u, rfl⟩
    exact D.loop_mem_arcSet i u
  · rintro ⟨t, ht, rfl⟩
    have h := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx
    rw [((D.arc_spec.1 i).2.2.1 t ht).2, not_or] at h
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm h.1), lt_of_le_of_ne ht.2 h.2⟩
    refine ⟨Circle.exp (2 * π * t), ?_⟩
    rw [loop, circleAngle_exp ⟨mul_pos Real.two_pi_pos ht'.1, ?_⟩,
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    exact mul_lt_of_lt_one_right Real.two_pi_pos ht'.2

/-- The arc on the circle is smooth away from the parameter one, and its tangent lines are those of
the arc. -/
theorem contMDiffAt_loop (i : Fin (2 * k)) {u : Circle} (hu : u ≠ 1) :
    ContMDiffAt (𝓡 1) (𝓡∂ 2) ∞ (D.loop i) u ∧
      LinearMap.range (mfderiv (𝓡 1) (𝓡∂ 2) (D.loop i) u :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap =
        LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.arc i) (Icc 0 1)
          (circleAngle u / (2 * π)) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap := by
  have h := loopTime_mem u
  have h1 : circleAngle u / (2 * π) < 1 := lt_of_le_of_ne h.2 (loopTime_eq_one_iff.not.2 hu)
  have hn : Icc (0 : ℝ) 1 ∈ 𝓝 (circleAngle u / (2 * π)) := Icc_mem_nhds h.1 h1
  have hg := (D.arc_spec.1 i).1.contMDiffAt hn
  let m : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π)⁻¹ (inv_ne_zero
    Real.two_pi_pos.ne'))
  have hm : (fun u => circleAngle u / (2 * π)) = m ∘ circleAngle :=
    funext fun u => div_eq_inv_mul _ _
  have hτ : IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun u => circleAngle u / (2 * π)) u := by
    rw [hm]
    exact IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_circleAngle hu)
      (m.toDiffeomorph.isLocalDiffeomorph _)
  refine ⟨hg.comp u hτ.contMDiffAt, ?_⟩
  rw [mfderivWithin_of_mem_nhds hn]
  let P : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 1) (𝓡∂ 2) (D.loop i) u
  let Q : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.arc i) (circleAngle u / (2 * π))
  let T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun u => circleAngle u / (2 * π)) u
  have hT : Surjective T := (hτ.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hPQ : P = Q.comp T := mfderiv_comp u (hg.mdifferentiableAt (by simp))
    (hτ.contMDiffAt.mdifferentiableAt (by simp))
  show LinearMap.range P.toLinearMap = LinearMap.range Q.toLinearMap
  rw [hPQ]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hT)

end CompactBorderedDiagram

end BorderedFloer
