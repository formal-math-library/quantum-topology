/-
A small embedded ball of space straightened by a diffeomorphism.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.DGGPR.Proofs.Spanning.Finger.Straight
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# A small embedded ball straightened

A positively oriented embedding of a ball of space into an open ball is, about the centre, a
homothety followed by a diffeomorphism of space supported in the open ball.

## Main results

* `DGGPR.Spanning.exists_straighten_ball`.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set Metric
open Knot (coords3)
open Skein (ofCoords3)

noncomputable section

namespace DGGPR.Spanning

/-- The radial map onto a ball is a multiple of the one onto the unit ball. -/
theorem univBall_zero_eq {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 3)) :
    OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r x =
      r • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) := by
  simp [OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall, hr]

/-- The coordinates of a point are at most its norm. -/
theorem norm_coords3_le (v : EuclideanSpace ℝ (Fin 3)) : ‖coords3 v‖ ≤ ‖v‖ := by
  simp only [Knot.coords3_apply, Prod.norm_def, max_le_iff]
  exact ⟨PiLp.norm_apply_le v 0, PiLp.norm_apply_le v 1, PiLp.norm_apply_le v 2⟩

/-- Near the centre a point is in the image of the closed unit ball of the radial map. -/
theorem exists_univBall_eq {r : ℝ} (hr : 0 < r) {w : ℝ × ℝ × ℝ} (hw : ‖w‖ < r / 4) :
    ∃ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      coords3 (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r v) = w := by
  set x := ofCoords3 w with hx
  have hxw : coords3 x = w := Skein.coords3_ofCoords3 w
  have h3 : ∀ i, |x i| < r / 4 := fun i => by
    simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff] at hw
    rw [← hxw] at hw
    simp only [Knot.coords3_apply] at hw
    fin_cases i
    exacts [hw.1, hw.2.1, hw.2.2]
  have hsq : ‖x‖ ^ 2 ≤ 3 * (r / 4) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h : ∀ i, ‖x i‖ ^ 2 ≤ (r / 4) ^ 2 := fun i =>
      pow_le_pow_left₀ (norm_nonneg _) (h3 i).le 2
    linarith [h 0, h 1, h 2]
  set b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r with hb
  have hxr : x ∈ b.target := by
    rw [hb, OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 3)) hr,
      mem_ball_zero_iff]
    nlinarith [norm_nonneg x]
  refine ⟨b.symm x, mem_closedBall_zero_iff.2 ?_, by rw [b.right_inv hxr, hxw]⟩
  have e : ‖x‖ = r * ((√(1 + ‖b.symm x‖ ^ 2))⁻¹ * ‖b.symm x‖) := by
    conv_lhs => rw [← b.right_inv hxr, univBall_zero_eq hr, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  have hsqrt : 0 < √(1 + ‖b.symm x‖ ^ 2) := by positivity
  have e2 : ‖x‖ ^ 2 * (1 + ‖b.symm x‖ ^ 2) = r ^ 2 * ‖b.symm x‖ ^ 2 := by
    conv_lhs => rw [e]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  by_contra! hlt
  nlinarith [mul_le_mul_of_nonneg_right hsq
    (by positivity : (0 : ℝ) ≤ 1 + ‖b.symm x‖ ^ 2), mul_pos hr hr,
    one_lt_pow₀ hlt two_ne_zero]

/-- A radial map carried into space by an embedding of a ball. -/
theorem isLocalDiffeomorph_ball {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {c₀ : ℝ × ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hΦ : ContDiff ℝ ∞ Φ) (hinj : InjOn Φ (ball c₀ r))
    (hdet : ∀ x ∈ ball c₀ r, 0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
      (fderiv ℝ Φ x (0, 0, 1))) :
    let i := fun v : EuclideanSpace ℝ (Fin 3) => Φ (c₀ + coords3
      (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r v))
    IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ i ∧ Function.Injective i ∧
      (Manifold.Orientation.euclidean 3).Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) i ∧
      ∀ v, c₀ + coords3 (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r v) ∈
        ball c₀ r := by
  intro i
  set b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r with hb
  have hsrc : ∀ v, v ∈ b.source := fun v => by
    simp [hb, OpenPartialHomeomorph.univBall_source]
  have hmem : ∀ v, c₀ + coords3 (b v) ∈ ball c₀ r := fun v => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    refine (norm_coords3_le _).trans_lt (mem_ball_zero_iff.1 ?_)
    rw [← OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 3)) hr]
    exact b.map_source (hsrc v)
  have hbs : ContDiff ℝ ∞ b := OpenPartialHomeomorph.contDiff_univBall
  have hj : ∀ v, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) i v := fun v => by
    have hd : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        b v :=
      Manifold.Orientation.preservesAt_ofModel_of_det_pos _
        (DGGPR.Finger.det_fderiv_univBall_pos hr v)
    have htr : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (fun p => c₀ + p)
        (coords3 (b v)) := by
      refine preservesAt_space_of_det3_pos ?_
      rw [fderiv_const_add, fderiv_fun_id]
      simp [det3]
    exact Manifold.Orientation.PreservesAt.comp (preservesAt_space_of_det3_pos (hdet _ (hmem v)))
      (Manifold.Orientation.PreservesAt.comp htr
        (Manifold.Orientation.PreservesAt.comp
          (Manifold.Orientation.preserves_iff_forall_preservesAt.1 CGP.UnitBall.preserves_coords3
            (b v)) hd
          coords3.differentiableAt.mdifferentiableAt
          ((hbs.differentiable (by simp) v).mdifferentiableAt))
        ((by fun_prop : Differentiable ℝ fun p : ℝ × ℝ × ℝ => c₀ + p) _).mdifferentiableAt
        ((coords3.differentiable.comp (hbs.differentiable (by simp))) v).mdifferentiableAt)
      (hΦ.differentiable (by simp) _).mdifferentiableAt
      (((coords3.differentiable.comp (hbs.differentiable (by simp))).const_add c₀) v
        ).mdifferentiableAt
  refine ⟨fun v => ?_, fun v w e => ?_, Manifold.Orientation.preserves_iff_forall_preservesAt.2 hj,
    hmem⟩
  · obtain ⟨A, hA, -⟩ := hj v
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun z =>
        (hΦ.comp (contDiff_const.add (coords3.contDiff.comp hbs))).contMDiff.contMDiffAt) ?_
    rw [show ⇑(mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) i v) = A from funext fun u => (hA u).symm]
    exact A.bijective
  · have h := add_left_cancel (hinj (hmem v) (hmem w) e)
    exact b.injOn (hsrc v) (hsrc w) (Knot.coords3_injective h)

/-- **An embedded ball straightened.** -/
theorem exists_straighten_ball {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {c₀ : ℝ × ℝ × ℝ} {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hΦ : ContDiff ℝ ∞ Φ) (hinj : InjOn Φ (ball c₀ r))
    (hdet : ∀ x ∈ ball c₀ r, 0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
      (fderiv ℝ Φ x (0, 0, 1)))
    (hmaps : MapsTo Φ (ball c₀ r) (ball (Φ c₀) ρ)) :
    ∃ (g : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (K : Set (ℝ × ℝ × ℝ)),
      IsCompact K ∧ K ⊆ ball (Φ c₀) ρ ∧ (∀ x ∉ K, g x = x) ∧
      (∀ o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ), o.Preserves o g) ∧
      ∀ p : ℝ × ℝ × ℝ, ‖p - c₀‖ < r / 4 → g (Φ p) = Φ c₀ + (ρ / r) • (p - c₀) := by
  obtain ⟨hl, hi, ho, hm⟩ := isLocalDiffeomorph_ball hr hΦ hinj hdet
  obtain ⟨hl', hi', ho', hm'⟩ := isLocalDiffeomorph_ball (Φ := id) (c₀ := Φ c₀) hρ contDiff_id
    (injOn_id _) (fun x _ => by rw [fderiv_id]; simp [det3])
  obtain ⟨g, hgo, ⟨K, hK, hKW, hfix⟩, heq⟩ :=
    Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      isOpen_ball (convex_ball (Φ c₀) ρ).isPreconnected
      (fun x _ => BoundarylessManifold.isInteriorPoint)
      hl hi ho (fun v => hmaps (hm v)) hl' hi' ho' hm'
  refine ⟨g, K, hK, hKW, hfix, hgo, fun p hp => ?_⟩
  obtain ⟨v, hv, hvp⟩ := exists_univBall_eq hr hp
  have h := heq v hv
  simp only [hvp, add_sub_cancel, id_eq] at h
  rw [h]
  congr 1
  rw [← hvp, univBall_zero_eq hr, univBall_zero_eq hρ, map_smul, map_smul coords3 r, smul_smul,
    div_mul_cancel₀ ρ hr.ne']

end DGGPR.Spanning

end
