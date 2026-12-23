/-
The inner ball of a cobordism of linked balls under diffeomorphisms of the outer one.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.NestedBalls

/-!
# Inner balls and their spheres

A diffeomorphism of the outer ball that fixes its sphere and carries the inner sphere of one
cobordism of linked balls to that of another, point by point, carries the inner ball to the inner
ball.  In coordinates in which
the second inner ball is that of half the radius, a point of the image farthest out lies on the
sphere, because inside the image there are always points farther out.

## Main results

* `AdditionalLemmas.LinkedBalls.image_interior_eq`: the interior of the inner ball.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold FoamCat FloerLinks.Ball

noncomputable section

namespace AdditionalLemmas.LinkedBalls

variable {X Y : BallLink} {framed : Bool}

/-- Near a point of the ball that is neither its centre nor on its sphere there are points farther
out. -/
theorem exists_norm_lt (P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space) {U : Set Y.space} (hU : IsOpen U)
    {y : Y.space} (hy : y ∈ U) (h0 : 0 < ‖UnitBall.val (P.symm y)‖)
    (h1 : ‖UnitBall.val (P.symm y)‖ < 1) :
    ∃ z ∈ U, ‖UnitBall.val (P.symm y)‖ < ‖UnitBall.val (P.symm z)‖ := by
  set a := UnitBall.val (P.symm y) with ha
  have hy1 : P (UnitBall.retract ((1 : ℝ) • a)) = y := by
    rw [one_smul, ← P.apply_symm_apply y]
    exact congrArg P (UnitBall.val_injective (UnitBall.coe_retract h1.le))
  have hr : ContinuousAt UnitBall.retract ((1 : ℝ) • a) :=
    UnitBall.contMDiffOn_retract.continuousOn.continuousAt
      (Metric.closedBall_mem_nhds_of_mem (by simpa using h1))
  have hc : ContinuousAt (fun s : ℝ => P (UnitBall.retract (s • a))) 1 :=
    P.continuous.continuousAt.comp (hr.comp (f := fun s : ℝ => s • a) (by fun_prop))
  have h2 : ∀ᶠ s in 𝓝[>] (1 : ℝ), P (UnitBall.retract (s • a)) ∈ U ∧ s * ‖a‖ < 1 :=
    nhdsWithin_le_nhds ((hc.eventually_mem (hU.mem_nhds (mem_of_eq_of_mem hy1 hy))).and
      (((continuous_id.mul continuous_const).tendsto 1).eventually_lt_const (by simpa using h1)))
  obtain ⟨s, ⟨hs, hs1⟩, hs2⟩ := (h2.and self_mem_nhdsWithin).exists
  have hn : ‖s • a‖ = s * ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [show (1 : ℝ) < s from hs2])]
  refine ⟨_, hs, ?_⟩
  rw [P.symm_apply_apply, show UnitBall.val _ = s • a from UnitBall.coe_retract (hn ▸ hs1.le), hn]
  exact lt_mul_of_one_lt_left h0 hs2

/-- A diffeomorphism of the outer ball that fixes its sphere and carries one inner sphere to another
carries no point out of the inner ball. -/
theorem image_interior_subset {f g : BallCobordism X Y framed}
    (T : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space)
    (ho : ∀ y ∈ (𝓡∂ 4).boundary Y.space, T y = y)
    (he : ∀ x ∈ (𝓡∂ 4).boundary X.space, T (f.embedding x) = g.embedding x) :
    T '' (f.embedding '' (𝓡∂ 4).interior X.space) ⊆ g.embedding '' (𝓡∂ 4).interior X.space := by
  obtain ⟨P, Q, -, -, hP⟩ := exists_nested_diffeomorph g
  obtain ⟨P', _, -, -, hP'⟩ := exists_nested_diffeomorph f
  have hn := nested_norms hP
  have hc : ∀ R : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space,
      Continuous fun y => ‖UnitBall.val (R.symm y)‖ := fun R =>
    (UnitBall.contMDiff_val.continuous.comp R.symm.continuous).norm
  let r : X.space → ℝ := fun x => ‖UnitBall.val (P.symm (T (f.embedding x)))‖
  have hopen : IsOpen (T '' (f.embedding '' (𝓡∂ 4).interior X.space)) := by
    refine T.toHomeomorph.isOpenMap _ ?_
    rw [show f.embedding '' (𝓡∂ 4).interior X.space = {y | ‖UnitBall.val (P'.symm y)‖ < 1 / 2} from
      ext fun y => not_iff_not.1 ((nested_norms hP' y).1.trans not_lt.symm)]
    exact isOpen_lt (hc P') continuous_const
  -- inside the image there are always points farther out
  have key : ∀ x ∈ (𝓡∂ 4).interior X.space, 1 / 2 ≤ r x → ∃ z, r x < r z := fun x hx h => by
    have hT : T (f.embedding x) ∉ (𝓡∂ 4).boundary Y.space := fun hb =>
      ((𝓡∂ 4).disjoint_interior_boundary (M := Y.space)).le_bot
        ⟨f.range_subset_interior' (mem_range_self x), T.injective (ho _ hb) ▸ hb⟩
    obtain ⟨_, ⟨_, ⟨z, -, rfl⟩, rfl⟩, hz⟩ := exists_norm_lt P hopen
      (mem_image_of_mem T (mem_image_of_mem _ hx)) (by linarith [show 1 / 2 ≤ r x from h])
      ((UnitBall.norm_val_le _).lt_of_ne fun e => hT ((hn _).2.2.2 e))
    exact ⟨z, hz⟩
  have : CompactSpace X.space := Q.toHomeomorph.compactSpace
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  by_contra hout
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩
    ((hc P).comp (T.continuous.comp f.contMDiff_embedding'.continuous)).continuousOn
  have hx' : 1 / 2 ≤ r x := (hn _).1.1 hout
  obtain ⟨z, hz⟩ := key x hx hx'
  have hzm : r z ≤ r m := hm (mem_univ z)
  rcases (𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint m with h | h
  · obtain ⟨w, hw⟩ := key m h (by linarith)
    exact hw.not_ge (hm (mem_univ w))
  · have : r m = 1 / 2 := (hn _).2.1.1 (he m h ▸ mem_image_of_mem _ h)
    linarith

/-- **The inner sphere determines the inner ball.**  A diffeomorphism of the outer ball that fixes
its sphere and carries one inner sphere to another, point by point, carries the ball inside the
first to the ball inside the second. -/
theorem image_interior_eq {f g : BallCobordism X Y framed} (T : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space)
    (ho : ∀ y ∈ (𝓡∂ 4).boundary Y.space, T y = y)
    (he : ∀ x ∈ (𝓡∂ 4).boundary X.space, T (f.embedding x) = g.embedding x) :
    T '' (f.embedding '' (𝓡∂ 4).interior X.space) = g.embedding '' (𝓡∂ 4).interior X.space :=
  (image_interior_subset T ho he).antisymm fun y hy => ⟨T.symm y,
    image_interior_subset T.symm
      (fun z hz => T.injective ((T.apply_symm_apply z).trans (ho z hz).symm))
      (fun x hx => T.injective ((T.apply_symm_apply _).trans (he x hx).symm))
      (mem_image_of_mem _ hy), T.apply_symm_apply y⟩

end AdditionalLemmas.LinkedBalls

end
