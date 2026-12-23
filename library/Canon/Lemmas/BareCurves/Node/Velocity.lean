/-
The velocity of the curves that branch off at a node.
-/
import Canon.Lemmas.BareCurves.Linear.Velocity
import Canon.Lemmas.BareCurves.Node.Gluing
import Canon.Lemmas.Bordism.PlanarCollar

/-!
# The velocity of the smoothings of a node

The curves with a band, or with a hole, at a node of a holomorphic curve begin to move by a field
along this curve, which has poles at the node.  If their time stands still at first, the field
solves the linearised equation off the node, up to tangent vectors.

## Main definition

* `BareCurves.IsNodeField`: these fields.

## Main results

* `BareCurves.Band.isNodeField`: **a band**.
* `BareCurves.Hole.isNodeField`: **a hole**.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {u : BareMap (range i)} {J' : ℝ → EndoField E X}
  {t₀ : ℝ}

/-- The surfaces of a motion are curves. -/
theorem IsMotion.eventually_isCurveNear {w : ℝ → u.carrier → X} (hw : IsMotion J' t₀ u w) :
    ∀ᶠ t in 𝓝 t₀, ∀ p, IsCurveNear (J' t) i (w t) p := by
  filter_upwards [hw.2.2] with t ⟨v, hv, e, he⟩ p
  exact ⟨v, e, hv, .of_forall fun q => congrFun he q, e.mdifferentiable (by simp) p,
    (e.mfderivToContinuousLinearEquiv (by simp) p).bijective,
    fun hp => (Set.ext_iff.1 (e.isLocalDiffeomorph.preimage_boundary (by simp)) p).2 hp⟩

/-- The points off the centre of a disc are not near it. -/
private theorem eventually_forall_ne {S : Type*} {α : ℂ → S} {D : Set ℂ} (hα : InjOn α D)
    {g : ℂ → ℝ} {x : S} (hg : ∀ a ∈ D, α a = x → 0 < g a) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ D, g a ≤ r → x ≠ α a := by
  by_cases h : ∃ a ∈ D, α a = x
  · obtain ⟨a, ha, hax⟩ := h
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (hg a ha hax))] with r hr b hb hbr hbx
    exact (hbr.trans_lt hr).ne (congrArg g (hα hb ha (hbx.symm.trans hax.symm)))
  · exact .of_forall fun r a ha _ hax => h ⟨a, ha, hax.symm⟩

/-- Off the node the paths of a band are curves. -/
theorem Band.eventually_isCurveNear (B : Band J' i t₀ u)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) {p : u.carrier}
    (hp : p ≠ B.left 0) (hp' : p ≠ B.right 0) :
    ∀ᶠ r in 𝓝[>] 0, IsCurveNear (J' (B.time r)) i (B.path r) p := by
  have := u.borderedRiemannSurface.toT2Space
  have hρ := B.radius_pos
  have h1 {α : ℂ → u.carrier} (hα : IsEdgeDisc B.radius α) (h : p ≠ α 0) :=
    eventually_forall_ne hα.injOn (g := fun a => B.radius * ‖a‖) (x := p) fun a _ ha =>
      mul_pos hρ (norm_pos_iff.2 fun h0 => h (by rw [← ha, h0]))
  filter_upwards [hB, h1 B.isEdgeDisc_left hp, h1 B.isEdgeDisc_right hp',
    Ioo_mem_nhdsGT (show 0 < B.radius ^ 2 by positivity)] with r hv h2 h3 hr
  have h4 : p ∈ offDiscs B.radius r B.left B.right := fun a ha har => ⟨h2 a ha har, h3 a ha har⟩
  have h5 := (isOpen_offDiscs hρ B.isEdgeDisc_left B.isEdgeDisc_right hr.2).mem_nhds h4
  exact ⟨B.curve r, B.map r, hv, mem_of_superset h5 fun q hq => B.curve_map r hr q hq,
    ((B.contMDiffOn_map r hr).contMDiffAt h5).mdifferentiableAt (by simp),
    (B.preservesAt_map r hr p h4).bijective_mfderiv, (B.map_mem_boundary_iff r hr p h4).2⟩

/-- Off the node the paths of a hole are curves. -/
theorem Hole.eventually_isCurveNear (B : Hole J' i t₀ u)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) {p : u.carrier}
    (hp : p ≠ B.disc 0) : ∀ᶠ r in 𝓝[>] 0, IsCurveNear (J' (B.time r)) i (B.path r) p := by
  have := u.borderedRiemannSurface.toT2Space
  have hρ := B.radius_pos
  have hinj : InjOn B.disc (ball 0 B.radius) :=
    injOn_iff_injective.2 B.isOpenEmbedding_disc.injective
  filter_upwards [hB, eventually_forall_ne hinj (g := fun a => ‖a‖ ^ 2) (x := p) fun a _ ha =>
    pow_pos (norm_pos_iff.2 fun h0 => hp (by rw [← ha, h0])) 2,
    Ioo_mem_nhdsGT (show 0 < B.radius ^ 2 by positivity)] with r hv h2 hr
  have h3 : {a : ℂ | ‖a‖ ^ 2 ≤ r} ⊆ ball 0 B.radius := fun a ha =>
    mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 hρ.le (lt_of_le_of_lt ha hr.2))
  have h4 : p ∉ B.disc '' {a | ‖a‖ ^ 2 ≤ r} := fun ⟨a, ha, hap⟩ => h2 a (h3 ha) ha hap.symm
  have h5 : IsClosed (B.disc '' {a | ‖a‖ ^ 2 ≤ r}) :=
    (((isCompact_closedBall (0 : ℂ) B.radius).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const)
        (h3.trans ball_subset_closedBall)).image_of_continuousOn
          (B.contMDiffOn_disc.continuousOn.mono h3)).isClosed
  have h6 : (B.disc '' {a | ‖a‖ ^ 2 < r})ᶜ ∈ 𝓝 p := mem_of_superset (h5.isOpen_compl.mem_nhds h4)
    (compl_subset_compl.2 (image_mono fun a (ha : ‖a‖ ^ 2 < r) => ha.le))
  exact ⟨B.curve r, B.map r, hv, mem_of_superset h6 fun q hq => B.curve_map r hr q hq,
    ((B.contMDiffOn_map r hr).contMDiffAt h6).mdifferentiableAt (by simp),
    (B.preservesAt_map r hr p h4).bijective_mfderiv, fun h =>
      (B.map_mem_boundary_iff r hr p (mem_of_mem_nhds h6)).2 (.inl h)⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The field `n` along the curve `u` is smooth off the points `P` and tangent to the threefold at
the boundary, and solves the linearised equation up to tangent vectors of `u`. -/
def IsNodeField {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (J : EndoField E X) (i : M → X) (u : S → X) (P : Set S) (n : S → E) : Prop :=
  (∀ p ∉ P, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨u q, n q⟩ : TangentBundle 𝓘(ℝ, E) X)) p) ∧
  (∀ p ∈ (𝓡∂ 2).boundary S, p ∉ P → ∃ m, i m = u p ∧ ∃ v, n p = threefoldDeriv i m v) ∧
  ∀ p ∉ P, ∀ v, linearisedEquation J u n p v ∈ range (curveDeriv (E := E) u p)

section Nodes

variable [FiniteDimensional ℝ E] (hJ : IsSmoothFamily J' t₀)
  (hu : IsBorderedCurve (J' t₀) i u.toFun)
include hJ hu

/-- The velocity of curves whose time stands still. -/
private theorem isNodeField_of_eventually {w : ℝ → u.carrier → X} (hw : w 0 = u.toFun) {τ : ℝ → ℝ}
    (hτ : τ 0 = t₀) {ρ : ℝ} (hρ : 0 < ρ) (hτρ : ContDiffOn ℝ ∞ τ (ball 0 (ρ ^ 2)))
    (hτ' : deriv τ 0 = 0) {P : Set u.carrier} (hP : ∀ p ∉ P, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2))
      𝓘(ℝ, E) ∞ (fun q : ℝ × u.carrier => w q.1 q.2) (0, p) ∧
        ∀ᶠ r in 𝓝[>] 0, IsCurveNear (J' (τ r)) i (w r) p) :
    IsNodeField (J' t₀) i u.toFun P fun p => velocity E (fun r => w r p) 0 := by
  have h := ((hτρ.contDiffAt (ball_mem_nhds 0 (by positivity))).differentiableAt
    (by simp)).hasDerivAt
  subst hτ
  rw [← hw] at hu ⊢
  have h1 (p) (hp : p ∉ P) := hu.velocity_mem_range hJ h (hP p hp).1 (hP p hp).2
  refine ⟨fun p hp => contMDiffAt_velocity (hP p hp).1, fun p hp hpP => ?_, fun p hp v => ?_⟩
  · obtain ⟨m, hm⟩ := hu.mapsTo hp
    exact ⟨m, hm, (h1 p hpP).1 hp m hm⟩
  · simpa [hτ'] using (h1 p hp).2 v

/-- **The velocity of the curves with a band.** If their time stands still, it solves the linearised
equation off the node. -/
theorem Band.isNodeField (B : Band J' i t₀ u)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r))
    (ht : deriv B.time 0 = 0) : IsNodeField (J' t₀) i u.toFun {B.left 0, B.right 0} fun p =>
      velocity E (fun r => B.path r p) 0 := by
  refine isNodeField_of_eventually hJ hu B.path_zero B.time_zero B.radius_pos B.contDiffOn_time ht
    fun p hp => ?_
  have hp' : p ≠ B.left 0 ∧ p ≠ B.right 0 := by simpa using hp
  exact ⟨B.contMDiffAt_path p hp'.1 hp'.2, B.eventually_isCurveNear hB hp'.1 hp'.2⟩

/-- **The velocity of the curves with a hole.** If their time stands still, it solves the linearised
equation off the node. -/
theorem Hole.isNodeField (B : Hole J' i t₀ u)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r))
    (ht : deriv B.time 0 = 0) : IsNodeField (J' t₀) i u.toFun {B.disc 0} fun p =>
      velocity E (fun r => B.path r p) 0 :=
  isNodeField_of_eventually hJ hu B.path_zero B.time_zero B.radius_pos B.contDiffOn_time ht
    fun p hp => ⟨B.contMDiffAt_path p hp, B.eventually_isCurveNear hB hp⟩

end Nodes

end BareCurves
