/-
Fields with poles at the nodes of holomorphic curves.
-/
import Canon.Lemmas.BareCurves.Neck.Turns
import Canon.Lemmas.BareCurves.Node.Velocity

/-!
# Solutions with poles at a node

The velocity of the curves with a band, or with a hole, at a node of a curve that moves solves the
linearised equation up to a multiple of the velocity of this curve, and it has simple poles at the
node.

## Main results

* `BareCurves.Band.exists_isPolar`: **a band**.
* `BareCurves.Hole.exists_isPolar`: **a hole**.
-/

open Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X}

section Chart

variable {J₀ : ℝ → EndoField E X} {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)}
  (h : IsFlatChart J₀ i φ U)
include h

/-- The coordinates of a moving point move with it and with the chart. -/
private theorem IsFlatChart.chartVector_velocity {y : ℝ → X}
    (hy : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ y 0) {x : X} (hx : y 0 = x) (hU : (0, x) ∈ U)
    {z z' : Fin 3 → ℂ} (hz : ∀ᶠ r in 𝓝 0, φ r (y r) = z + r • z') (c : ℝ) (v : E) :
    chartVector (φ 0) x (velocity E y 0 - c • v) =
      -deriv (fun r => φ r x) 0 - c • chartVector (φ 0) x v + z' := by
  subst hx
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ)
      (fun q : ℝ × X => φ q.1 q.2) (0, y 0) :=
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hU)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun r : ℝ => (r, y r)) 0 :=
    mdifferentiableAt_id.prodMk (hy.mdifferentiableAt (by simp))
  have h3 := mfderiv_comp (0 : ℝ) (g := fun q : ℝ × X => φ q.1 q.2) h1 h2
  have h4 : (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun r : ℝ => (r, y r)) 0 (1 : ℝ) : ℝ × E) =
      (1, velocity E y 0) :=
    (DFunLike.congr_fun (mdifferentiableAt_id.mfderiv_prod (hy.mdifferentiableAt (by simp)))
      (1 : ℝ)).trans (Prod.ext (DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, ℝ)) (x := (0 : ℝ)))
        (1 : ℝ)) rfl)
  have h5 := mfderiv_prod_eq_add_apply (v := ((1, velocity E y 0) : ℝ × E)) h1
  have h6 (f : ℝ → Fin 3 → ℂ) : deriv f 0 = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) f 0 (1 : ℝ) :) :=
    (DFunLike.congr_fun mfderiv_eq_fderiv (1 : ℝ)).symm
  have h7 : deriv (fun r => φ r (y 0)) 0 + chartVector (φ 0) (y 0) (velocity E y 0) = z' := by
    have h8 := ((hasDerivAt_id (0 : ℝ)).smul_const z').const_add z
    rw [one_smul] at h8
    rw [← (h8.congr_of_eventuallyEq hz).deriv, h6, h6]
    refine h5.symm.trans (Eq.trans ?_ (DFunLike.congr_fun h3 (1 : ℝ)).symm)
    rw [← h4]
    rfl
  rw [map_sub, map_smul, ← h7]
  abel

/-- The coordinates of tangent vectors, and the velocity of the coordinates, are smooth. -/
private theorem IsFlatChart.contDiffOn_regularPart [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type}
    [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {f : S → X} {v : S → E} {κ : ℂ → S} {Ω : Set ℂ}
    (hκ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ κ Ω) (hU : ∀ a ∈ Ω, (0, f (κ a)) ∈ U)
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞ fun q => (⟨f q, v q⟩ : TangentBundle 𝓘(ℝ, E) X))
    (c : ℝ) : ContDiffOn ℝ ∞ (fun a => -deriv (fun r => φ r (f (κ a))) 0 -
      c • chartVector (φ 0) (f (κ a)) (v (κ a))) Ω := by
  rw [← contMDiffOn_iff_contDiffOn]
  intro a ha
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun q : ℝ × X => φ q.1 q.2)
      (0, f (κ a)) := h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hU a ha))
  have h2 := hv.comp_contMDiffOn hκ a ha
  have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ (φ 0) (f (κ a)) :=
    ContMDiffAt.comp (f := fun x => ((0 : ℝ), x)) _ h1 (contMDiffAt_const.prodMk contMDiffAt_id)
  have h4 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun x => deriv (fun r => φ r x) 0)
      (f (κ a)) := by
    have h5 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun q : X × ℝ => φ q.2 q.1)
        (f (κ a), 0) := ContMDiffAt.comp (g := fun q : ℝ × X => φ q.1 q.2) (f := Prod.swap)
      (f (κ a), 0) h1 (contMDiffAt_snd.prodMk contMDiffAt_fst)
    have h6 : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ).tangent) ∞
        (fun x : X => (x, (⟨0, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))) (f (κ a)) :=
      contMDiffAt_id.prodMk contMDiffAt_const
    refine ((contMDiffAt_mfderiv_family (f := fun x r => φ r x)
      (v := (f (κ a), (⟨0, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))) h5).comp (f (κ a))
        h6).congr_of_eventuallyEq (.of_forall fun x => ?_)
    simp only [mfderiv_eq_fderiv]
    rfl
  have h5 : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun a => f (κ a)) Ω a :=
    (Bundle.contMDiff_proj _).contMDiffAt.comp_contMDiffWithinAt a h2
  have h6 : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (fun a => chartVector (E := E) (φ 0) (f (κ a)) (v (κ a))) Ω a :=
    (contMDiffAt_mfderiv (v := (⟨f (κ a), v (κ a)⟩ : TangentBundle 𝓘(ℝ, E) X))
      h3).comp_contMDiffWithinAt a h2
  exact (h4.comp_contMDiffWithinAt a h5).neg.sub ((contMDiffWithinAt_const (I' := 𝓘(ℝ, ℝ))
    (c := c)).smul h6)

end Chart

section Field

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)} {w : ℝ → u.carrier → X}
  (hJ : IsSmoothFamily J' t₀) (hu : IsBorderedCurve (J' t₀) i u.toFun)
  (hw : IsMotion J' t₀ u w)
include hJ hu hw

/-- The velocity of a path of curves, minus a multiple of the velocity of a motion. -/
private theorem field_mem_range {y : ℝ → u.carrier → X} (hy : y 0 = u.toFun) {τ : ℝ → ℝ}
    (hτ : τ 0 = t₀) {c : ℝ} (hτc : HasDerivAt τ c 0) {p : u.carrier}
    (hp : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × u.carrier => y q.1 q.2) (0, p))
    (h : ∀ᶠ r in 𝓝[>] 0, IsCurveNear (J' (τ r)) i (y r) p) {n : u.carrier → E}
    (hn : n = fun p => velocity E (fun r => y r p) 0 - c • velocity E (fun t => w t p) t₀) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u.toFun q, n q⟩ : TangentBundle 𝓘(ℝ, E) X)) p ∧
    (p ∈ (𝓡∂ 2).boundary u.carrier → ∃ m v, i m = u.toFun p ∧ n p = threefoldDeriv i m v) ∧
    ∀ a, linearisedEquation (J' t₀) u.toFun n p a ∈ range (curveDeriv (E := E) u.toFun p) := by
  subst hτ
  have h1 := contMDiffAt_velocity hp
  have h2 := contMDiffAt_velocity (hw.1 (τ 0, p))
  have h3 := (hy ▸ hu : IsBorderedCurve (J' (τ 0)) i (y 0)).velocity_mem_range hJ hτc hp h
  have h4 := (hw.2.1 ▸ hu : IsBorderedCurve (J' (id (τ 0))) i (w (τ 0))).velocity_mem_range hJ
    (hasDerivAt_id (τ 0)) (hw.1 (τ 0, p))
      (nhdsWithin_le_nhds (hw.eventually_isCurveNear.mono fun t ht => ht p))
  rw [hy] at h1 h3
  rw [hw.2.1] at h2 h4
  have h5 : n = (fun q => velocity E (fun r => y r q) 0) +
      (-c) • fun q => velocity E (fun t => w t q) (τ 0) := by
    rw [hn]
    exact funext fun q => (sub_eq_add_neg _ _).trans (congrArg (_ + ·) (neg_smul c _).symm)
  have h6 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞ (fun q => (⟨u.toFun q,
      ((-c) • fun q => velocity E (fun t => w t q) (τ 0)) q⟩ : TangentBundle 𝓘(ℝ, E) X)) p := by
    obtain ⟨h7, h8⟩ := contMDiffAt_field_iff.1 h2
    exact contMDiffAt_field_iff.2 ⟨h7, ((contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := -c)).smul
      h8).congr_of_eventuallyEq
      (.of_forall fun q => map_smul _ (-c) _)⟩
  refine ⟨?_, fun hp' => ?_, fun a => ?_⟩
  · rw [h5]
    obtain ⟨h7, h8⟩ := contMDiffAt_field_iff.1 h1
    exact contMDiffAt_field_iff.2 ⟨h7, (h8.add (contMDiffAt_field_iff.1 h6).2).congr_of_eventuallyEq
      (.of_forall fun q => map_add _ _ _)⟩
  · obtain ⟨m, hm⟩ := hu.mapsTo hp'
    obtain ⟨a, ha⟩ := h3.1 hp' m hm
    obtain ⟨b, hb⟩ := h4.1 hp' m hm
    refine ⟨m, a - c • b, hm, ?_⟩
    rw [hn, map_sub, map_smul, ← ha, ← hb]
  · obtain ⟨a', ha⟩ := h3.2 a
    obtain ⟨b', hb⟩ := h4.2 a
    refine ⟨a' - c • b', ?_⟩
    rw [linearisedEquation_apply] at ha hb ⊢
    rw [h5, variation_add (h1.of_le (by simp)) (h6.of_le (by simp)),
      variation_smul (h2.of_le (by simp)), map_sub, map_smul, ha, hb]
    simp only [id]
    module

/-- **A solution with poles at a node with a band**: the velocity of the curves with a band, minus
a multiple of the velocity of the curve `u`. -/
theorem Band.exists_isPolar (B : Band J' i t₀ u)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) :
    ∃ n h h', B.IsPolar n h h' ∧ h 0 2 - h' 0 2 = -deriv B.time 0 *
      chartVector (E := E) (B.chart 0) (u.toFun (B.left 0))
        (velocity E (fun t => w t (B.left 0)) t₀ -
          velocity E (fun t => w t (B.right 0)) t₀) 2 := by
  have hρ := B.radius_pos
  have hr : (0 : ℝ) ∈ ball 0 (B.radius ^ 2) := mem_ball_self (by positivity)
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, by rwa [norm_zero]⟩
  have hτ := ((B.contDiffOn_time.contDiffAt (isOpen_ball.mem_nhds hr)).differentiableAt
    (by simp)).hasDerivAt
  set c := deriv B.time 0
  let v (p : u.carrier) : E := velocity E (fun t => w t p) t₀
  have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞ fun q =>
      (⟨u.toFun q, v q⟩ : TangentBundle 𝓘(ℝ, E) X) := fun q =>
    hw.2.1 ▸ contMDiffAt_velocity (hw.1 (t₀, q))
  have hn {p : u.carrier} (hp : p ≠ B.left 0) (hp' : p ≠ B.right 0) :=
    field_mem_range hJ hu hw B.path_zero B.time_zero hτ (B.contMDiffAt_path p hp hp')
      (B.eventually_isCurveNear hB hp hp') rfl
  have hl {a : ℂ} (ha : a ∈ halfDisc B.radius) := B.path_left 0 hr a ha (by simp; positivity)
  have hl' {a : ℂ} (ha : a ∈ halfDisc B.radius) := B.path_right 0 hr a ha (by simp; positivity)
  rw [B.path_zero] at hl hl'
  have hε {a : ℂ} (ha : a ≠ 0) : ∀ᶠ r : ℝ in 𝓝 0, |r| ≤ B.radius * ‖a‖ :=
    (continuous_abs.tendsto' 0 0 abs_zero).eventually_le_const (by positivity)
  refine ⟨_, _, _, ⟨fun p hp hp' => (hn hp hp').1, fun p hpb hp hp' => (hn hp hp').2.1 hpb,
    fun p hp hp' => (hn hp hp').2.2, B.isFlatChart.contDiffOn_regularPart
      B.isEdgeDisc_left.contMDiffOn (fun a ha => (hl ha).1) hv c,
    B.isFlatChart.contDiffOn_regularPart B.isEdgeDisc_right.contMDiffOn (fun a ha => (hl' ha).1)
      hv c, fun a ha ha0 => ?_, fun a ha ha0 => ?_⟩, ?_⟩
  · have h1 : B.left a ≠ B.left 0 := fun h => ha0 (B.isEdgeDisc_left.injOn ha h0 h)
    have h2 : B.left a ≠ B.right 0 := fun h =>
      disjoint_left.1 B.disjoint ⟨a, ha, rfl⟩ ⟨0, h0, h.symm⟩
    have h3 : ∀ᶠ r : ℝ in 𝓝 0, B.chart r (B.path r (B.left a)) =
        ![a, 0, 0] + r • -(a⁻¹ • ![0, 1, 0]) := by
      filter_upwards [isOpen_ball.mem_nhds hr, hε ha0] with r hr hr'
      rw [(B.path_left r hr a ha hr').2]
      ext j
      fin_cases j <;> simp [div_eq_mul_inv]
    exact (B.isFlatChart.chartVector_velocity (y := fun r => B.path r (B.left a))
      (ContMDiffAt.comp (f := fun r => (r, B.left a)) 0 (B.contMDiffAt_path _ h1 h2)
        (contMDiffAt_id.prodMk contMDiffAt_const)) (congrFun B.path_zero _) (hl ha).1 h3 c
          (v (B.left a))).trans (sub_eq_add_neg _ _).symm
  · have h1 : B.right a ≠ B.right 0 := fun h => ha0 (B.isEdgeDisc_right.injOn ha h0 h)
    have h2 : B.right a ≠ B.left 0 := fun h =>
      disjoint_left.1 B.disjoint ⟨0, h0, rfl⟩ ⟨a, ha, h⟩
    have h3 : ∀ᶠ r : ℝ in 𝓝 0, B.chart r (B.path r (B.right a)) =
        ![0, a, 0] + r • -(a⁻¹ • ![1, 0, 0]) := by
      filter_upwards [isOpen_ball.mem_nhds hr, hε ha0] with r hr hr'
      rw [(B.path_right r hr a ha hr').2]
      ext j
      fin_cases j <;> simp [div_eq_mul_inv]
    exact (B.isFlatChart.chartVector_velocity (y := fun r => B.path r (B.right a))
      (ContMDiffAt.comp (f := fun r => (r, B.right a)) 0 (B.contMDiffAt_path _ h2 h1)
        (contMDiffAt_id.prodMk contMDiffAt_const)) (congrFun B.path_zero _) (hl' ha).1 h3 c
          (v (B.right a))).trans (sub_eq_add_neg _ _).symm
  · have h1 : u.toFun (B.left 0) = u.toFun (B.right 0) :=
      B.isFlatChart.injOn 0 (hl h0).1 (hl' h0).1 ((hl h0).2.trans (by simp [(hl' h0).2]))
    rw [← h1]
    simp only [Pi.sub_apply, Pi.smul_apply, map_sub, Complex.real_smul]
    ring

/-- **A solution with a pole at a node with a hole**: the velocity of the curves with a hole, minus
a multiple of the velocity of the curve `u`. -/
theorem Hole.exists_isPolar (B : Hole J' i t₀ u)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) :
    ∃ n h, B.IsPolar n h ∧ (h 0 2).im = -deriv B.time 0 *
      (chartVector (E := E) (B.chart 0) (u.toFun (B.disc 0))
        (velocity E (fun t => w t (B.disc 0)) t₀) 2).im := by
  have hρ := B.radius_pos
  have hr : (0 : ℝ) ∈ ball 0 (B.radius ^ 2) := mem_ball_self (by positivity)
  have h0 : (0 : ℂ) ∈ ball 0 B.radius := mem_ball_self hρ
  have hτ := ((B.contDiffOn_time.contDiffAt (isOpen_ball.mem_nhds hr)).differentiableAt
    (by simp)).hasDerivAt
  set c := deriv B.time 0
  let v (p : u.carrier) : E := velocity E (fun t => w t p) t₀
  have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞ fun q =>
      (⟨u.toFun q, v q⟩ : TangentBundle 𝓘(ℝ, E) X) := fun q =>
    hw.2.1 ▸ contMDiffAt_velocity (hw.1 (t₀, q))
  have hn {p : u.carrier} (hp : p ≠ B.disc 0) := field_mem_range hJ hu hw
    B.path_zero B.time_zero hτ (B.contMDiffAt_path p hp) (B.eventually_isCurveNear hB hp) rfl
  have hl {a : ℂ} (ha : a ∈ ball 0 B.radius) := B.path_disc 0 hr a ha (by simp; positivity)
  rw [B.path_zero] at hl
  refine ⟨_, _, ⟨fun p hp => (hn hp).1, fun p hpb => ?_, fun p hp => (hn hp).2.2,
    B.isFlatChart.contDiffOn_regularPart B.contMDiffOn_disc (fun a ha => (hl ha).1) hv c,
    fun a ha ha0 => ?_⟩, ?_⟩
  · refine (hn fun h => ?_).2.1 hpb
    exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (B.disc_mem_interior 0 h0) (h ▸ hpb)
  · have h1 : B.disc a ≠ B.disc 0 := fun h =>
      ha0 (injOn_iff_injective.2 B.isOpenEmbedding_disc.injective ha h0 h)
    have h2 : ∀ᶠ r : ℝ in 𝓝 0, B.chart r (B.path r (B.disc a)) =
        ![a, -Complex.I * a, 0] + r • a⁻¹ • ![1, Complex.I, 0] := by
      filter_upwards [isOpen_ball.mem_nhds hr, (continuous_abs.tendsto' 0 0
        abs_zero).eventually_le_const (show 0 < B.radius * ‖a‖ by positivity)] with r hr hr'
      rw [(B.path_disc r hr a ha hr').2]
      ext j
      fin_cases j <;> simp [div_eq_mul_inv]
      ring
    exact B.isFlatChart.chartVector_velocity (y := fun r => B.path r (B.disc a))
      (ContMDiffAt.comp (f := fun r => (r, B.disc a)) 0 (B.contMDiffAt_path _ h1)
        (contMDiffAt_id.prodMk contMDiffAt_const)) (congrFun B.path_zero _) (hl ha).1 h2 c
          (v (B.disc a))
  · have h1 : u.toFun (B.disc 0) ∈ range i :=
      (B.isFlatChart.mem_range_iff _ (hl h0).1).2 fun j => by
        rw [(hl h0).2]
        fin_cases j <;> simp
    have h2 : ∀ᶠ r in 𝓝 0, (B.chart r (u.toFun (B.disc 0)) 2).im = 0 :=
      ((Continuous.prodMk_left _).tendsto (0 : ℝ)).eventually
        (B.isFlatChart.isOpen.mem_nhds (hl h0).1) |>.mono fun r hr =>
          (B.isFlatChart.mem_range_iff _ hr).1 h1 2
    have h3 : (deriv (fun r => B.chart r (u.toFun (B.disc 0))) 0 2).im = 0 := by
      by_cases h4 : DifferentiableAt ℝ (fun r => B.chart r (u.toFun (B.disc 0))) 0
      · exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_pi.1 h4.hasDerivAt 2)).unique
            ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq h2)
      · simp [deriv_zero_of_not_differentiableAt h4]
    simp [h3, v]

end Field

end BareCurves
