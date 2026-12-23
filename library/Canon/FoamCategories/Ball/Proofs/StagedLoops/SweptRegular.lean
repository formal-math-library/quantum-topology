/-
Regular positions of a swept arc.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Swept
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneDet

/-!
# Regular positions of a swept arc

In the shadow of a swept position the arc runs between its two turns over the unit interval of
the axis at height `4 r`, and at each place it has at most two points there outside that interval.
So at a regular position all double points are transversal and none is triple, and those of the
rest are the double points of the link at rest and the points of the graph of `4 r`.

## Main results

* `FloerLinks.Sweep.IsSweepRest.exists_projection`: regular positions have regular shadows.
* `FloerLinks.Sweep.IsSweepRest.isDouble_swept`: the double points at rest stay.
* `FloerLinks.Sweep.IsSweepRest.not_isDouble_swept`: free points off the graph stay free.
* `FloerLinks.Sweep.IsSweepRest.isRegularSweep_sideLine`: unspecial levels are regular.
* `FloerLinks.Sweep.IsSweepRest.isRegularSweep_of_far`: positions beyond the rest are regular.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter
open FloerLinks.SphereLoops
open Diagram (PlaneDiagram vertProj SameParam planeDet)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep.IsSweepRest

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L M K : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ σ : ℝ}
  {r : ℝ → ℝ}

/-- Points with one shadow have the first two coordinates alike. -/
private theorem planeProj_eq_iff {p q : Space} :
    planeProj p = planeProj q ↔ p 0 = q 0 ∧ p 1 = q 1 := Prod.mk.injEq .. |>.to_iff

/-- The two ways to project agree. -/
private theorem planeProj_eq_of_vertProj {p q : Space} (h : vertProj p = vertProj q) :
    planeProj p = planeProj q := by
  have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [vertProj] at h₀ h₁
  exact planeProj_eq_iff.2 ⟨h₀, h₁⟩

/-- A parameter of the same point with the same velocity lies on the open arc or off it. -/
private theorem exists_representative (K : Link (𝓡 3) Space n) (i : Fin n) (a b : ℝ) (j : Fin n)
    (θ : ℝ) : ∃ u, K j u = K j θ ∧ deriv (K j) u = deriv (K j) θ ∧
      ((j = i ∧ u ∈ Ioo a b) ∨ OffArc i a b j u) := by
  obtain ⟨k, hk⟩ := exists_reduced i a b j θ
  refine ⟨_, (K.periodic j).int_mul k θ, ?_, hk⟩
  conv_rhs => rw [← funext ((K.periodic j).int_mul k), deriv_comp_add_const]

variable (h : IsSweepRest L M i a b ρ c θ₁ θ₂)

include h

/-- The height of the arc in the shadow is its radius. -/
theorem arc_apply_one {θ : ℝ} (hθ : θ ∈ Icc a b) : M i θ 1 = ρ θ := by
  rw [h.cycled, cycleMap_apply, h.radius.eq_arc θ hθ]
  simp

/-- The arc is flat. -/
theorem arc_apply_two {θ : ℝ} (hθ : θ ∈ Icc a b) : M i θ 2 = 0 := by
  rw [h.cycled, cycleMap_apply]
  simpa using h.turned.plane θ hθ

/-- The rest lies within the unit box. -/
theorem abs_le_one {j : Fin n} {θ : ℝ} (hθ : OffArc i a b j θ) :
    |M j θ 0| ≤ 1 ∧ |M j θ 1| ≤ 1 := by
  have hb : ∀ l : Fin 3, |L j θ l| ≤ 1 := fun l =>
    (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le (L j θ) l).trans
      (h.turned.inside j θ hθ))
  rw [h.cycled, cycleMap_apply]
  exact ⟨by simpa using hb 2, by simpa using hb 0⟩

/-- The radius of the whole component vanishes to first order off the arc. -/
theorem radius_off {θ : ℝ} (hθ : θ ∈ Icc b (a + 2 * Real.pi)) : ρ θ = 0 ∧ deriv ρ θ = 0 := by
  have h₀ := h.radius.eq_off θ hθ
  exact ⟨h₀, (uniqueDiffOn_Icc (by linarith [h.turned.lt_period]) θ hθ).eq_deriv _
    (h.radius.smooth.differentiable (by simp) θ).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const θ _ (0 : ℝ)).congr h.radius.eq_off h₀)⟩

/-- At the crest the radius is stationary. -/
theorem deriv_radius_crest {θ : ℝ} (hθ : ρ θ = 4) : deriv ρ θ = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun u => hθ.symm ▸ h.radius_le u)

/-- On a stretch of the arc without turns the place lies between those of the ends. -/
theorem place_mem_uIcc {u v : ℝ} (huv : Icc u v ⊆ Icc a b)
    (hno : ∀ w ∈ Ioo u v, w ≠ θ₁ ∧ w ≠ θ₂) {θ : ℝ} (hθ : θ ∈ Icc u v) :
    M i θ 0 ∈ uIcc (M i u 0) (M i v 0) := by
  have hc : Continuous fun w => M i w 0 :=
    ((contDiff_euclidean.1 (M.contDiff i)) 0).continuous
  have hcrit : ∀ w ∈ Ioo u v, deriv (fun w => M i w 0) w ≠ 0 := fun w hw h0 =>
    (h.turn_only w (huv (Ioo_subset_Icc_self hw)) h0).elim (hno w hw).1 (hno w hw).2
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨θ, hθ⟩ hc.continuousOn
  obtain ⟨q, hq, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨θ, hθ⟩ hc.continuousOn
  constructor
  · have hq' : q = u ∨ q = v := by
      by_contra hne
      obtain ⟨hu, hv⟩ := not_or.1 hne
      have hin : q ∈ Ioo u v := ⟨lt_of_le_of_ne hq.1 (Ne.symm hu), lt_of_le_of_ne hq.2 hv⟩
      exact hcrit q hin (hmin.isLocalMin (Icc_mem_nhds hin.1 hin.2)).deriv_eq_zero
    rcases hq' with rfl | rfl
    exacts [(min_le_left _ _).trans (hmin hθ), (min_le_right _ _).trans (hmin hθ)]
  · have hp' : p = u ∨ p = v := by
      by_contra hne
      obtain ⟨hu, hv⟩ := not_or.1 hne
      have hin : p ∈ Ioo u v := ⟨lt_of_le_of_ne hp.1 (Ne.symm hu), lt_of_le_of_ne hp.2 hv⟩
      exact hcrit p hin (hmax.isLocalMax (Icc_mem_nhds hin.1 hin.2)).deriv_eq_zero
    rcases hp' with rfl | rfl
    exacts [(hmax hθ).trans (le_max_left _ _), (hmax hθ).trans (le_max_right _ _)]

/-- All places of the arc lie between those of the turns. -/
theorem place_mem {θ : ℝ} (hθ : θ ∈ Icc a b) : M i θ 0 ∈ Icc (M i θ₂ 0) (M i θ₁ 0) := by
  obtain ⟨h₁, h₁₂, h₂⟩ := h.turn_mem
  obtain ⟨hf₁, hf₂⟩ := h.turn_far
  have hm : ∀ {u v}, a ≤ u → v ≤ b → (∀ w ∈ Ioo u v, w ≠ θ₁ ∧ w ≠ θ₂) → θ ∈ Icc u v →
      M i θ 0 ∈ uIcc (M i u 0) (M i v 0) := fun hu hv hno hθ =>
    h.place_mem_uIcc (Icc_subset_Icc hu hv) hno hθ
  rcases le_total θ θ₁ with e | e
  · have := hm le_rfl (h₁₂.trans h₂).le (fun w hw => ⟨hw.2.ne, (hw.2.trans h₁₂).ne⟩) ⟨hθ.1, e⟩
    rw [h.start, uIcc_of_le (by linarith)] at this
    exact ⟨by linarith [this.1], this.2⟩
  rcases le_total θ θ₂ with e' | e'
  · have := hm h₁.le h₂.le (fun w hw => ⟨hw.1.ne', hw.2.ne⟩) ⟨e, e'⟩
    rwa [uIcc_of_ge (by linarith)] at this
  · have := hm (h₁.trans h₁₂).le le_rfl (fun w hw => ⟨(h₁₂.trans hw.1).ne', hw.1.ne'⟩) ⟨e', hθ.2⟩
    rw [h.finish, uIcc_of_le (by linarith)] at this
    exact ⟨this.1, by linarith [this.2]⟩

/-- No three points of the arc are at one place. -/
theorem not_three_at_place {u v w : ℝ} (hu : u ∈ Ioo a b) (hw : w ∈ Ioo a b) (huv : u < v)
    (hvw : v < w) (e : M i u 0 = M i v 0) (e' : M i v 0 = M i w 0) : False := by
  obtain ⟨h₁, h₁₂, h₂⟩ := h.turn_mem
  obtain ⟨hf₁, hf₂⟩ := h.turn_far
  have hc : Continuous fun w => M i w 0 :=
    ((contDiff_euclidean.1 (M.contDiff i)) 0).continuous
  have hturn : ∀ {p q}, a < p → q < b → p < q → M i p 0 = M i q 0 →
      ∃ x ∈ Ioo p q, x = θ₁ ∨ x = θ₂ := fun {p q} hp hq hpq he => by
    obtain ⟨x, hx, hx0⟩ := exists_deriv_eq_zero hpq hc.continuousOn he
    exact ⟨x, hx, h.turn_only x ⟨(hp.trans hx.1).le, (hx.2.trans hq).le⟩ hx0⟩
  obtain ⟨x, hx, hx'⟩ := hturn hu.1 (hvw.trans hw.2) huv e
  obtain ⟨y, hy, hy'⟩ := hturn (hu.1.trans huv) hw.2 hvw e'
  have hxy : x < y := hx.2.trans hy.1
  obtain ⟨rfl, rfl⟩ : x = θ₁ ∧ y = θ₂ := by
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    exacts [absurd hxy (lt_irrefl _), ⟨rfl, rfl⟩, absurd hxy h₁₂.not_gt,
      absurd hxy (lt_irrefl _)]
  have hup := h.place_mem_uIcc (Icc_subset_Icc le_rfl (h₁₂.trans h₂).le)
    (fun z hz => ⟨hz.2.ne, (hz.2.trans h₁₂).ne⟩) ⟨hu.1.le, hx.1.le⟩
  have hdown := h.place_mem_uIcc (Icc_subset_Icc (h₁.trans h₁₂).le le_rfl)
    (fun z hz => ⟨(h₁₂.trans hz.1).ne', hz.1.ne'⟩) ⟨hy.2.le, hw.2.le⟩
  rw [h.start, uIcc_of_le (by linarith)] at hup
  rw [h.finish, uIcc_of_le (by linarith)] at hdown
  linarith [hup.1, hdown.2]

variable (hK : ∀ j θ, K j θ = sweptCurve M i ρ σ r j θ)

include hK

omit h in
/-- The places do not move. -/
theorem swept_apply_zero (j : Fin n) (θ : ℝ) : K j θ 0 = M j θ 0 := by
  rw [hK, sweptCurve]
  split_ifs <;> simp

/-- On the arc the height is scaled by the position. -/
theorem swept_apply_one {θ : ℝ} (hθ : θ ∈ Icc a b) :
    K i θ 1 = ρ θ * r (M i θ 0) := by
  simp [hK, sweptCurve, h.arc_apply_one hθ]
  ring

/-- On the arc the depth is scaled by the side. -/
theorem swept_apply_two {θ : ℝ} (hθ : θ ∈ Icc a b) : K i θ 2 = ρ θ * σ := by
  simp [hK, sweptCurve, h.arc_apply_two hθ]

/-- The rest does not move. -/
theorem swept_off {j : Fin n} {θ : ℝ} (hθ : OffArc i a b j θ) : K j θ = M j θ := by
  rw [hK, sweptCurve]
  split_ifs with hj
  · simp [(h.radius_off (hθ.resolve_left (not_not.2 hj))).1]
  · simp

variable (hr : ContDiff ℝ ∞ r)

include hr

/-- Off the arc the velocity in the shadow is that at rest. -/
theorem deriv_swept_off {j : Fin n} {θ : ℝ} (hθ : OffArc i a b j θ) :
    vertProj (deriv (K j) θ) = vertProj (deriv (M j) θ) := by
  have hM : HasDerivAt (M j) (deriv (M j) θ) θ :=
    ((M.contDiff j).differentiable (by simp) θ).hasDerivAt
  have hKd : HasDerivAt (K j) (deriv (K j) θ) θ :=
    ((K.contDiff j).differentiable (by simp) θ).hasDerivAt
  have h₀ : deriv (K j) θ 0 = deriv (M j) θ 0 := (hasDerivAt_coord hKd 0).unique
    ((hasDerivAt_coord hM 0).congr_of_eventuallyEq
      (Eventually.of_forall (swept_apply_zero hK j)))
  have h₁ : deriv (K j) θ 1 = deriv (M j) θ 1 := by
    rcases eq_or_ne j i with rfl | hj
    · obtain ⟨hρ, hρ'⟩ := h.radius_off (hθ.resolve_left (not_not.2 rfl))
      have hd : HasDerivAt (fun u => ρ u * (r (M j u 0) - 1)) 0 θ := by
        have := (h.radius.smooth.differentiable (by simp) θ).hasDerivAt.mul
          (((hr.differentiable (by simp) (M j θ 0)).hasDerivAt.comp θ
            (hasDerivAt_coord hM 0)).sub_const 1)
        rw [hρ', hρ, zero_mul, zero_mul, add_zero] at this
        exact this
      refine (hasDerivAt_coord hKd 1).unique ?_
      have := (hasDerivAt_coord hM 1).add hd
      rw [add_zero] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [hK, sweptCurve])
    · exact (hasDerivAt_coord hKd 1).unique ((hasDerivAt_coord hM 1).congr_of_eventuallyEq
        (Eventually.of_forall fun u => by simp [hK, sweptCurve, hj]))
  ext l
  fin_cases l <;> simpa [vertProj]

/-- The velocity of the arc in the shadow. -/
theorem deriv_swept_arc {θ : ℝ} (hθ : θ ∈ Ioo a b) :
    deriv (K i) θ 0 = deriv (fun u => M i u 0) θ ∧
      deriv (K i) θ 1 = deriv ρ θ * r (M i θ 0) +
        ρ θ * deriv r (M i θ 0) * deriv (fun u => M i u 0) θ := by
  have hKd : HasDerivAt (K i) (deriv (K i) θ) θ :=
    ((K.contDiff i).differentiable (by simp) θ).hasDerivAt
  have hX : HasDerivAt (fun u => M i u 0) (deriv (fun u => M i u 0) θ) θ :=
    (((contDiff_euclidean.1 (M.contDiff i)) 0).differentiable (by simp) θ).hasDerivAt
  refine ⟨(hasDerivAt_coord hKd 0).unique
    (hX.congr_of_eventuallyEq (Eventually.of_forall (swept_apply_zero hK i))), ?_⟩
  refine (hasDerivAt_coord hKd 1).unique ?_
  have := (h.radius.smooth.differentiable (by simp) θ).hasDerivAt.mul
    ((hr.differentiable (by simp) (M i θ 0)).hasDerivAt.comp θ hX)
  rw [mul_assoc]
  exact this.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hθ)
    fun u hu => h.swept_apply_one hK (Ioo_subset_Icc_self hu))

omit hr in
/-- Two points of the arc at one place with one radius are one. -/
theorem eq_of_radius_eq {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b)
    (e : M i u 0 = M i v 0) (e' : ρ u = ρ v) : K i u = K i v := by
  have hu' := Ioo_subset_Icc_self hu
  have hv' := Ioo_subset_Icc_self hv
  ext l
  fin_cases l
  · simpa [swept_apply_zero hK] using e
  · simp [h.swept_apply_one hK hu', h.swept_apply_one hK hv', e, e']
  · simp [h.swept_apply_two hK hu', h.swept_apply_two hK hv', e']

omit hr in
/-- The arc meets the rest in the shadow on the graph of `4 r` alone, at its crest. -/
theorem restGap_eq_zero {u : ℝ} (hu : u ∈ Ioo a b) {j : Fin n} {θ : ℝ} (hθ : OffArc i a b j θ)
    (e : planeProj (K i u) = planeProj (K j θ)) :
    M i u 0 = M j θ 0 ∧ ρ u = 4 ∧ restGap M r j θ = 0 := by
  obtain ⟨e₀, e₁⟩ := planeProj_eq_iff.1 e
  rw [swept_apply_zero hK, swept_apply_zero hK] at e₀
  rw [h.swept_apply_one hK (Ioo_subset_Icc_self hu), h.swept_off hK hθ] at e₁
  have h4 := h.crest u hu (e₀ ▸ (h.abs_le_one hθ).1)
  refine ⟨e₀, h4, ?_⟩
  rw [restGap, ← e₁, ← e₀, h4, sub_self]

/-- At a regular position a point of the arc moves in the shadow. -/
theorem deriv_ne_zero_arc (hreg : IsRegularSweep M i a b θ₁ θ₂ r) {θ : ℝ} (hθ : θ ∈ Ioo a b) :
    vertProj (deriv (K i) θ) ≠ 0 := fun h0 => by
  obtain ⟨e₀, e₁⟩ := h.deriv_swept_arc hK hr hθ
  have c₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
  have c₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
  simp [vertProj, e₀, e₁] at c₀ c₁
  rw [c₀, mul_zero, add_zero] at c₁
  rcases h.turn_only θ (Ioo_subset_Icc_self hθ) c₀ with rfl | rfl
  · exact mul_ne_zero (h.turn_nondegenerate _ (.inl rfl)).2.2 hreg.first c₁
  · exact mul_ne_zero (h.turn_nondegenerate _ (.inr rfl)).2.2 hreg.second c₁

/-- At a regular position the arc crosses the rest transversally in the shadow. -/
theorem transversal_rest (hreg : IsRegularSweep M i a b θ₁ θ₂ r) {u : ℝ} (hu : u ∈ Ioo a b)
    {j : Fin n} {θ : ℝ} (hθ : OffArc i a b j θ) (e : planeProj (K i u) = planeProj (K j θ)) :
    planeDet (vertProj (deriv (K i) u)) (vertProj (deriv (K j) θ)) ≠ 0 := by
  obtain ⟨e₀, h4, hgap⟩ := h.restGap_eq_zero hK hu hθ e
  obtain ⟨d₀, d₁⟩ := h.deriv_swept_arc hK hr hu
  have hX : deriv (fun u => M i u 0) u ≠ 0 := fun h0 => by
    have hx := abs_le.1 (h.abs_le_one hθ).1
    obtain ⟨hf₁, hf₂⟩ := h.turn_far
    rcases h.turn_only u (Ioo_subset_Icc_self hu) h0 with rfl | rfl <;> linarith
  have hM : HasDerivAt (M j) (deriv (M j) θ) θ :=
    ((M.contDiff j).differentiable (by simp) θ).hasDerivAt
  have hg : deriv (restGap M r j) θ =
      deriv (M j) θ 1 - 4 * (deriv r (M j θ 0) * deriv (M j) θ 0) :=
    ((hasDerivAt_coord hM 1).sub (((hr.differentiable (by simp) (M j θ 0)).hasDerivAt.comp θ
      (hasDerivAt_coord hM 0)).const_mul 4)).deriv
  have hne := (hreg.crossing j θ hθ hgap).1
  rw [hg] at hne
  have key : planeDet (vertProj (deriv (K i) u)) (vertProj (deriv (K j) θ)) =
      deriv (fun u => M i u 0) u *
        (deriv (M j) θ 1 - 4 * (deriv r (M j θ 0) * deriv (M j) θ 0)) := by
    rw [h.deriv_swept_off hK hr hθ]
    simp [planeDet, vertProj, d₀, d₁, h4, h.deriv_radius_crest h4, e₀]
    ring
  rw [key]
  exact mul_ne_zero hX hne

/-- At a regular position the arc crosses itself transversally in the shadow. -/
theorem transversal_arc (hreg : IsRegularSweep M i a b θ₁ θ₂ r) {u v : ℝ} (hu : u ∈ Ioo a b)
    (hv : v ∈ Ioo a b) (e : planeProj (K i u) = planeProj (K i v)) (hne : K i u ≠ K i v) :
    planeDet (vertProj (deriv (K i) u)) (vertProj (deriv (K i) v)) ≠ 0 := by
  obtain ⟨e₀, e₁⟩ := planeProj_eq_iff.1 e
  rw [swept_apply_zero hK, swept_apply_zero hK] at e₀
  rw [h.swept_apply_one hK (Ioo_subset_Icc_self hu),
    h.swept_apply_one hK (Ioo_subset_Icc_self hv), ← e₀] at e₁
  have hρ : ρ u ≠ ρ v := fun hρ => hne (h.eq_of_radius_eq hK hu hv e₀ hρ)
  have h0 : r (M i u 0) = 0 := by
    by_contra h0
    exact hρ (mul_right_cancel₀ h0 e₁)
  have hX : ∀ {w}, w ∈ Ioo a b → r (M i w 0) = 0 → deriv (fun u => M i u 0) w ≠ 0 :=
    fun {w} hw hw0 hd => by
      rcases h.turn_only w (Ioo_subset_Icc_self hw) hd with rfl | rfl
      exacts [hreg.first hw0, hreg.second hw0]
  obtain ⟨a₀, a₁⟩ := h.deriv_swept_arc hK hr hu
  obtain ⟨b₀, b₁⟩ := h.deriv_swept_arc hK hr hv
  rw [← e₀, h0, mul_zero, zero_add] at b₁
  rw [h0, mul_zero, zero_add] at a₁
  have key : planeDet (vertProj (deriv (K i) u)) (vertProj (deriv (K i) v)) =
      deriv (fun u => M i u 0) u * deriv (fun u => M i u 0) v *
        (deriv r (M i u 0) * (ρ v - ρ u)) := by
    simp [planeDet, vertProj, a₀, a₁, b₀, b₁]
    ring
  rw [key]
  exact mul_ne_zero (mul_ne_zero (hX hu h0) (hX hv (e₀ ▸ h0)))
    (mul_ne_zero (hreg.simple _ (h.place_mem (Ioo_subset_Icc_self hu)) h0)
      (sub_ne_zero.2 hρ.symm))

omit hr in
/-- The double points of the rest among themselves are those at rest. -/
theorem isDouble_of_off {j l : Fin n} {θ η : ℝ} (hθ : OffArc i a b j θ) (hη : OffArc i a b l η)
    (e : planeProj (K j θ) = planeProj (K l η)) (hne : K j θ ≠ K l η) :
    IsDouble M (M j θ) := by
  rw [h.swept_off hK hθ, h.swept_off hK hη] at e hne
  exact ⟨mem_iUnion.2 ⟨j, θ, rfl⟩, M l η, mem_iUnion.2 ⟨l, η, rfl⟩, hne.symm, e.symm⟩

/-- Two points at one shadow have independent velocities there. -/
theorem transversal_swept (hreg : IsRegularSweep M i a b θ₁ θ₂ r) {j l : Fin n} {s t : ℝ}
    (e : vertProj (K j s) = vertProj (K l t)) (hne : ¬ SameParam j l s t) :
    LinearIndependent ℝ ![vertProj (deriv (K j) s), vertProj (deriv (K l) t)] := by
  obtain ⟨P, hP⟩ := h.projection
  have hKne : K j s ≠ K l t := fun he => hne (K.injective he)
  obtain ⟨u, hu, hu', hju⟩ := exists_representative K i a b j s
  obtain ⟨v, hv, hv', hlv⟩ := exists_representative K i a b l t
  rw [← hu', ← hv']
  rw [← hu, ← hv] at e hKne
  have ep := planeProj_eq_of_vertProj e
  rcases hju with ⟨rfl, huI⟩ | huO <;> rcases hlv with ⟨rfl, hvI⟩ | hvO
  · exact Diagram.linearIndependent_of_planeDet_ne_zero
      (h.transversal_arc hK hr hreg huI hvI ep hKne)
  · exact Diagram.linearIndependent_of_planeDet_ne_zero (h.transversal_rest hK hr hreg huI hvO ep)
  · refine Diagram.linearIndependent_of_planeDet_ne_zero fun h0 =>
      h.transversal_rest hK hr hreg hvI huO ep.symm ?_
    simp only [planeDet] at h0 ⊢
    linarith
  · rw [h.deriv_swept_off hK hr huO, h.deriv_swept_off hK hr hvO]
    rw [h.swept_off hK huO, h.swept_off hK hvO] at e hKne
    have hd : ∀ (j : Fin n) (u : ℝ), deriv (P j) u = vertProj (deriv (M j) u) := fun j u => by
      rw [show P.toFun j = fun s => vertProj (M j s) from funext (hP.1 j),
        Diagram.deriv_vertProj_comp ((M.contDiff j).differentiable (by simp) u)]
    have := P.transversal (i := j) (j := l) (s := u) (t := v) (by rw [hP.1, hP.1, e])
      fun hs => hKne (Diagram.PlaneDiagram.link_apply_eq_of_sameParam M hs)
    rwa [hd, hd] at this

omit hr in
/-- No three points are at one shadow. -/
theorem no_triple_swept (hreg : IsRegularSweep M i a b θ₁ θ₂ r) {p q w : Space}
    (hp : p ∈ K.carrier) (hq : q ∈ K.carrier) (hw : w ∈ K.carrier)
    (e : planeProj p = planeProj q) (e' : planeProj q = planeProj w) : p = q ∨ q = w ∨ p = w := by
  -- of three points on the arc two are one, as are two that share a shadow with one of the rest
  have arc3 : ∀ {x y z : ℝ}, x ∈ Ioo a b → y ∈ Ioo a b → z ∈ Ioo a b →
      planeProj (K i x) = planeProj (K i y) → planeProj (K i y) = planeProj (K i z) →
      x = y ∨ y = z ∨ x = z := fun {x y z} hx hy hz f f' => by
    have g := (planeProj_eq_iff.1 f).1
    have g' := (planeProj_eq_iff.1 f').1
    simp only [swept_apply_zero hK] at g g'
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨hxy, hyz, hxz⟩ := hne
    rcases lt_or_gt_of_ne hxy with h₁ | h₁ <;> rcases lt_or_gt_of_ne hyz with h₂ | h₂ <;>
      rcases lt_or_gt_of_ne hxz with h₃ | h₃ <;> first
      | exact h.not_three_at_place hx hz h₁ h₂ g g'
      | exact h.not_three_at_place hx hy h₃ h₂ (g.trans g') g'.symm
      | exact h.not_three_at_place hy hz h₁ h₃ g.symm (g.trans g')
      | exact h.not_three_at_place hy hx h₂ h₃ g' (g.trans g').symm
      | exact h.not_three_at_place hz hy h₃ h₁ (g.trans g').symm g
      | exact h.not_three_at_place hz hx h₂ h₁ g'.symm g.symm
  have arc2 : ∀ {x y : ℝ}, x ∈ Ioo a b → y ∈ Ioo a b → ∀ {j : Fin n} {θ : ℝ},
      OffArc i a b j θ → planeProj (K i x) = planeProj (K j θ) →
      planeProj (K i y) = planeProj (K j θ) → K i x = K i y :=
    fun {x y} hx hy {j θ} hθ f f' => by
      obtain ⟨g, g₄, -⟩ := h.restGap_eq_zero hK hx hθ f
      obtain ⟨g', g₄', -⟩ := h.restGap_eq_zero hK hy hθ f'
      exact h.eq_of_radius_eq hK hx hy (g.trans g'.symm) (g₄.trans g₄'.symm)
  have arc1 : ∀ {x : ℝ}, x ∈ Ioo a b → ∀ {j l : Fin n} {θ η : ℝ}, OffArc i a b j θ →
      OffArc i a b l η → planeProj (K i x) = planeProj (K j θ) →
      planeProj (K i x) = planeProj (K l η) → K j θ = K l η :=
    fun {x} hx {j l θ η} hθ hη f f' => by
      obtain ⟨-, -, hgap⟩ := h.restGap_eq_zero hK hx hθ f
      by_contra hne
      exact (hreg.crossing j θ hθ hgap).2 (h.isDouble_of_off hK hθ hη (f.symm.trans f') hne)
  have rep : ∀ {x : Space}, x ∈ K.carrier → (∃ u ∈ Ioo a b, x = K i u) ∨
      ∃ j u, OffArc i a b j u ∧ x = K j u := fun {x} hx => by
    obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨u, hu, -, hju⟩ := exists_representative K i a b j θ
    rcases hju with ⟨rfl, hI⟩ | hO
    exacts [.inl ⟨u, hI, hu.symm⟩, .inr ⟨j, u, hO, hu.symm⟩]
  rcases rep hp with ⟨x, hx, rfl⟩ | ⟨j, x, hx, rfl⟩ <;>
    rcases rep hq with ⟨y, hy, rfl⟩ | ⟨l, y, hy, rfl⟩ <;>
      rcases rep hw with ⟨z, hz, rfl⟩ | ⟨o, z, hz, rfl⟩
  · exact (arc3 hx hy hz e e').imp (congrArg _) (Or.imp (congrArg _) (congrArg _))
  · exact .inl (arc2 hx hy hz (e.trans e') e')
  · exact .inr (.inr (arc2 hx hz hy e e'.symm))
  · exact .inr (.inl (arc1 hx hy hz e (e.trans e')))
  · exact .inr (.inl (arc2 hy hz hx e.symm (e.trans e').symm))
  · exact .inr (.inr (arc1 hy hx hz e.symm e'))
  · exact .inl (arc1 hz hx hy (e.trans e').symm e'.symm)
  · obtain ⟨P, hP⟩ := h.projection
    simp only [h.swept_off hK hx, h.swept_off hK hy, h.swept_off hK hz] at e e' ⊢
    by_cases hxy : M j x = M l y
    · exact .inl hxy
    rcases eq_or_eq_of_double ⟨P, hP⟩ (mem_iUnion.2 ⟨j, x, rfl⟩) (mem_iUnion.2 ⟨l, y, rfl⟩)
      (mem_iUnion.2 ⟨o, z, rfl⟩) hxy e (e.trans e') with g | g
    exacts [.inr (.inr g.symm), .inr (.inl g.symm)]

omit hr in
/-- **A regular position has a regular shadow.** -/
theorem exists_projection (hreg : IsRegularSweep M i a b θ₁ θ₂ r) :
    ∃ P : PlaneDiagram n, P.IsProjectionOf K := by
  have himm : ∀ j t, vertProj (deriv (K j) t) ≠ 0 := fun j t => by
    obtain ⟨u, -, hu', hju⟩ := exists_representative K i a b j t
    rw [← hu']
    rcases hju with ⟨rfl, hI⟩ | hO
    · exact h.deriv_ne_zero_arc hK hreg.smooth hreg hI
    · rw [h.deriv_swept_off hK hreg.smooth hO]
      obtain ⟨P, hP⟩ := h.projection
      have := P.deriv_ne_zero j u
      rwa [show P.toFun j = fun s => vertProj (M j s) from funext (hP.1 j),
        Diagram.deriv_vertProj_comp ((M.contDiff j).differentiable (by simp) u)] at this
  refine ⟨_, PlaneDiagram.isProjectionOf_ofLink K himm
    (fun _ _ _ _ e hne => h.transversal_swept hK hreg.smooth hreg e hne) fun j l o s t u e e' => ?_⟩
  exact (h.no_triple_swept hK hreg (mem_iUnion.2 ⟨j, s, rfl⟩) (mem_iUnion.2 ⟨l, t, rfl⟩)
    (mem_iUnion.2 ⟨o, u, rfl⟩) (planeProj_eq_of_vertProj e) (planeProj_eq_of_vertProj e')).imp
    (fun g => K.injective g) (Or.imp (fun g => K.injective g) fun g => K.injective g)

omit hr in
/-- **The double points of the rest stay.** -/
theorem isDouble_swept {j : Fin n} {θ : ℝ} (hθ : OffArc i a b j θ) (hd : IsDouble M (M j θ)) :
    IsDouble K (K j θ) := by
  obtain ⟨-, y, hy, hne, e⟩ := hd
  obtain ⟨l, η, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨u, hu, -, hlu⟩ := exists_representative M i a b l η
  rw [← hu] at hne e
  rcases hlu with ⟨rfl, hI⟩ | hO
  · exfalso
    obtain ⟨e₀, e₁⟩ := planeProj_eq_iff.1 e
    rw [h.arc_apply_one (Ioo_subset_Icc_self hI),
      h.crest u hI (e₀ ▸ (h.abs_le_one hθ).1)] at e₁
    linarith [(abs_le.1 (h.abs_le_one hθ).2).2]
  · refine ⟨mem_iUnion.2 ⟨j, θ, rfl⟩, K l u, mem_iUnion.2 ⟨l, u, rfl⟩, ?_⟩
    rw [h.swept_off hK hθ, h.swept_off hK hO]
    exact ⟨hne, e⟩

omit hr in
/-- **The free points of the rest off the graph stay free.** -/
theorem not_isDouble_swept {j : Fin n} {θ : ℝ} (hθ : OffArc i a b j θ)
    (hd : ¬ IsDouble M (M j θ)) (hgap : restGap M r j θ ≠ 0) : ¬ IsDouble K (K j θ) := by
  rintro ⟨-, y, hy, hne, e⟩
  obtain ⟨l, η, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨u, hu, -, hlu⟩ := exists_representative K i a b l η
  rw [← hu] at hne e
  rcases hlu with ⟨rfl, hI⟩ | hO
  · exact hgap (h.restGap_eq_zero hK hI hθ e).2.2
  · exact hd (h.isDouble_of_off hK hθ hO e.symm hne.symm)

omit hK hr

/-- **An unspecial level is regular**: it is that of no turn, and no point of the rest on it is
critical or double. -/
theorem isRegularSweep_sideLine (hσ : σ = 1 ∨ σ = -1) {t : ℝ} (ht₁ : t ≠ M i θ₁ 0)
    (ht₂ : t ≠ M i θ₂ 0)
    (hlev : ∀ j θ, OffArc i a b j θ → level M c σ j θ = t →
      deriv (level M c σ j) θ ≠ 0 ∧ ¬ IsDouble M (M j θ)) :
    IsRegularSweep M i a b θ₁ θ₂ (sideLine c σ t) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hc := h.pos.ne'
  have hline : ∀ z, HasDerivAt (sideLine c σ t) (σ / (4 * c)) z := fun z => by
    have := (((hasDerivAt_id z).sub_const t).const_mul σ).div_const (4 * c)
    rw [mul_one] at this
    exact this
  have hslope : σ / (4 * c) ≠ 0 := div_ne_zero hσ0 (by positivity)
  have hnot : ∀ z, sideLine c σ t z = 0 → z = t := fun z hz => by
    simpa [sideLine, hσ0, hc, sub_eq_zero] using hz
  refine ⟨((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _),
    fun e => ht₁ (hnot _ e).symm, fun e => ht₂ (hnot _ e).symm,
    fun z _ _ => (hline z).deriv.symm ▸ hslope, fun j θ hθ hgap => ?_⟩
  have hgaps : ∀ u, restGap M (sideLine c σ t) j u =
      -(σ / c) * (level M c σ j u - t) := fun u => by
    simp only [restGap, sideLine, level]
    field_simp
    linear_combination (-(M j u 1 * c)) * hσ2
  have hl : level M c σ j θ = t := by
    rw [hgaps] at hgap
    simpa [hσ0, hc, sub_eq_zero] using hgap
  obtain ⟨h₁, h₂⟩ := hlev j θ hθ hl
  refine ⟨?_, h₂⟩
  have hX : ∀ l : Fin 3, DifferentiableAt ℝ (fun u => M j u l) θ := fun l =>
    ((contDiff_euclidean.1 (M.contDiff j)) l).differentiable (by simp) θ
  have hd : DifferentiableAt ℝ (level M c σ j) θ := (hX 0).sub ((hX 1).const_mul _)
  rw [show restGap M (sideLine c σ t) j = fun u => -(σ / c) * (level M c σ j u - t) from
    funext hgaps, ((hd.hasDerivAt.sub_const t).const_mul _).deriv]
  exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero hσ0 hc)) h₁

/-- **A position beyond the rest is regular.** -/
theorem isRegularSweep_of_far (hr : ContDiff ℝ ∞ r)
    (hfar : ∀ z ∈ Icc (M i θ₂ 0) (M i θ₁ 0), 1 / 4 < |r z|) :
    IsRegularSweep M i a b θ₁ θ₂ r := by
  obtain ⟨hf₁, hf₂⟩ := h.turn_far
  have hne : ∀ z ∈ Icc (M i θ₂ 0) (M i θ₁ 0), r z ≠ 0 := fun z hz e => by
    have := hfar z hz
    rw [e, abs_zero] at this
    linarith
  refine ⟨hr, hne _ ⟨by linarith, le_rfl⟩, hne _ ⟨le_rfl, by linarith⟩,
    fun z hz e => absurd e (hne z hz), fun j θ hθ hgap => ?_⟩
  obtain ⟨hx, hy⟩ := h.abs_le_one hθ
  obtain ⟨hx₀, hx₁⟩ := abs_le.1 hx
  have := hfar (M j θ 0) ⟨by linarith, by linarith⟩
  rw [restGap, sub_eq_zero] at hgap
  rw [hgap, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hy
  linarith

end FloerLinks.Sweep.IsSweepRest

end
