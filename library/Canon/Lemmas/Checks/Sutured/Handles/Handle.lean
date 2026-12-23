/-
Two-handles about the saddles above the surface of a balanced diagram.
-/
import Canon.Lemmas.Checks.Sutured.Handles.Tubes

/-!
# The handles

Each saddle above the level zero lies in a handle, the product of a disc and an interval.  In the
middle it is a box about the saddle; above it consists of the trajectories that leave the box, and
it grows wider towards the top.  So the trajectories enter a handle through its side, where the disc
has its boundary, and do not leave it.

## Main definitions

* `Checks.Handles.IsHandles u g b c r τ h`: handles `h j` made of boxes and tubes.

## Main results

* `Checks.Handles.IsTubes.exists_handles`: they exist.
* `Checks.Handles.IsHandles.handle_inj`: they are embedded and disjoint.
* `Checks.Handles.IsHandles.forward`: trajectories do not leave them.
* `Checks.Handles.IsHandles.image_mem_nhds`: their open parts are open.
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Topology

noncomputable section

namespace Checks.Handles

open Sutured

/-- The product of a disc and an interval. -/
def solid : Set (Plane × ℝ) := {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1}

/-- The height of a point of the interval is at most one half, or it is given by a sign and a point
of the unit interval. -/
theorem abs_le_half_or {s : ℝ} (hs : |s| ≤ 1) :
    |s| ≤ 1 / 2 ∨ ∃ σ l, |σ| = 1 ∧ l ∈ Ioc (0 : ℝ) 1 ∧ s = σ * (1 + l) / 2 := by
  refine or_iff_not_imp_left.2 fun h => ?_
  rcases abs_cases s with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hs h
  · exact ⟨1, 2 * s - 1, by simp, ⟨by linarith, by linarith⟩, by ring⟩
  · exact ⟨-1, -2 * s - 1, by simp, ⟨by linarith, by linarith⟩, by ring⟩

/-- The point of the box from which a point of the handle is reached. -/
def place (r : ℝ) (p : Plane × ℝ) : Plane × ℝ :=
  ((r * max |p.2| (1 / 2)) • p.1, max (-1) (min 1 (2 * p.2)))

/-- The time after which it is reached, if `T` is the time to the top. -/
def delay (r : ℝ) (T : Plane × ℝ → ℝ) (p : Plane × ℝ) : ℝ :=
  max 0 (2 * p.2 - 1) * T ((r * max |p.2| (1 / 2)) • p.1, 1) +
    max 0 (-2 * p.2 - 1) * T ((r * max |p.2| (1 / 2)) • p.1, -1)

theorem place_low {r s : ℝ} {v : Plane} (hs : |s| ≤ 1 / 2) :
    place r (v, s) = ((r / 2) • v, 2 * s) := by
  have h1 := abs_le.1 hs
  have e1 : min 1 (2 * s) = 2 * s := min_eq_right (by linarith)
  have e2 : max (-1) (2 * s) = 2 * s := max_eq_right (by linarith)
  simp only [place, max_eq_right hs, e1, e2, mul_one_div]

theorem delay_low {r s : ℝ} {T : Plane × ℝ → ℝ} {v : Plane} (hs : |s| ≤ 1 / 2) :
    delay r T (v, s) = 0 := by
  have h1 := abs_le.1 hs
  have e1 : max 0 (2 * s - 1) = 0 := max_eq_left (by linarith)
  have e2 : max 0 (-2 * s - 1) = 0 := max_eq_left (by linarith)
  simp only [delay, e1, e2, zero_mul, add_zero]

theorem max_high {σ l : ℝ} (hσ : |σ| = 1) (hl : 0 ≤ l) :
    max |σ * (1 + l) / 2| (1 / 2) = (1 + l) / 2 := by
  rw [abs_div, abs_mul, hσ, one_mul, abs_of_nonneg (by linarith), abs_two]
  exact max_eq_left (by linarith)

theorem place_high {r σ l : ℝ} {v : Plane} (hσ : |σ| = 1) (hl : 0 ≤ l) :
    place r (v, σ * (1 + l) / 2) = ((r * (1 + l) / 2) • v, σ) := by
  have e1 : max (-1) (min 1 (2 * (σ * (1 + l) / 2))) = σ := by
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  simp only [place, max_high hσ hl, e1]
  rw [mul_div_assoc]

theorem delay_high {r σ l : ℝ} {T : Plane × ℝ → ℝ} {v : Plane} (hσ : |σ| = 1) (hl : 0 ≤ l) :
    delay r T (v, σ * (1 + l) / 2) = l * T ((r * (1 + l) / 2) • v, σ) := by
  simp only [delay, max_high hσ hl, ← mul_div_assoc]
  rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
  · have e1 : max 0 (2 * (1 * (1 + l)) / 2 - 1) = l := by
      rw [max_eq_right (by linarith)]; ring
    have e2 : max 0 (-2 * (1 * (1 + l)) / 2 - 1) = 0 := max_eq_left (by linarith)
    simp only [e1, e2, zero_mul, add_zero]
  · have e1 : max 0 (2 * (-1 * (1 + l)) / 2 - 1) = 0 := max_eq_left (by linarith)
    have e2 : max 0 (-2 * (-1 * (1 + l)) / 2 - 1) = l := by
      rw [max_eq_right (by linarith)]; ring
    simp only [e1, e2, zero_mul, zero_add]

theorem norm_place_le {r : ℝ} (hr : 0 ≤ r) {p : Plane × ℝ} (hp : p ∈ solid) :
    ‖(r * max |p.2| (1 / 2)) • p.1‖ ≤ r ∧ |(place r p).2| ≤ 1 := by
  have h1 : max |p.2| (1 / 2) ≤ 1 := max_le hp.2 (by norm_num)
  have h2 : 0 ≤ max |p.2| (1 / 2) := le_max_of_le_right (by norm_num)
  refine ⟨?_, abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr h2), mul_assoc]
  exact mul_le_of_le_one_right hr (mul_le_one₀ h1 (norm_nonneg _) hp.1)

theorem continuous_place (r : ℝ) : Continuous (place r) := by
  unfold place
  fun_prop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Handles made of the boxes `c j` and the trajectories above them. -/
structure IsHandles {d : ℕ} (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (g : M → ℝ) (b : Fin d → M)
    (c : Fin d → Plane × ℝ → M) (r : ℝ) (τ : M → ℝ) (h : Fin d → Plane × ℝ → M) : Prop
    extends IsTubes u g b c r τ where
  continuous_handle : ∀ j, ContinuousOn (h j) solid
  low : ∀ j v s, ‖v‖ ≤ 1 → |s| ≤ 1 / 2 → h j (v, s) = c j ((r / 2) • v, 2 * s)
  high : ∀ j v σ l, ‖v‖ ≤ 1 → |σ| = 1 → l ∈ Icc (0 : ℝ) 1 →
    CurveReaches u (c j ((r * (1 + l) / 2) • v, σ)) (l * τ (c j ((r * (1 + l) / 2) • v, σ)))
      (h j (v, σ * (1 + l) / 2))

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {d : ℕ} {b : Fin d → M}
  {c : Fin d → Plane × ℝ → M} {r : ℝ} {τ : M → ℝ} {h : Fin d → Plane × ℝ → M}

/-- **Handles exist.** -/
theorem IsTubes.exists_handles (hs : IsSide u g b) (ht : IsTubes u g b c r τ) :
    ∃ h, IsHandles u g b c r τ h := by
  obtain ⟨hr0, hr1⟩ := ht.radius
  have key : ∀ j, ∃ h : Plane × ℝ → M, ContinuousOn h solid ∧ ∀ p ∈ solid,
      CurveReaches u (c j (place r p)) (delay r (fun q => τ (c j q)) p) (h p) := fun j => by
    have hbox : ∀ p ∈ solid, place r p ∈ box := fun p hp =>
      ⟨(norm_place_le hr0.le hp).1.trans (hr1.trans one_le_two),
        (norm_place_le hr0.le hp).2.trans one_le_two⟩
    refine exists_flowMap hs.smooth (fun p hp => ?_) ?_ fun p hp => ?_
    · exact ((ht.continuousAt j _ (hbox p hp)).comp (continuous_place r).continuousAt)
        |>.continuousWithinAt
    · have h1 : ∀ σ : ℝ, |σ| = 1 → ContinuousOn
          (fun p : Plane × ℝ => τ (c j ((r * max |p.2| (1 / 2)) • p.1, σ))) solid := fun σ hσ =>
        (ht.continuousOn j σ hσ).comp (f := fun p : Plane × ℝ => (r * max |p.2| (1 / 2)) • p.1)
          (by fun_prop) fun p hp => mem_closedBall_zero_iff.2 (norm_place_le hr0.le hp).1
      exact ((by fun_prop : Continuous fun p : Plane × ℝ => max 0 (2 * p.2 - 1)).continuousOn.mul
        (h1 1 (by simp))).add ((by fun_prop : Continuous fun p : Plane × ℝ =>
          max 0 (-2 * p.2 - 1)).continuousOn.mul (h1 (-1) (by simp)))
    · obtain ⟨v, s⟩ := p
      rcases abs_le_half_or hp.2 with hs' | ⟨σ, l, hσ, hl, hsl⟩
      · rw [delay_low hs']
        exact ⟨_, by simpa using ht.reaches j _ 0 (hbox _ hp) (by simpa using hbox _ hp)⟩
      · obtain rfl : s = σ * (1 + l) / 2 := hsl
        have h1 := (norm_place_le hr0.le hp).1
        dsimp only at h1
        rw [max_high hσ hl.1.le, ← mul_div_assoc] at h1
        rw [delay_high hσ hl.1.le, place_high hσ hl.1.le]
        obtain ⟨h2, y, -, hy⟩ := ht.top j _ σ hσ h1
        obtain ⟨z, hz, -⟩ := exists_curveReaches_mid hy
          (s := l * τ (c j ((r * (1 + l) / 2) • v, σ))) (by
            rw [uIcc_of_le h2.le]
            exact ⟨mul_nonneg hl.1.le h2.le, mul_le_of_le_one_left h2.le hl.2⟩)
        exact ⟨z, hz⟩
  choose h hc hh using key
  refine ⟨h, ht, hc, fun j v s hv hs' => ?_, fun j v σ l hv hσ hl => ?_⟩
  · have h1 := hh j (v, s) ⟨hv, hs'.trans (by norm_num)⟩
    rw [delay_low hs', place_low hs'] at h1
    obtain ⟨C, -, h2, h3⟩ := h1
    rw [← h2, ← h3]
  · have h1 := hh j (v, σ * (1 + l) / 2) ⟨hv, by
      show |σ * (1 + l) / 2| ≤ 1
      rw [abs_div, abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [hl.1]), abs_two]
      linarith [hl.2]⟩
    rwa [delay_high hσ hl.1, place_high hσ hl.1] at h1

/-- The starting points of the tubes are near the axis. -/
theorem norm_exit_le (hr : 0 ≤ r) {v : Plane} (hv : ‖v‖ ≤ 1) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ‖(r * (1 + l) / 2) • v‖ ≤ r := by
  have h1 : 0 ≤ r * (1 + l) / 2 := by
    have := hl.1
    positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1]
  calc r * (1 + l) / 2 * ‖v‖ ≤ r * (1 + l) / 2 := mul_le_of_le_one_right h1 hv
    _ ≤ r := by nlinarith [hl.2]

theorem high_mem_solid {v : Plane} (hv : ‖v‖ ≤ 1) {σ l : ℝ} (hσ : |σ| = 1)
    (hl : l ∈ Icc (0 : ℝ) 1) : (v, σ * (1 + l) / 2) ∈ solid := by
  refine ⟨hv, ?_⟩
  rw [abs_div, abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [hl.1]), abs_two]
  linarith [hl.2]

namespace IsHandles

variable (hs : IsSide u g b) (hH : IsHandles u g b c r τ h)

include hs hH

/-- **The handles are embedded and disjoint.** -/
theorem handle_inj {j k : Fin d} {p q : Plane × ℝ} (hp : p ∈ solid) (hq : q ∈ solid)
    (he : h j p = h k q) : j = k ∧ p = q := by
  obtain ⟨hr0, hr1⟩ := hH.radius
  have hr2 : r / 2 ≠ 0 := (half_pos hr0).ne'
  have hlow : ∀ {v : Plane} {s : ℝ}, ‖v‖ ≤ 1 → |s| ≤ 1 / 2 → ‖(r / 2) • v‖ ≤ r ∧ |2 * s| ≤ 1 := by
    intro v s hv hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr0), abs_mul, abs_two]
    exact ⟨by nlinarith, by linarith⟩
  have hbox : ∀ {v : Plane} {s : ℝ}, ‖v‖ ≤ r ∧ |s| ≤ 1 → (v, s) ∈ box := fun h1 =>
    ⟨h1.1.trans (hr1.trans one_le_two), h1.2.trans one_le_two⟩
  -- a tube does not meet a box again
  have hmix : ∀ {j k : Fin d} {v v' : Plane} {s σ l : ℝ}, ‖v‖ ≤ 1 → |s| ≤ 1 / 2 → ‖v'‖ ≤ 1 →
      |σ| = 1 → l ∈ Ioc (0 : ℝ) 1 → h j (v, s) ≠ h k (v', σ * (1 + l) / 2) := by
    intro j k v v' s σ l hv hs' hv' hσ hl he
    have h1 := hH.high k v' σ l hv' hσ (Ioc_subset_Icc_self hl)
    rw [← he, hH.low j v s hv hs'] at h1
    have h2 := norm_exit_le hr0.le hv' (Ioc_subset_Icc_self hl)
    exact hH.no_return k j ((r * (1 + l) / 2) • v') σ ((r / 2) • v, 2 * s) _ hσ h2 (hlow hv hs').1
      (hlow hv hs').2 (mul_pos hl.1 (hH.top k _ σ hσ h2).1) h1
  obtain ⟨v, s⟩ := p
  obtain ⟨v', s'⟩ := q
  rcases abs_le_half_or hp.2 with h1 | ⟨σ, l, hσ, hl, e⟩ <;>
    rcases abs_le_half_or hq.2 with h1' | ⟨σ', l', hσ', hl', e'⟩
  · rw [hH.low j v s hp.1 h1, hH.low k v' s' hq.1 h1'] at he
    obtain ⟨rfl, h2⟩ := hH.inj j k _ (hbox (hlow hp.1 h1)) _ (hbox (hlow hq.1 h1')) he
    rw [Prod.mk.injEq] at h2
    exact ⟨rfl, Prod.ext (smul_right_injective _ hr2 h2.1) (mul_left_cancel₀ two_ne_zero h2.2)⟩
  · obtain rfl : s' = _ := e'
    exact absurd he (hmix hp.1 h1 hq.1 hσ' hl')
  · obtain rfl : s = _ := e
    exact absurd he.symm (hmix hq.1 h1' hp.1 hσ hl)
  · obtain rfl : s = _ := e
    obtain rfl : s' = _ := e'
    have hl1 := Ioc_subset_Icc_self hl
    have hl1' := Ioc_subset_Icc_self hl'
    have h2 := norm_exit_le hr0.le hp.1 hl1
    have h2' := norm_exit_le hr0.le hq.1 hl1'
    have h3 := hH.high j v σ l hp.1 hσ hl1
    have h3' := hH.high k v' σ' l' hq.1 hσ' hl1'
    rw [he] at h3
    have h4 := curveReaches_between hs.smooth h3.symm h3'.symm
    have h5 := curveReaches_between hs.smooth h3'.symm h3.symm
    have hτ := (hH.top j _ σ hσ h2).1
    have key : l * τ (c j ((r * (1 + l) / 2) • v, σ)) =
        l' * τ (c k ((r * (1 + l') / 2) • v', σ')) := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
      · exact hH.no_return j k ((r * (1 + l) / 2) • v) σ ((r * (1 + l') / 2) • v', σ') _ hσ h2 h2'
          hσ'.le (by linarith) h4
      · exact hH.no_return k j ((r * (1 + l') / 2) • v') σ' ((r * (1 + l) / 2) • v, σ) _ hσ' h2' h2
          hσ.le (by linarith) h5
    rw [key, sub_self] at h4
    obtain ⟨C, -, h6, h7⟩ := h4
    obtain ⟨rfl, h8⟩ := hH.inj j k _ (hbox ⟨h2, hσ.le⟩) _ (hbox ⟨h2', hσ'.le⟩) (h6.symm.trans h7)
    rw [← h8] at key
    rw [Prod.mk.injEq] at h8
    obtain ⟨h9, rfl⟩ := h8
    obtain rfl : l = l' := mul_right_cancel₀ hτ.ne' key
    have h10 : r * (1 + l) / 2 ≠ 0 := by
      have := hl.1
      positivity
    exact ⟨rfl, Prod.ext (smul_right_injective _ h10 h9) rfl⟩

/-- The trajectories in the upper parts. -/
theorem forward_high {j : Fin d} {v : Plane} {σ l t : ℝ} {y : M} (hv : ‖v‖ ≤ 1) (hσ : |σ| = 1)
    (hl : l ∈ Icc (0 : ℝ) 1) (ht : 0 < t) (hy : CurveReaches u (h j (v, σ * (1 + l) / 2)) t y) :
    ∃ l' ∈ Ioc l 1, y = h j (((1 + l) / (1 + l')) • v, σ * (1 + l') / 2) := by
  obtain ⟨hr0, -⟩ := hH.radius
  have h1 := norm_exit_le hr0.le hv hl
  obtain ⟨hτ, z, hz, hxz⟩ := hH.top j _ σ hσ h1
  have h2 := (hH.high j v σ l hv hσ hl).trans hs.smooth hy
  set T := τ (c j ((r * (1 + l) / 2) • v, σ)) with hT
  have h3 : l * T + t ≤ T := not_lt.1 fun hlt =>
    hs.top hz (sub_pos.2 hlt) (curveReaches_between hs.smooth hxz h2)
  have h4 : 0 < t / T := div_pos ht hτ
  have h5 : l + t / T ≤ 1 := by
    have := (div_le_one hτ).2 h3
    rwa [add_div, mul_div_cancel_right₀ _ hτ.ne'] at this
  refine ⟨l + t / T, ⟨by linarith, h5⟩, ?_⟩
  have h6 : 0 < 1 + (l + t / T) := by linarith [hl.1]
  have h7 : 0 ≤ 1 + l := by linarith [hl.1]
  have h8 : ‖((1 + l) / (1 + (l + t / T))) • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h7 h6.le)]
    exact mul_le_one₀ ((div_le_one h6).2 (by linarith)) (norm_nonneg v) hv
  have h9 := hH.high j _ σ (l + t / T) h8 hσ ⟨by linarith [hl.1], h5⟩
  have h10 : (r * (1 + (l + t / T)) / 2) • ((1 + l) / (1 + (l + t / T))) • v =
      (r * (1 + l) / 2) • v := by
    rw [smul_smul]
    congr 1
    clear h8 h9
    generalize 1 + (l + t / T) = m at h6 ⊢
    field_simp
  rw [h10, ← hT, add_mul, div_mul_cancel₀ _ hτ.ne'] at h9
  exact h2.eq hs.smooth h9

/-- **Trajectories do not leave the handles** and move away from their sides. -/
theorem forward {j : Fin d} {p : Plane × ℝ} {t : ℝ} {y : M} (hp : p ∈ solid) (ht : 0 < t)
    (hy : CurveReaches u (h j p) t y) : ∃ q ∈ solid, ‖q.1‖ < 1 ∧ y = h j q := by
  obtain ⟨hr0, hr1⟩ := hH.radius
  have hhigh : ∀ {v : Plane} {σ l t : ℝ} {y : M}, ‖v‖ ≤ 1 → |σ| = 1 → l ∈ Icc (0 : ℝ) 1 → 0 < t →
      CurveReaches u (h j (v, σ * (1 + l) / 2)) t y → ∃ q ∈ solid, ‖q.1‖ < 1 ∧ y = h j q := by
    intro v σ l t y hv hσ hl ht hy
    obtain ⟨l', hl', rfl⟩ := hH.forward_high hs hv hσ hl ht hy
    have h1 : 0 < 1 + l' := by linarith [hl.1, hl'.1]
    have h2 : ‖((1 + l) / (1 + l')) • v‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [hl.1]) h1.le)]
      exact (mul_le_of_le_one_right (div_nonneg (by linarith [hl.1]) h1.le) hv).trans_lt
        ((div_lt_one h1).2 (by linarith [hl'.1]))
    exact ⟨_, high_mem_solid h2.le hσ ⟨hl.1.trans hl'.1.le, hl'.2⟩, h2, rfl⟩
  obtain ⟨v, s⟩ := p
  rcases abs_le_half_or hp.2 with h1 | ⟨σ, l, hσ, hl, e⟩
  swap
  · obtain rfl : s = _ := e
    exact hhigh hp.1 hσ (Ioc_subset_Icc_self hl) ht hy
  -- the lower part is a box
  rw [hH.low j v s hp.1 h1] at hy
  have hv : ‖(r / 2) • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]
    exact mul_le_one₀ (by linarith) (norm_nonneg v) hp.1
  have h2s : |2 * s| ≤ 1 := by
    rw [abs_mul, abs_two]
    linarith
  have hbox : ∀ t', 0 ≤ t' → |Real.exp t' * (2 * s)| ≤ 1 →
      (Real.exp (-t') • (r / 2) • v, Real.exp t' * (2 * s)) ∈ box ∧ ‖Real.exp (-t') • v‖ ≤ 1 ∧
        CurveReaches u (c j ((r / 2) • v, 2 * s)) t'
          (h j (Real.exp (-t') • v, Real.exp t' * s)) := by
    intro t' ht' hle
    have he : Real.exp (-t') ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : ‖Real.exp (-t') • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_one₀ he (norm_nonneg v) hp.1
    have h4 : (Real.exp (-t') • (r / 2) • v, Real.exp t' * (2 * s)) ∈ box := by
      refine ⟨?_, hle.trans one_le_two⟩
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_one₀ he (norm_nonneg _) hv).trans one_le_two
    refine ⟨h4, h3, ?_⟩
    have h5 := hH.reaches j ((r / 2) • v, 2 * s) t' ⟨hv.trans one_le_two, h2s.trans one_le_two⟩ h4
    rw [hH.low j _ _ h3 (by
      rw [mul_left_comm, abs_mul, abs_two] at hle
      linarith), smul_comm, mul_left_comm]
    exact h5
  rcases le_or_gt |Real.exp t * (2 * s)| 1 with hle | hgt
  · obtain ⟨-, h3, h4⟩ := hbox t ht.le hle
    refine ⟨(Real.exp (-t) • v, Real.exp t * s), ⟨h3, ?_⟩, ?_, hy.eq hs.smooth h4⟩
    · rw [mul_left_comm, abs_mul, abs_two] at hle
      linarith [abs_nonneg (Real.exp t * s)]
    · rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le hp.1).trans_lt
        ((Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero)
  · -- the trajectory leaves the box through an end
    have h0 : 0 < |2 * s| := abs_pos.2 fun e => by
      rw [e, mul_zero, abs_zero] at hgt
      exact absurd hgt (by norm_num)
    set t' := -Real.log |2 * s|
    have ht' : 0 ≤ t' := neg_nonneg.2 (Real.log_nonpos h0.le h2s)
    have he : |Real.exp t' * (2 * s)| = 1 := by
      rw [abs_mul, Real.abs_exp, Real.exp_neg, Real.exp_log h0, inv_mul_cancel₀ h0.ne']
    obtain ⟨-, h3, h4⟩ := hbox t' ht' he.le
    have hlt : t' < t := by
      rw [← he, abs_mul, Real.abs_exp, abs_mul (Real.exp t), Real.abs_exp] at hgt
      exact Real.exp_lt_exp.1 (lt_of_mul_lt_mul_right hgt h0.le)
    refine hhigh (σ := Real.exp t' * (2 * s)) (l := 0) h3 he ⟨le_rfl, zero_le_one⟩
      (sub_pos.2 hlt) ?_
    rw [show Real.exp t' * (2 * s) * (1 + 0) / 2 = Real.exp t' * s by ring]
    exact curveReaches_between hs.smooth h4 hy

/-- **The open part of a handle**, without its side, is open. -/
theorem image_mem_nhds {j : Fin d} {p : Plane × ℝ} (hp : p ∈ solid) (hp1 : ‖p.1‖ < 1) :
    h j '' {q | q ∈ solid ∧ ‖q.1‖ < 1} ∈ 𝓝 (h j p) := by
  obtain ⟨hr0, -⟩ := hH.radius
  have hopen : IsOpen (h j '' (ball 0 1 ×ˢ Ioo (-1) 1)) := by
    set N : Set (Plane × ℝ) := ball 0 1 ×ˢ Ioo (-1 : ℝ) 1
    have hN : IsOpen N := isOpen_ball.prod isOpen_Ioo
    have hNs : ∀ y : N, (y : Plane × ℝ) ∈ solid := fun y =>
      ⟨(mem_ball_zero_iff.1 y.2.1).le, (abs_lt.2 y.2.2).le⟩
    rw [← Subtype.range_coe (s := N), ← range_comp]
    refine (Brouwer.isOpenMap_of_continuous_of_injective (E := Plane × ℝ)
      (F := EuclideanSpace ℝ (Fin 3)) (by simp) (H := EuclideanHalfSpace 3) (ι := fun y => y.1)
      continuous_subtype_val Subtype.val_injective (fun y => ?_)
      (fun q => ⟨chartAt (EuclideanHalfSpace 3) q, mem_chart_source _ q⟩)
      ((hH.continuous_handle j).comp_continuous continuous_subtype_val hNs)
      (fun a b e => Subtype.ext (hH.handle_inj hs (hNs a) (hNs b) e).2)).isOpen_range
    have : Nonempty N := ⟨y⟩
    exact ⟨hN.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, by simp⟩
  have hsub : h j '' (ball 0 1 ×ˢ Ioo (-1) 1) ⊆ h j '' {q | q ∈ solid ∧ ‖q.1‖ < 1} :=
    image_mono fun q hq => ⟨⟨(mem_ball_zero_iff.1 hq.1).le, (abs_lt.2 hq.2).le⟩,
      mem_ball_zero_iff.1 hq.1⟩
  obtain ⟨v, s⟩ := p
  rcases hp.2.lt_or_eq with hlt | he
  · exact mem_of_superset
      (hopen.mem_nhds ⟨(v, s), ⟨mem_ball_zero_iff.2 hp1, abs_lt.1 hlt⟩, rfl⟩) hsub
  -- at the top go back a little
  have he : |s| = 1 := he
  obtain ⟨l, hl0, hl1⟩ := exists_between (show max 0 (2 * ‖v‖ - 1) < 1 from
    max_lt one_pos (by linarith [show ‖v‖ < 1 from hp1]))
  have hl : 0 < l ∧ 2 * ‖v‖ - 1 < l := max_lt_iff.1 hl0
  have hl2 : (0 : ℝ) < 1 + l := by linarith
  have hv : ‖(2 / (1 + l)) • v‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one hl2]
    linarith
  have h1 := hH.high j v s 1 hp.1 he ⟨zero_le_one, le_rfl⟩
  have h2 := hH.high j _ s l hv.le he ⟨hl.1.le, hl1.le⟩
  rw [show (r * (1 + l) / 2) • (2 / (1 + l)) • v = r • v by
    rw [smul_smul]; congr 1; field_simp] at h2
  rw [show r * (1 + 1) / 2 = r by ring, show s * (1 + 1) / 2 = s by ring] at h1
  have hvr : ‖r • v‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    exact mul_le_of_le_one_right hr0.le hp.1
  have hτ := (hH.top j (r • v) s he hvr).1
  have h3 := curveReaches_between hs.smooth h2 h1
  set δ := 1 * τ (c j (r • v, s)) - l * τ (c j (r • v, s)) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef, ← sub_mul]
    exact mul_pos (by linarith) hτ
  set y := h j ((2 / (1 + l)) • v, s * (1 + l) / 2) with hy
  have hy1 : |g y| < 1 := by
    refine abs_lt.2 ⟨?_, (abs_le.1 (hs.abs_le y)).2.lt_of_ne fun e => hs.top e hδ h3⟩
    have h4 := hs.le (mul_nonneg hl.1.le hτ.le) h2
    have h5 := hH.pos j (r • v, s)
      ⟨hvr.trans (hH.radius.2.trans one_le_two), he.le.trans one_le_two⟩
    linarith
  have hyV : h j '' (ball 0 1 ×ˢ Ioo (-1) 1) ∈ 𝓝 y := by
    have h5 : |s * (1 + l) / 2| < 1 := by
      rw [abs_div, abs_mul, he, one_mul, abs_of_pos hl2, abs_two]
      linarith
    exact hopen.mem_nhds ⟨((2 / (1 + l)) • v, s * (1 + l) / 2),
      ⟨mem_ball_zero_iff.2 hv, abs_lt.1 h5⟩, rfl⟩
  have h4 := hs.eventually_reaches h3.symm hy1
  have : Nonempty M := ⟨y⟩
  choose! Q hQ using fun (q : M) (hq : ∃ y', CurveReaches u q (-δ) y') => hq
  obtain ⟨z, hz, hlim⟩ := exists_curveReaches_of_tendsto hs.smooth (qs := id) (h4.mono hQ)
    tendsto_id tendsto_const_nhds
  rw [← h3.symm.eq hs.smooth hz] at hlim
  filter_upwards [h4, hlim hyV] with q hq hqV
  obtain ⟨q', hq', he'⟩ := hsub hqV
  have h5 := (hQ q hq).symm
  rw [neg_neg, ← he'] at h5
  obtain ⟨q'', hq'', h6, rfl⟩ := hH.forward hs hq'.1 hδ h5
  exact ⟨q'', ⟨hq'', h6⟩, rfl⟩

end IsHandles

end Checks.Handles

end
