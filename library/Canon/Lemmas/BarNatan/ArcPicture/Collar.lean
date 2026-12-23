/-
A disc with holes as a retract of a neighbourhood.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Marks
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A collar of a disc with holes

Every point which is neither on the surface of a disc with holes nor the centre of a hole lies on a
unique radius of one of the circles, and is carried along it to the circle.

## Main definitions and results

* `BarNatan.HoledDisc.spoke`: the radii, prolonged off the surface.
* `BarNatan.HoledDisc.retract`: the retraction onto the surface.
* `BarNatan.HoledDisc.isPreconnected_surface`: the surface is connected.
* `BarNatan.HoledDisc.exists_isPreconnected_nhds`: it is locally connected.
-/

open Set Metric Filter Topology

noncomputable section

namespace BarNatan.HoledDisc

variable {ι : Type} (H : HoledDisc ι)

/-- The point in the direction `u` on the circle `c`, moved off the surface along its radius. -/
def spoke (c : Option ι) (u : Circle) (s : ℝ) : ℂ :=
  c.elim 0 H.centre + (c.elim (1 + s) fun i => H.radius i / (1 + s) : ℝ) * u

theorem spoke_zero (c : Option ι) (u : Circle) : H.spoke c u 0 = H.circleMap c u := by
  cases c <;> simp [spoke, circleMap]

theorem norm_spoke_none (u : Circle) {s : ℝ} (hs : 0 ≤ s) : ‖H.spoke none u s‖ = 1 + s := by
  rw [spoke, Option.elim_none, Option.elim_none, zero_add, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]

theorem norm_spoke_some (i : ι) (u : Circle) {s : ℝ} (hs : 0 ≤ s) :
    ‖H.spoke (some i) u s - H.centre i‖ = H.radius i / (1 + s) := by
  rw [spoke, Option.elim_some, Option.elim_some, add_sub_cancel_left, norm_mul, Circle.norm_coe,
    mul_one, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (H.radius_pos i).le (by linarith))]

theorem norm_spoke_some_le (i : ι) (u : Circle) {s : ℝ} (hs : 0 ≤ s) :
    ‖H.spoke (some i) u s - H.centre i‖ ≤ H.radius i := by
  rw [H.norm_spoke_some i u hs]
  exact div_le_self (H.radius_pos i).le (by linarith)

theorem mem_surface_iff {q : ℂ} :
    q ∈ H.surface ↔ ‖q‖ ≤ 1 ∧ ∀ i, H.radius i ≤ ‖q - H.centre i‖ := by
  simp [surface, dist_eq_norm]

theorem spoke_notMem_surface (c : Option ι) (u : Circle) {s : ℝ} (hs : 0 < s) :
    H.spoke c u s ∉ H.surface := by
  rw [mem_surface_iff]
  rintro ⟨h, h'⟩
  cases c with
  | none =>
    rw [H.norm_spoke_none u hs.le] at h
    linarith
  | some i =>
    refine (h' i).not_gt ?_
    rw [H.norm_spoke_some i u hs.le]
    exact div_lt_self (H.radius_pos i) (by linarith)

theorem radius_lt_of_one_le {q : ℂ} (hq : 1 ≤ ‖q‖) (i : ι) : H.radius i < ‖q - H.centre i‖ := by
  by_contra h
  have := H.closedBall_subset i (mem_closedBall_iff_norm.2 (not_lt.1 h))
  rw [mem_ball_zero_iff] at this
  linarith

theorem radius_lt_of_ne {q : ℂ} {i j : ι} (hij : j ≠ i) (hq : ‖q - H.centre i‖ ≤ H.radius i) :
    H.radius j < ‖q - H.centre j‖ := by
  by_contra h
  exact Set.disjoint_left.1 (H.pairwise_disjoint hij) (mem_closedBall_iff_norm.2 (not_lt.1 h))
    (mem_closedBall_iff_norm.2 hq)

/-- The points which are not too far from the surface. -/
def collar : Set ℂ := {q | ‖q‖ < 2 ∧ ∀ i, H.radius i / 2 < ‖q - H.centre i‖}

theorem surface_subset_collar : H.surface ⊆ H.collar := fun q hq => by
  rw [mem_surface_iff] at hq
  exact ⟨by linarith, fun i => by linarith [hq.2 i, H.radius_pos i]⟩

theorem spoke_mem_collar (c : Option ι) (u : Circle) {s : ℝ} (hs : 0 ≤ s) :
    H.spoke c u s ∈ H.collar ↔ s < 1 := by
  cases c with
  | none =>
    have h1 := H.norm_spoke_none u hs
    refine ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, fun i => ?_⟩⟩
    linarith [H.radius_lt_of_one_le (q := H.spoke none u s) (by linarith) i, H.radius_pos i]
  | some i =>
    have hr := H.radius_pos i
    have h1 := H.norm_spoke_some i u hs
    have h2 := H.norm_spoke_some_le i u hs
    have h3 := H.closedBall_subset i (mem_closedBall_iff_norm.2 h2)
    rw [mem_ball_zero_iff] at h3
    refine ⟨fun h => ?_, fun h => ⟨by linarith, fun j => ?_⟩⟩
    · have := h.2 i
      rw [h1, div_lt_div_iff_of_pos_left hr two_pos (by linarith)] at this
      linarith
    · by_cases hj : j = i
      · subst hj
        rw [h1, div_lt_div_iff_of_pos_left hr two_pos (by linarith)]
        linarith
      · linarith [H.radius_lt_of_ne hj h2, H.radius_pos j]

/-- Every point which is neither on the surface nor a centre is on a radius. -/
theorem exists_spoke {q : ℂ} (hq : q ∉ H.surface) (hc : ∀ i, q ≠ H.centre i) :
    ∃ c u, ∃ s > 0, q = H.spoke c u s := by
  by_cases h1 : 1 < ‖q‖
  · have h0 : ‖q‖ ≠ 0 := by linarith
    refine ⟨none, ⟨q / ‖q‖, ?_⟩, ‖q‖ - 1, by linarith, ?_⟩
    · simp [Submonoid.unitSphere, h0]
    · simp only [spoke, Option.elim_none, zero_add, add_sub_cancel]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0)]
  · rw [mem_surface_iff] at hq
    push Not at hq
    obtain ⟨i, hi⟩ := hq (not_lt.1 h1)
    have h0 : 0 < ‖q - H.centre i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hc i))
    refine ⟨some i, ⟨(q - H.centre i) / ‖q - H.centre i‖, ?_⟩,
      H.radius i / ‖q - H.centre i‖ - 1, ?_, ?_⟩
    · simp [Submonoid.unitSphere, h0.ne']
    · rwa [gt_iff_lt, sub_pos, one_lt_div h0]
    · simp only [spoke, Option.elim_some, add_sub_cancel]
      rw [div_div_cancel₀ (H.radius_pos i).ne',
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne'), add_sub_cancel]

theorem spoke_ne_centre (c : Option ι) (u : Circle) {s : ℝ} (hs : 0 ≤ s) (i : ι) :
    H.spoke c u s ≠ H.centre i := by
  intro h
  have h0 : ‖H.spoke c u s - H.centre i‖ = 0 := by rw [h, sub_self, norm_zero]
  have hi := H.radius_pos i
  cases c with
  | none =>
    linarith [H.radius_lt_of_one_le (q := H.spoke none u s)
      (by linarith [H.norm_spoke_none u hs]) i]
  | some j =>
    by_cases hij : i = j
    · subst hij
      exact (div_pos hi (by linarith)).ne' (H.norm_spoke_some i u hs ▸ h0)
    · linarith [H.radius_lt_of_ne hij (H.norm_spoke_some_le j u hs)]

variable {H}

theorem continuousAt_spoke {X : Type*} [TopologicalSpace X] {f : X → Circle} {g : X → ℝ} {x : X}
    {c : Option ι}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hx : 0 ≤ g x) :
    ContinuousAt (fun x => H.spoke c (f x) (g x)) x := by
  refine continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp ?_).mul
    (continuous_subtype_val.continuousAt.comp hf))
  cases c with
  | none => exact continuousAt_const.add hg
  | some i => exact continuousAt_const.div (continuousAt_const.add hg) (by linarith)

theorem ne_centre {q : ℂ} (hq : q ∈ H.collar) (i : ι) : q ≠ H.centre i := by
  rintro rfl
  have := hq.2 i
  rw [sub_self, norm_zero] at this
  linarith [H.radius_pos i]

theorem isOpen_setOf_ne_centre [Finite ι] : IsOpen {q | ∀ i, q ≠ H.centre i} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne

theorem isOpen_collar [Finite ι] : IsOpen H.collar := by
  rw [collar, ofPred_and, ofPred_forall]
  exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (by fun_prop))

variable [Fintype ι]

variable (H) in
/-- The retraction onto the surface along the radii of the circles. -/
def retract (q : ℂ) : ℂ :=
  (max 1 ‖q‖)⁻¹ * q + ∑ i, max 0 (H.radius i / ‖q - H.centre i‖ - 1) * (q - H.centre i)

theorem retract_eq {q : ℂ} (hq : q ∈ H.surface) : H.retract q = q := by
  rw [mem_surface_iff] at hq
  rw [retract, max_eq_left hq.1, Finset.sum_eq_zero fun i _ => ?_]
  · simp
  · rw [max_eq_left]
    · simp
    · rw [sub_nonpos, div_le_one ((H.radius_pos i).trans_le (hq.2 i))]
      exact hq.2 i

theorem continuousOn_retract : ContinuousOn H.retract {q | ∀ i, q ≠ H.centre i} := by
  refine ContinuousOn.add (Continuous.continuousOn ?_) (continuousOn_finsetSum _ fun i _ => ?_)
  · exact (Complex.continuous_ofReal.comp ((continuous_const.max continuous_norm).inv₀
      fun q => (zero_lt_one.trans_le (le_max_left 1 ‖q‖)).ne')).mul continuous_id
  · exact (Complex.continuous_ofReal.comp_continuousOn
      ((continuous_const.max continuous_id).comp_continuousOn ((continuousOn_const.div
        (by fun_prop) fun q (hq : ∀ i, q ≠ H.centre i) => norm_ne_zero_iff.2
          (sub_ne_zero.2 (hq i))).sub continuousOn_const))).mul (by fun_prop)

theorem continuousAt_retract {q : ℂ} (hq : q ∈ H.collar) : ContinuousAt H.retract q :=
  (continuousOn_retract.mono fun _ h => ne_centre h).continuousAt (isOpen_collar.mem_nhds hq)

variable (H) in
theorem retract_spoke (c : Option ι) (u : Circle) {s : ℝ} (hs : 0 ≤ s) :
    H.retract (H.spoke c u s) = H.circleMap c u := by
  have hs1 : ((1 + s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 + s ≠ 0)
  have hz : ∀ q i, H.radius i < ‖q - H.centre i‖ →
      ((max 0 (H.radius i / ‖q - H.centre i‖ - 1) : ℝ) : ℂ) * (q - H.centre i) = 0 := by
    intro q i h
    rw [max_eq_left, Complex.ofReal_zero, zero_mul]
    rw [sub_nonpos, div_le_one ((H.radius_pos i).trans h)]
    exact h.le
  cases c with
  | none =>
    have h1 := H.norm_spoke_none u hs
    rw [retract, Finset.sum_eq_zero fun i _ =>
      hz _ i (H.radius_lt_of_one_le (by linarith) i), h1, max_eq_right (by linarith), add_zero]
    simp only [spoke, circleMap, Option.elim_none, zero_add, Complex.ofReal_one, one_mul,
      Complex.ofReal_inv]
    rw [inv_mul_cancel_left₀ hs1]
  | some i =>
    have h2 := H.norm_spoke_some_le i u hs
    have h3 := H.closedBall_subset i (mem_closedBall_iff_norm.2 h2)
    rw [mem_ball_zero_iff] at h3
    rw [retract, Finset.sum_eq_single i (fun j _ hj => hz _ j (H.radius_lt_of_ne hj h2))
      fun h => absurd (Finset.mem_univ i) h, H.norm_spoke_some i u hs, max_eq_left h3.le,
      div_div_cancel₀ (H.radius_pos i).ne', add_sub_cancel_left, max_eq_right hs]
    simp only [spoke, circleMap, Option.elim_some, Complex.ofReal_div]
    field_simp
    push_cast
    ring

theorem spoke_ne_spoke {c c' : Option ι} {u u' : Circle} {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h : H.circleMap c u ≠ H.circleMap c' u') : H.spoke c u s ≠ H.spoke c' u' s' := fun h' => by
  have := congrArg H.retract h'
  rw [H.retract_spoke _ _ hs, H.retract_spoke _ _ hs'] at this
  exact h this

theorem retract_mem_surface {q : ℂ} (hq : ∀ i, q ≠ H.centre i) : H.retract q ∈ H.surface := by
  by_cases h : q ∈ H.surface
  · rwa [retract_eq h]
  · obtain ⟨c, u, s, hs, rfl⟩ := H.exists_spoke h hq
    rw [H.retract_spoke c u hs.le]
    exact H.range_circleMap_subset_surface c (mem_range_self u)

variable (H) in
/-- The surface is connected. -/
theorem isPreconnected_surface : IsPreconnected H.surface := by
  have h1 : IsPreconnected (range H.centre)ᶜ :=
    ((finite_range H.centre).countable.isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])).isPreconnected
  have h2 : ∀ q ∈ (range H.centre)ᶜ, ∀ i, q ≠ H.centre i := fun q hq i h => hq ⟨i, h.symm⟩
  have h3 : H.retract '' (range H.centre)ᶜ = H.surface := by
    refine Subset.antisymm (image_subset_iff.2 fun q hq => retract_mem_surface (h2 q hq))
      fun q hq => ⟨q, ?_, retract_eq hq⟩
    rintro ⟨i, rfl⟩
    exact ne_centre (H.surface_subset_collar hq) i rfl
  rw [← h3]
  exact h1.image _ (continuousOn_retract.mono h2)

/-- The points of the surface have small connected neighbourhoods. -/
theorem exists_isPreconnected_nhds {p : ℂ} (hp : p ∈ H.surface) {V : Set ℂ} (hV : V ∈ 𝓝 p) :
    ∃ S ⊆ H.surface ∩ V, IsPreconnected S ∧ S ∈ 𝓝[H.surface] p := by
  have hpc := H.surface_subset_collar hp
  have h1 : H.retract ⁻¹' V ∩ H.collar ∈ 𝓝 p := by
    refine inter_mem ((continuousAt_retract hpc).preimage_mem_nhds ?_) (isOpen_collar.mem_nhds hpc)
    rwa [retract_eq hp]
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨H.retract '' ball p δ, ?_, (convex_ball p δ).isPreconnected.image _
    fun q hq => (continuousAt_retract (h2 hq).2).continuousWithinAt, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨retract_mem_surface (ne_centre (h2 hq).2), (h2 hq).1⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds p hδ)] with q hq hq'
    exact ⟨q, hq', retract_eq hq⟩

end BarNatan.HoledDisc
