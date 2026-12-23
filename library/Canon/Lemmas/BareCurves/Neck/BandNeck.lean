/-
The neck of a curve with a band.
-/
import Canon.Lemmas.BareCurves.Neck.BandSections

/-!
# The neck of a curve with a band

## Main definition

* `BareCurves.Band.neck B ρ r`: the points of the curve `B.curve r` that do not come from points of
  the limit curve off the half discs of radius `ρ`.

## Main results

* `BareCurves.Band.eventually_of_mem_neck`: they are the points of the first half disc.
* `BareCurves.Band.mem_interior_or_mem_neck`, `BareCurves.Band.exists_map_eq_of_notMem_neck`: the
  neck and the limit curve off smaller half discs cover the curve.
* `BareCurves.Band.not_disjoint_of_mem_neck`: the neck is connected to the boundary.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Band

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J' : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)} (B : Band J' i t₀ u)

/-- The points of the curve with a band that do not come from points off the half discs. -/
def neck (ρ r : ℝ) : Set (B.curve r).carrier :=
  (B.map r '' (B.parts (ball 0 ρ))ᶜ)ᶜ

variable {B} {ρ δ r : ℝ} (hρ : ρ ∈ Ioc 0 B.radius) (hr : r ∈ Ioo 0 (ρ ^ 2))

section

include hρ hr

/-- Near points of the neck the curve is parametrised by the first half disc. -/
theorem eventually_of_mem_neck {q : (B.curve r).carrier} (hq : q ∈ B.neck ρ r) :
    ∀ᶠ q' in 𝓝 q, ∃ a ∈ halfDisc ρ, r < ρ * ‖a‖ ∧ B.map r (B.left a) = q' := by
  rw [neck, mem_compl_iff, B.parts_ball hρ.2] at hq
  exact B.eventually_exists_eq hr.1 hr.2 hρ hq

theorem map_left_mem_neck {a : ℂ} (ha : a ∈ halfDisc ρ) (har : r < ρ * ‖a‖) :
    B.map r (B.left a) ∈ B.neck ρ r :=
  map_left_notMem hr hρ ha har

/-- The points of the second half disc in the coordinate of the first. -/
theorem map_right_eq {b : ℂ} (hb : b ∈ halfDisc ρ) (hbr : r < ρ * ‖b‖) :
    -(r : ℂ) / b ∈ halfDisc ρ ∧ r < ρ * ‖-(r : ℂ) / b‖ ∧
      B.map r (B.left (-(r : ℂ) / b)) = B.map r (B.right b) := by
  have h0 : 0 < ‖b‖ := pos_of_mul_pos_right (hr.1.trans hbr) hρ.1.le
  have h1 := neg_div_mem_halfDisc hr.1.le hb.1 hbr
  refine ⟨h1, ?_, map_left_eq ⟨hr.1, hr.2.trans_le (pow_le_pow_left₀ hρ.1.le hρ.2 2)⟩
    ⟨h1.1, h1.2.trans_le hρ.2⟩ ⟨hb.1, hb.2.trans_le hρ.2⟩ (div_mul_cancel₀ _ (norm_pos_iff.1 h0))⟩
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le, mul_div_assoc',
    lt_div_iff₀ h0]
  exact (mul_comm r ‖b‖).trans_lt (mul_lt_mul_of_pos_right hb.2 hr.1)

theorem isOpen_neck : IsOpen (B.neck ρ r) :=
  isOpen_iff_mem_nhds.2 fun _ hq => (eventually_of_mem_neck hρ hr hq).mono
    fun _ ⟨_, ha, har, h⟩ => h ▸ map_left_mem_neck hρ hr ha har

/-- The neck is connected to the boundary. -/
theorem not_disjoint_of_mem_neck {q : (B.curve r).carrier} (hq : q ∈ B.neck ρ r) :
    ¬ Disjoint (connectedComponent q) ((𝓡∂ 2).boundary (B.curve r).carrier) := by
  obtain ⟨a, ha, har, rfl⟩ := (eventually_of_mem_neck hρ hr hq).self_of_nhds
  have hrB : r ∈ Ioo 0 (B.radius ^ 2) := ⟨hr.1, hr.2.trans_le (pow_le_pow_left₀ hρ.1.le hρ.2 2)⟩
  have h1 (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) : (‖a‖ * Complex.exp (θ * Complex.I) : ℂ) ∈
      halfDisc B.radius ∧ r < B.radius * ‖(‖a‖ * Complex.exp (θ * Complex.I) : ℂ)‖ := by
    have h1 : ‖(‖a‖ * Complex.exp (θ * Complex.I) : ℂ)‖ = ‖a‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg (norm_nonneg a) (Real.sin_nonneg_of_mem_Icc hθ)
    · exact h1.trans_lt (ha.2.trans_le hρ.2)
    · rw [h1]
      exact har.trans_le (mul_le_mul_of_nonneg_right hρ.2 (norm_nonneg a))
  have h2 : IsPreconnected ((fun θ : ℝ => B.map r (B.left (‖a‖ * Complex.exp (θ * Complex.I)))) ''
      Icc 0 Real.pi) := isPreconnected_Icc.image _ fun θ hθ =>
    (contMDiffWithinAt_map_left hrB (h1 θ hθ).1 (h1 θ hθ).2).continuousWithinAt.comp
      (f := fun θ : ℝ => (‖a‖ * Complex.exp (θ * Complex.I) : ℂ)) (by fun_prop)
        fun θ hθ => (h1 θ hθ).1
  have h3 := h1 0 ⟨le_rfl, Real.pi_pos.le⟩
  refine not_disjoint_iff.2 ⟨_, h2.subset_connectedComponent
    ⟨a.arg, ⟨Complex.arg_nonneg_iff.2 ha.1, Complex.arg_le_pi a⟩, ?_⟩
      ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, rfl⟩,
        (B.map_mem_boundary_iff r hrB _ ((left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint
          h3.1).2 h3.2)).2 ((B.isEdgeDisc_left.mem_boundary_iff _ h3.1).2 (by simp))⟩
  beta_reduce
  rw [Complex.norm_mul_exp_arg_mul_I]

end

/-- The points off smaller half discs. -/
theorem mem_interior_or_mem_neck (hρ : ρ ∈ Ioc 0 B.radius) (hδ : δ ∈ Ioo 0 ρ)
    (hr : r ∈ Ioo 0 (δ ^ 2)) {x : u.carrier} (hx : x ∈ (B.parts (ball 0 δ))ᶜ) :
    x ∈ interior (B.parts (ball 0 δ))ᶜ ∨ B.map r x ∈ B.neck ρ r := by
  have hδB : δ < B.radius := hδ.2.trans_le hρ.2
  by_cases h : x ∈ B.parts (closedBall 0 δ)
  · right
    have hr' : r ∈ Ioo 0 (ρ ^ 2) := ⟨hr.1, hr.2.trans (pow_lt_pow_left₀ hδ.2 hδ.1.le two_ne_zero)⟩
    have key {a : ℂ} (ha : a ∈ halfDisc B.radius ∩ closedBall 0 δ) (ha' : a ∉ ball 0 δ) :
        a ∈ halfDisc ρ ∧ r < ρ * ‖a‖ := by
      rw [mem_ball_zero_iff, not_lt] at ha'
      refine ⟨⟨ha.1.1, (mem_closedBall_zero_iff.1 ha.2).trans_lt hδ.2⟩, hr.2.trans_le ?_⟩
      rw [sq]
      exact mul_le_mul hδ.2.le ha' hδ.1.le (hδ.1.trans hδ.2).le
    rcases h with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · obtain ⟨h1, h2⟩ := key ha fun h => hx ((B.left_mem_parts ha.1).2 h)
      exact map_left_mem_neck hρ hr' h1 h2
    · obtain ⟨h1, h2⟩ := key ha fun h => hx ((B.right_mem_parts ha.1).2 h)
      obtain ⟨h3, h4, h5⟩ := map_right_eq hρ hr' h1 h2
      exact h5 ▸ map_left_mem_neck hρ hr' h3 h4
  · exact .inl (mem_interior.2 ⟨_, compl_subset_compl.2 (B.parts_mono ball_subset_closedBall),
      (B.isClosed_parts hδB).isOpen_compl, h⟩)

/-- The points off the neck. -/
theorem exists_map_eq_of_notMem_neck (hρ : ρ ∈ Ioc 0 B.radius) (hδ : δ ∈ Ioo 0 ρ)
    {q : (B.curve r).carrier} (hq : q ∉ B.neck ρ r) :
    ∃ x ∈ interior (B.parts (ball 0 δ))ᶜ, B.map r x = q := by
  obtain ⟨x, hx, rfl⟩ := not_not.1 hq
  exact ⟨x, mem_interior.2 ⟨_, compl_subset_compl.2 (B.parts_mono ball_subset_closedBall),
    (B.isClosed_parts (hδ.2.trans_le hρ.2)).isOpen_compl,
      fun h => hx (B.parts_mono (closedBall_subset_ball hδ.2) h)⟩, rfl⟩

/-- Points off smaller half discs that are in the neck. -/
theorem exists_of_map_mem_neck {x : u.carrier} (hx : x ∈ (B.parts (ball 0 δ))ᶜ)
    (h : B.map r x ∈ B.neck ρ r) : ∃ a ∈ halfDisc ρ, δ ≤ ‖a‖ ∧ (x = B.left a ∨ x = B.right a) := by
  rcases not_not.1 fun h1 => h ⟨x, h1, rfl⟩ with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
  refine ⟨a, ⟨ha.1.1, mem_ball_zero_iff.1 ha.2⟩, not_lt.1 fun h2 => hx ?_, by simp⟩
  exacts [(B.left_mem_parts ha.1).2 (mem_ball_zero_iff.2 h2),
    (B.right_mem_parts ha.1).2 (mem_ball_zero_iff.2 h2)]

end BareCurves.Band
