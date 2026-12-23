/-
Placing pictures whose arcs are radial near the circles.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Collared

/-!
# Placing collared pictures

Near its outer circle, a picture made by placing pictures into the holes of a picture is the picture
with the holes, and near its holes it is the pictures that are placed.

## Main results

* `BarNatan.ArcPicture.IsPlacing.eventually_outer`, `BarNatan.ArcPicture.IsPlacing.eventually_hole`
* `BarNatan.ArcPicture.IsPlacing.isCollared`: placing collared pictures makes a collared picture.
-/

open Set Metric Filter Topology

noncomputable section

namespace BarNatan

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ} {ι' : Type}

namespace HoledDisc

variable [Finite ι] (H : HoledDisc ι)

/-- The holes keep away from each other and from the outer circle. -/
theorem eventually_coord (i : ι) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ w, ‖w‖ ≤ 1 + ε →
    ‖H.coord i w‖ < 1 - ε ∧ ∀ j, j ≠ i → H.coord i w ∉ closedBall (H.centre j) (H.radius j) := by
  have hc : Continuous fun x : ℝ × ℂ => H.coord i ((1 + x.1 : ℝ) * x.2) := by
    unfold coord
    fun_prop
  have key := (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun ε w => ‖H.coord i ((1 + ε : ℝ) * w)‖ < 1 - ε ∧
      ∀ j, j ≠ i → H.coord i ((1 + ε : ℝ) * w) ∉ closedBall (H.centre j) (H.radius j))
    fun w hw => by
      have hw' : H.coord i ((1 + 0 : ℝ) * w) ∈ closedBall (H.centre i) (H.radius i) := by
        simpa [H.coord_mem_closedBall] using hw
      refine .and (hc.norm.continuousAt.eventually_lt (by fun_prop) ?_)
        (eventually_all.2 fun j => ?_)
      · simpa using H.closedBall_subset i hw'
      · by_cases hj : j = i
        · simp [hj]
        · filter_upwards [hc.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds
            (disjoint_left.1 (H.pairwise_disjoint (Ne.symm hj)) hw'))] with x hx _ using hx
  filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hε₀ w hw
  have hε₁ : 0 < 1 + ε := by linarith [mem_Ioi.1 hε₀]
  have := hε (w / (1 + ε : ℝ)) (by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hε₁.le]
    exact div_le_one_of_le₀ hw hε₁.le)
  rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hε₁.ne')] at this

/-- The points of the disc near the outer circle are on the surface. -/
theorem eventually_mem_surface : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z : ℂ, 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 →
    z ∈ H.surface := by
  filter_upwards [eventually_all.2 H.eventually_coord, self_mem_nhdsWithin] with ε h hε z hz hz'
  refine ⟨mem_closedBall_zero_iff.2 hz', fun hi => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hi
  obtain ⟨w, rfl⟩ : ∃ w, H.coord i w = z := ⟨(z - H.centre i) / (H.radius i * H.start (some i)),
    by rw [coord, mul_div_cancel₀ _ (H.radius_mul_start_ne_zero i), add_sub_cancel]⟩
  have := (H.coord_mem_closedBall i).1 (ball_subset_closedBall hi)
  linarith [(h i w (by linarith [mem_Ioi.1 hε])).1]

/-- The points near a hole are on the surface. -/
theorem eventually_coord_mem_surface : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i w, 1 ≤ ‖w‖ → ‖w‖ ≤ 1 + ε →
    H.coord i w ∈ H.surface := by
  filter_upwards [eventually_all.2 H.eventually_coord, self_mem_nhdsWithin] with ε h hε i w hw hw'
  obtain ⟨h₁, h₂⟩ := h i w hw'
  refine ⟨mem_closedBall_zero_iff.2 (by linarith [mem_Ioi.1 hε]), fun hj => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hj
  by_cases hji : j = i
  · subst hji
    rw [mem_ball, dist_coord, mul_lt_iff_lt_one_right (H.radius_pos j)] at hj
    exact hj.not_ge hw
  · exact h₂ j hji (ball_subset_closedBall hj)

end HoledDisc

namespace ArcPicture

variable {D : ArcPicture ι ks k} {E : ∀ i, ArcPicture (κ i) (ls i) (ks i)}
  {τ : (Σ i, κ i) ≃ ι'} {F : ArcPicture ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}

namespace IsPlacing

variable (h : D.IsPlacing E τ F)

include h

theorem coord_eq (c : ι') (w : ℂ) : F.coord c w = D.inHole (τ.symm c).1
    (E (τ.symm c).1).toHoledDisc ((E (τ.symm c).1).coord (τ.symm c).2 w) := by
  have h₀ := h.point_some c 0
  have h₁ := h.centre_eq c
  rw [HoledDisc.point_eq_coord, HoledDisc.point_eq_coord, Circle.exp_zero, Circle.coe_one] at h₀
  simp only [HoledDisc.coord, HoledDisc.inHole] at h₀ h₁ ⊢
  linear_combination (1 - w) * h₁ + w * h₀

/-- Near the outer circle the arcs are those of the picture with the holes. -/
theorem eventually_outer [Finite ι] : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z : ℂ, 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 →
    (z ∈ ⋃₀ F.arcs ↔ z ∈ ⋃₀ D.arcs) :=
  D.eventually_mem_surface.mono fun _ hε _ hz hz' => h.mem_sUnion_arcs_iff (hε _ hz hz')

/-- Near the holes the arcs are those of the pictures that are placed. -/
theorem eventually_hole [Finite ι] [∀ i, Finite (κ i)] : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ c w, 1 ≤ ‖w‖ →
    ‖w‖ ≤ 1 + ε → (F.coord c w ∈ ⋃₀ F.arcs ↔
      (E (τ.symm c).1).coord (τ.symm c).2 w ∈ ⋃₀ (E (τ.symm c).1).arcs) := by
  filter_upwards [eventually_all.2 fun i => (E i).eventually_coord_mem_surface] with ε hε c w hw hw'
  rw [h.coord_eq, h.inHole_mem_sUnion_arcs_iff (hε _ _ w hw hw')]

end IsPlacing

theorem IsCollared.eventually (hD : D.IsCollared) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    (∀ z : ℂ, 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 → (z ∈ ⋃₀ D.arcs ↔ z / ‖z‖ ∈ circlePoints k)) ∧
    ∀ i w, 1 ≤ ‖w‖ → ‖w‖ ≤ 1 + ε → (D.coord i w ∈ ⋃₀ D.arcs ↔ w / ‖w‖ ∈ circlePoints (ks i)) := by
  obtain ⟨ε, hε, h₁, h₂⟩ := hD.exists_collar
  filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ
  exact ⟨fun z hz => h₁ z (by linarith [hδ.2]), fun i w hw hw' => h₂ i w hw (by linarith [hδ.2])⟩

/-- **Placing collared pictures makes a collared picture.** -/
theorem IsPlacing.isCollared [Finite ι] [∀ i, Finite (κ i)] (h : D.IsPlacing E τ F)
    (hD : D.IsCollared) (hE : ∀ i, (E i).IsCollared) : F.IsCollared := by
  refine ⟨Circle.coe_injective (by simpa [HoledDisc.point, hD.start_none] using h.point_none 0), ?_⟩
  obtain ⟨ε, ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, hε⟩ := ((((h.eventually_outer.and h.eventually_hole).and
    hD.eventually).and (eventually_all.2 fun i => (hE i).eventually)).and
      self_mem_nhdsWithin).exists
  exact ⟨ε, hε, fun z hz hz' => (h₁ z hz hz').trans (h₃.1 z hz hz'),
    fun c w hw hw' => (h₂ c w hw hw').trans ((h₄ _).2 _ w hw hw')⟩

end ArcPicture

end BarNatan
