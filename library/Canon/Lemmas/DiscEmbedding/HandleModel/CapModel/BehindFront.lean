/-
Filled corners and rays in the chart behind a front.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Fins
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.ChartMeet

/-!
# Behind a front

The filled corner of a pair, and the rays of its circle up to a place across it, are read by the
chart at real places behind the front of the corner there, between the two axes.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_place_of_mem_fin`: the filled corner.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_place_of_loop_ray`: the rays.
-/

open Set Metric Complex
open scoped Manifold

noncomputable section

namespace DiscEmbedding

open CapModel

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} {X₀ : ℝ}

/-- The front over a place of the filled corner. -/
theorem cornerPlaces_nonneg {s X : ℝ} (hs : s ∈ Icc (-13 / 64 : ℝ) (51 / 64)) (hX : 0 ≤ X) :
    0 ≤ (P.cornerPlaces s X).1 ∧ 0 ≤ (P.cornerPlaces s X).2 := by
  have ht := P.scale_pos.1
  refine ⟨add_nonneg (mul_nonneg ht.le (cornerFoot_nonneg _))
    (mul_nonneg hX (cos_cornerAngle_nonneg _)), add_nonneg ?_
      (mul_nonneg hX (sin_cornerAngle_nonneg _))⟩
  split_ifs with h
  · exact mul_nonneg ht.le (cornerFoot_nonneg _)
  · linarith [(P.stripPos_mem_corner ⟨hs.1, (not_le.1 h).le⟩).2]

/-- **The filled corner is behind the front.** -/
theorem exists_place_of_mem_fin (hX : 0 ≤ X₀) {y : M} (hy : y ∈ P.fin pq) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ ∃ s ∈ Icc (-13 / 64 : ℝ) (51 / 64),
      p ≤ (P.cornerPlaces s X₀).1 ∧ q ≤ (P.cornerPlaces s X₀).2 ∧
        P.quadrant pq ((p, q), 0) = y := by
  obtain ⟨⟨r, τ⟩, ⟨hr, hτ⟩, rfl⟩ := hy
  have ht := P.scale_pos.1
  have f1 := cornerFoot_nonneg τ
  have f2 := cornerFoot_nonneg (1 - τ)
  set s := (τ + 2) / 4 with hs
  have hτs : 4 * s - 2 = τ := by rw [hs]; ring
  have hc := cos_cornerAngle_nonneg τ
  have hn := sin_cornerAngle_nonneg τ
  have h1 : r * (P.scale * cornerFoot τ) ≤ P.scale * cornerFoot τ :=
    mul_le_of_le_one_left (by positivity) hr.2
  have h2 : r * (P.scale * cornerFoot (1 - τ)) ≤ P.scale * cornerFoot (1 - τ) :=
    mul_le_of_le_one_left (by positivity) hr.2
  have hle : P.scale * cornerFoot τ ≤ P.scale :=
    mul_le_of_le_one_right ht.le ((cornerFoot_le_self hτ.1).trans hτ.2)
  have hle' : P.scale * cornerFoot (1 - τ) ≤ P.scale :=
    mul_le_of_le_one_right ht.le
      ((cornerFoot_le_self (sub_nonneg.2 hτ.2)).trans (by linarith [hτ.1]))
  refine ⟨r * (P.scale * cornerFoot τ), r * (P.scale * cornerFoot (1 - τ)),
    mul_nonneg hr.1 (by positivity), mul_nonneg hr.1 (by positivity), s,
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_, ?_, ?_⟩
  · simp only [cornerPlaces, hτs]
    linarith [mul_nonneg hX hc]
  · simp only [cornerPlaces, hτs, if_pos (show 1 / 4 ≤ s by linarith [hτ.1])]
    linarith [mul_nonneg hX hn]
  · simp only [quadrant, if_pos (show r * (P.scale * cornerFoot (1 - τ)) ≤ 4 * P.scale by linarith),
      turnPhase_of_le (τ := r * (P.scale * cornerFoot τ) / P.scale)
        ((div_le_iff₀ ht).2 (by linarith)), cornerPlace, Prod.smul_mk, real_smul]
    simp

/-- **The rays of the circle up to the place are behind the front.** -/
theorem exists_place_of_loop_ray {R : ℝ} (hR : 8 * R ≤ P.scale) (hpq : pq ∈ C.pairs) (s : ℝ)
    {X : ℝ} (hX : X ∈ Icc 0 X₀) (hXR : X₀ ≤ R) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ ∃ s' ∈ Icc (-13 / 64 : ℝ) (51 / 64),
      p ≤ (P.cornerPlaces s' X₀).1 ∧ q ≤ (P.cornerPlaces s' X₀).2 ∧
        P.quadrant pq ((p, q), 0) = P.loop pq ((s : ℂ), cornerPhase * (X : ℂ)) := by
  obtain ⟨hX0, hXX⟩ := hX
  have hR0 : |(0 : ℝ)| ≤ R := by rw [abs_zero]; linarith
  obtain ⟨s', hs', he⟩ := P.exists_quadrant_eq_loop hpq hR s (X := X) (h := 0) (Y := 0)
    (by rw [abs_of_nonneg hX0]; linarith) hR0 hR0
  refine ⟨_, _, (P.cornerPlaces_nonneg hs' hX0).1, (P.cornerPlaces_nonneg hs' hX0).2, s', hs',
    (P.cornerPlaces_mono s' hXX).1, (P.cornerPlaces_mono s' hXX).2, ?_⟩
  have hA : cornerTwist (C.sign pq) s' 0 0 = 0 := by simp [cornerTwist, Complex.ext_iff]
  simp only [hA, ofReal_zero, zero_mul, add_zero] at he
  exact he

end PlumbedDiscs.CornerPlan

end DiscEmbedding
