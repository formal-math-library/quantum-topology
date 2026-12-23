/-
The stage sides of a tubed position with a parametrised solid part.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Position
import Mathlib.Analysis.Complex.Circle

/-!
# Stages

When the solid part of a tubed position is parametrised by the solid torus, continuing the chart
radially, a closed set of angles that consists of some of the arcs on which the height test is
nonpositive says which of the tubes are filled: the stage is the first piece with the solid
sectors over these angles, and its surface is the straight surface with the meridian discs
bordering them and the tubes over the other arcs.

## Main definitions

* `CyclicSurgery.TubedPosition.SolidParam`: the parametrised solid part.
* `CyclicSurgery.IsArcs`: a set of angles made up of whole arcs of the first piece.
* `CyclicSurgery.TubedPosition.SolidParam.stage`, `stageSurface`, `band`: the stage, its surface
  and the closed bands of the tubes over a set of angles.
-/

open Set Metric Topology

noncomputable section

namespace CyclicSurgery

/-- The angles at which the height test is nonpositive: those of the first piece. -/
def negAngles (n : ℕ) : Set Circle := {θ | ((θ : ℂ) ^ n).im ≤ 0}

theorem isClosed_negAngles (n : ℕ) : IsClosed (negAngles n) :=
  isClosed_le (by fun_prop) continuous_const

/-- A set of angles made up of whole arcs of the first piece. -/
structure IsArcs (n : ℕ) (A : Set Circle) : Prop where
  /-- The angles are those of the first piece. -/
  subset : A ⊆ negAngles n
  /-- The set is closed. -/
  isClosed : IsClosed A
  /-- What is left of the angles of the first piece is closed. -/
  isClosed_diff : IsClosed (negAngles n \ A)

namespace IsArcs

variable {n : ℕ} {A B : Set Circle}

/-- No arcs. -/
theorem empty (n : ℕ) : IsArcs n ∅ :=
  ⟨empty_subset _, isClosed_empty, by simpa using isClosed_negAngles n⟩

/-- Two sets of arcs together. -/
theorem union (hA : IsArcs n A) (hB : IsArcs n B) : IsArcs n (A ∪ B) :=
  ⟨union_subset hA.subset hB.subset, hA.isClosed.union hB.isClosed, by
    rw [← sdiff_inter_sdiff]
    exact hA.isClosed_diff.inter hB.isClosed_diff⟩

/-- The other arcs. -/
theorem diff (hA : IsArcs n A) : IsArcs n (negAngles n \ A) :=
  ⟨sdiff_subset, hA.isClosed_diff, by
    rw [sdiff_sdiff_cancel_left hA.subset]
    exact hA.isClosed⟩

/-- Near an angle of the set the angles of the first piece are angles of the set. -/
theorem eventually_mem_iff (hA : IsArcs n A) {θ : Circle} (hθ : θ ∈ A) :
    ∀ᶠ η in 𝓝 θ, (η ∈ A ↔ η ∈ negAngles n) :=
  Filter.eventually_of_mem (hA.isClosed_diff.isOpen_compl.mem_nhds fun h => h.2 hθ) fun _ hη =>
    ⟨fun h => hA.subset h, fun h => by_contra fun h' => hη ⟨h, h'⟩⟩

end IsArcs

/-- The radius of a height of the chart about the torus, one at height zero. -/
def radius (h : ℝ) : ℝ := (1 + max h 0) / (1 + max (-h) 0)

theorem continuous_radius : Continuous radius :=
  Continuous.div₀ (by fun_prop) (by fun_prop) fun h => by
    have : (0 : ℝ) ≤ max (-h) 0 := le_max_right _ _
    positivity

theorem radius_pos (h : ℝ) : 0 < radius h := by
  have : (0 : ℝ) ≤ max h 0 := le_max_right _ _
  have : (0 : ℝ) ≤ max (-h) 0 := le_max_right _ _
  unfold radius
  positivity

theorem radius_of_nonneg {h : ℝ} (hh : 0 ≤ h) : radius h = 1 + h := by simp [radius, hh]

theorem radius_of_nonpos {h : ℝ} (hh : h ≤ 0) : radius h = 1 / (1 - h) := by
  simp [radius, hh, ← sub_eq_add_neg]

theorem one_le_radius_iff {h : ℝ} : 1 ≤ radius h ↔ 0 ≤ h := by
  rcases le_total 0 h with hh | hh
  · simp [radius_of_nonneg hh, hh]
  · rw [radius_of_nonpos hh, le_div_iff₀ (by linarith)]
    constructor <;> intro <;> linarith

theorem radius_le_one_iff {h : ℝ} : radius h ≤ 1 ↔ h ≤ 0 := by
  rcases le_total 0 h with hh | hh
  · simp [radius_of_nonneg hh]
  · rw [radius_of_nonpos hh, div_le_iff₀ (by linarith)]
    constructor <;> intro <;> linarith

theorem exists_radius_eq {r : ℝ} (hr : 0 < r) : ∃ h, radius h = r := by
  rcases le_total 1 r with h | h
  · exact ⟨r - 1, by rw [radius_of_nonneg (by linarith)]; ring⟩
  · have h1 : 1 ≤ 1 / r := (one_le_div hr).2 h
    exact ⟨1 - 1 / r, by rw [radius_of_nonpos (by linarith)]; field_simp; ring⟩

/-- The point of the plane and the angle at a place of the chart about the torus. -/
def radial (q : (Circle × Circle) × ℝ) : ℂ × Circle := (radius q.2 • (q.1.1 : ℂ), q.1.2)

theorem continuous_radial : Continuous radial :=
  ((continuous_radius.comp continuous_snd).smul (by fun_prop)).prodMk (by fun_prop)

theorem norm_radial_fst (q : (Circle × Circle) × ℝ) : ‖(radial q).1‖ = radius q.2 := by
  simp [radial, abs_of_pos (radius_pos _), Circle.norm_coe]

theorem exists_radial_eq {x : ℂ × Circle} (hx : x.1 ≠ 0) : ∃ q, radial q = x := by
  obtain ⟨h, hh⟩ := exists_radius_eq (norm_pos_iff.2 hx)
  refine ⟨((Circle.exp x.1.arg, x.2), h), Prod.ext ?_ rfl⟩
  simp [radial, hh, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

namespace TubedPosition

variable {W : Type*} [TopologicalSpace W]

/-- The solid part as the solid torus of meridian discs, continuing the chart radially. -/
structure SolidParam (P : TubedPosition W) where
  /-- The parametrisation, with the discs at fixed angle. -/
  hat : ℂ × Circle → W
  isOpenEmbedding_hat : IsOpenEmbedding hat
  hat_radial : ∀ q, hat (radial q) = P.chart q
  hat_mem_solid : ∀ x, hat x ∈ P.solid ↔ ‖x.1‖ ≤ 1
  solid_subset : P.solid ⊆ range hat

namespace SolidParam

variable {P : TubedPosition W} (E : P.SolidParam) {A B : Set Circle} (x : ℂ × Circle)

theorem range_chart_subset : range P.chart ⊆ range E.hat := by
  rintro _ ⟨q, rfl⟩
  exact ⟨radial q, E.hat_radial q⟩

theorem hat_zero_notMem_range_chart (θ : Circle) : E.hat (0, θ) ∉ range P.chart := by
  rintro ⟨q, hq⟩
  rw [← E.hat_radial] at hq
  have h := congrArg (fun y : ℂ × Circle => ‖y.1‖) (E.isOpenEmbedding_hat.injective hq)
  rw [norm_radial_fst, norm_zero] at h
  exact (radius_pos _).ne' h

/-- A point of the parametrisation is in the first piece when it is outside the open solid torus
at an angle of the first piece. -/
theorem hat_mem_pieceOne : E.hat x ∈ P.pieceOne ↔ 1 ≤ ‖x.1‖ ∧ x.2 ∈ negAngles P.num := by
  obtain ⟨z, θ⟩ := x
  by_cases hz : z = 0
  · subst hz
    refine iff_of_false (fun h => E.hat_zero_notMem_range_chart θ (P.solid_inter ⟨?_, .inl h⟩)) ?_
    · exact (E.hat_mem_solid _).2 (by simp)
    · simp
  · obtain ⟨q, hq⟩ := exists_radial_eq (x := (z, θ)) hz
    rw [← hq, E.hat_radial, P.chart_mem_pieceOne, norm_radial_fst, one_le_radius_iff]
    rfl

/-- A point of the parametrisation is in the second piece when it is outside the open solid torus
at an angle of the second piece. -/
theorem hat_mem_pieceTwo :
    E.hat x ∈ P.pieceTwo ↔ 1 ≤ ‖x.1‖ ∧ 0 ≤ ((x.2 : ℂ) ^ P.num).im := by
  obtain ⟨z, θ⟩ := x
  by_cases hz : z = 0
  · subst hz
    refine iff_of_false (fun h => E.hat_zero_notMem_range_chart θ (P.solid_inter ⟨?_, .inr h⟩)) ?_
    · exact (E.hat_mem_solid _).2 (by simp)
    · simp
  · obtain ⟨q, hq⟩ := exists_radial_eq (x := (z, θ)) hz
    rw [← hq, E.hat_radial, P.chart_mem_pieceTwo, norm_radial_fst, one_le_radius_iff]
    rfl

/-- The straight surface in the parametrisation. -/
theorem hat_mem_surface : E.hat x ∈ P.surface ↔ 1 ≤ ‖x.1‖ ∧ ((x.2 : ℂ) ^ P.num).im = 0 := by
  rw [surface, mem_inter_iff, E.hat_mem_pieceOne, E.hat_mem_pieceTwo]
  exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.1, h.2.ge⟩⟩

/-- **The stage** with the tubes over the given angles filled: the first piece with their solid
sectors. -/
def stage (A : Set Circle) : Set W := P.pieceOne ∪ E.hat '' (closedBall 0 1 ×ˢ A)

/-- The surface of a stage: the straight surface, the meridian discs bordering the filled sectors
and the tubes over the other arcs. -/
def stageSurface (A : Set Circle) : Set W :=
  P.surface ∪ E.hat '' (sphere 0 1 ×ˢ (negAngles P.num \ A) ∪
    closedBall 0 1 ×ˢ {θ | θ ∈ A ∧ ((θ : ℂ) ^ P.num).im = 0})

/-- The closed bands of the tubes over the given angles. -/
def band (B : Set Circle) : Set W := E.hat '' (sphere 0 1 ×ˢ B)

theorem pieceOne_subset_stage : P.pieceOne ⊆ E.stage A := subset_union_left

theorem surface_subset_stageSurface : P.surface ⊆ E.stageSurface A := subset_union_left

theorem stage_mono (h : A ⊆ B) : E.stage A ⊆ E.stage B :=
  union_subset_union_right _ (image_mono (prod_mono subset_rfl h))

/-- A point of the parametrisation is in the stage at an angle of the first piece that is filled
or outside the open solid torus. -/
theorem hat_mem_stage (hA : A ⊆ negAngles P.num) :
    E.hat x ∈ E.stage A ↔ x.2 ∈ negAngles P.num ∧ (1 ≤ ‖x.1‖ ∨ x.2 ∈ A) := by
  rw [stage, mem_union, E.hat_mem_pieceOne, E.isOpenEmbedding_hat.injective.mem_set_image,
    mem_prod, mem_closedBall_zero_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨-, h⟩)
    exacts [⟨h2, .inl h1⟩, ⟨hA h, .inr h⟩]
  · rintro ⟨h2, h | h⟩
    · exact .inl ⟨h, h2⟩
    · rcases le_total 1 ‖x.1‖ with h1 | h1
      exacts [.inl ⟨h1, h2⟩, .inr ⟨h1, h⟩]

theorem hat_mem_stageSurface :
    E.hat x ∈ E.stageSurface A ↔ (1 ≤ ‖x.1‖ ∧ ((x.2 : ℂ) ^ P.num).im = 0) ∨
      (‖x.1‖ = 1 ∧ x.2 ∈ negAngles P.num \ A) ∨
      (‖x.1‖ ≤ 1 ∧ x.2 ∈ A ∧ ((x.2 : ℂ) ^ P.num).im = 0) := by
  rw [stageSurface, mem_union, E.hat_mem_surface, E.isOpenEmbedding_hat.injective.mem_set_image,
    mem_union, mem_prod, mem_prod, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
  rfl

theorem hat_mem_band : E.hat x ∈ E.band B ↔ ‖x.1‖ = 1 ∧ x.2 ∈ B := by
  rw [band, E.isOpenEmbedding_hat.injective.mem_set_image, mem_prod, mem_sphere_zero_iff_norm]

theorem mem_stage_iff_of_notMem_range {y : W} (hy : y ∉ range E.hat) :
    y ∈ E.stage A ↔ y ∈ P.pieceOne :=
  or_iff_left fun h => hy (image_subset_range _ _ h)

theorem mem_stageSurface_iff_of_notMem_range {y : W} (hy : y ∉ range E.hat) :
    y ∈ E.stageSurface A ↔ y ∈ P.surface :=
  or_iff_left fun h => hy (image_subset_range _ _ h)

theorem isClosed_stage [T2Space W] (hA : IsClosed A) : IsClosed (E.stage A) :=
  P.isClosed_pieceOne.union (((isCompact_closedBall (0 : ℂ) 1).prod hA.isCompact).image
    E.isOpenEmbedding_hat.continuous).isClosed

theorem isClosed_band [T2Space W] (hB : IsClosed B) : IsClosed (E.band B) :=
  (((isCompact_sphere (0 : ℂ) 1).prod hB.isCompact).image E.isOpenEmbedding_hat.continuous).isClosed

end SolidParam

end TubedPosition

end CyclicSurgery
