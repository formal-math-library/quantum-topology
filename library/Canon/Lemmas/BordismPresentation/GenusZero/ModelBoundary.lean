/-
The boundary circles of the model disc and of a surface parametrised by it.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Equivariance
import Canon.Lemmas.BordismPresentation.GenusZero.Param
import Canon.Lemmas.Topology.FinitePieces
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The boundary of a parametrised surface

The circles of the model disc are disjoint circles of the closed model, none meets the open
model, and in a parametrisation they go onto the boundary circles of the surface.  A collar of
outer radius `3/5` of a hole lies in the open model.

## Main results

* `BordismPresentation.GenusZero.mem_modelRegion_of_collar`: the collar of a hole.
* `BordismPresentation.GenusZero.IsParam.isInteriorPoint`: the open model goes into the interior.
* `BordismPresentation.GenusZero.IsParam.isBoundaryCircle`: circles go onto boundary circles.
-/

open scoped Manifold ContDiff
open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

variable {k : ℕ}

/-- A collar of outer radius `3/5` of a hole lies in the open model. -/
theorem mem_modelRegion_of_collar (hk : 2 ≤ k) {j : ℕ} (hj : j < k) {z : ℂ}
    (h1 : 1 / 2 < ‖z - holeCentre k j‖) (h2 : ‖z - holeCentre k j‖ ≤ 3 / 5) :
    z ∈ modelRegion k := by
  refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
  · linarith [norm_le_norm_sub_add z (holeCentre k j), norm_holeCentre_le hj, sub_le_nodeRadius hk]
  · obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 h
    obtain ⟨i, -, rfl⟩ := mem_holeCentres.1 ha
    rw [mem_closedBall, dist_eq_norm] at hza
    rcases eq_or_ne i j with rfl | hij
    · linarith
    · have := norm_sub_le_norm_sub_add_norm_sub (holeCentre k i) z (holeCentre k j)
      rw [norm_sub_rev _ z] at this
      linarith [two_le_norm_holeCentre_sub (k := k) hij]

/-- A circle of the model is the outer circle or the circle of a hole. -/
theorem mem_modelCircles {C : Set ℂ} :
    C ∈ modelCircles k ↔
      C = sphere 0 (nodeRadius k) ∨ ∃ i < k, C = sphere (holeCentre k i) (1 / 2) := by
  simp only [modelCircles, Planar.circles, mem_insert_iff, mem_image, Finset.mem_coe,
    mem_holeCentres]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩

/-- The circle of a hole is a circle of the model. -/
theorem holeCircle_mem_modelCircles {i : ℕ} (hi : i < k) :
    sphere (holeCentre k i) (1 / 2) ∈ modelCircles k :=
  mem_modelCircles.2 (Or.inr ⟨i, hi, rfl⟩)

/-- The circles of the model lie in the closed model. -/
theorem circle_subset_modelDisc (hk : 2 ≤ k) {C : Set ℂ} (hC : C ∈ modelCircles k) :
    C ⊆ modelDisc k :=
  (modelDisc_eq k hk).1 ▸ (subset_sUnion_of_mem hC).trans subset_union_right

/-- Different circles of the model are disjoint. -/
theorem disjoint_modelCircles (hk : 2 ≤ k) {C C' : Set ℂ} (hC : C ∈ modelCircles k)
    (hC' : C' ∈ modelCircles k) (h : C ≠ C') : Disjoint C C' := by
  have hR := sub_le_nodeRadius hk
  have key : ∀ i < k, ∀ z ∈ sphere (holeCentre k i) (1 / 2), ‖z‖ < nodeRadius k :=
    fun i hi z hz => by
    linarith [norm_le_norm_sub_add z (holeCentre k i), norm_holeCentre_le hi,
      mem_sphere_iff_norm.1 hz]
  refine disjoint_left.2 fun z hz hz' => ?_
  rcases mem_modelCircles.1 hC with rfl | ⟨i, hi, rfl⟩ <;>
    rcases mem_modelCircles.1 hC' with rfl | ⟨l, hl, rfl⟩
  · exact h rfl
  · exact (key l hl z hz').ne (mem_sphere_zero_iff_norm.1 hz)
  · exact (key i hi z hz).ne (mem_sphere_zero_iff_norm.1 hz')
  · have hil : i ≠ l := fun e => h (by rw [e])
    have h' := norm_sub_le_norm_sub_add_norm_sub (holeCentre k i) z (holeCentre k l)
    rw [norm_sub_rev _ z] at h'
    linarith [two_le_norm_holeCentre_sub (k := k) hil, mem_sphere_iff_norm.1 hz,
      mem_sphere_iff_norm.1 hz']

/-! ### Parametrised surfaces -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {Φ : ℂ → S}

omit [FiniteDimensional ℝ E] in
/-- A parametrisation sends the open model into the interior. -/
theorem IsParam.isInteriorPoint (hP : IsParam X k Φ) (hk : 2 ≤ k) {z : ℂ}
    (hz : z ∈ modelRegion k) : I.IsInteriorPoint (Φ z) := by
  by_contra hb
  exact (hP.apply_mem_boundary_iff hk (modelRegion_subset_modelDisc hz)).1
    ((I.isBoundaryPoint_iff_not_isInteriorPoint _).2 hb) hz

omit [FiniteDimensional ℝ E] in
/-- A parametrisation carries the circles of the model onto boundary circles. -/
theorem IsParam.isBoundaryCircle [T2Space S] (hP : IsParam X k Φ) (hk : 2 ≤ k) {C : Set ℂ}
    (hC : C ∈ modelCircles k) : IsBoundaryCircle I (Φ '' C) := by
  have hsph : ∀ D ∈ modelCircles k, ∃ (c : ℂ) (r : ℝ), 0 ≤ r ∧ D = sphere c r := fun D hD => by
    rcases mem_modelCircles.1 hD with rfl | ⟨i, -, rfl⟩
    · exact ⟨0, _, (nodeRadius_pos (by omega)).le, rfl⟩
    · exact ⟨_, _, by norm_num, rfl⟩
  have hconn : IsConnected (Φ '' C) := by
    obtain ⟨c, r, hr, rfl⟩ := hsph C hC
    exact (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) c
      hr).image _ (hP.continuousOn.mono (circle_subset_modelDisc hk hC))
  obtain ⟨x, hx⟩ := hconn.nonempty
  have hxb : x ∈ I.boundary S := hP.boundary_eq ▸ image_mono (subset_sUnion_of_mem hC) hx
  refine ⟨x, hxb, subset_antisymm ?_ ?_⟩
  · refine hconn.isPreconnected.subset_connectedComponentIn hx ?_
    rw [hP.boundary_eq]
    exact image_mono (subset_sUnion_of_mem hC)
  · have hfin : (modelCircles k).Finite := ((Finset.finite_toSet _).image _).insert _
    have := hfin.to_subtype
    refine FinitePieces.subset_of_inter_nonempty (C := fun D : modelCircles k => Φ '' D)
      (fun D => ?_) (fun D D' hDD' => ?_) isPreconnected_connectedComponentIn ?_ (i := ⟨C, hC⟩)
      ⟨x, mem_connectedComponentIn hxb, hx⟩
    · obtain ⟨c, r, -, he⟩ := hsph D D.2
      exact ((he ▸ isCompact_sphere c r).image_of_continuousOn
        (hP.continuousOn.mono (circle_subset_modelDisc hk D.2))).isClosed
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
      exact disjoint_left.1 (disjoint_modelCircles hk D.2 D'.2 fun e => hDD' (Subtype.ext e)) hz
        (hP.injOn (circle_subset_modelDisc hk D'.2 hw) (circle_subset_modelDisc hk D.2 hz) he ▸ hw)
    · intro y hy
      have hyb := connectedComponentIn_subset _ _ hy
      rw [hP.boundary_eq, image_sUnion] at hyb
      obtain ⟨_, ⟨D, hD, rfl⟩, hyD⟩ := hyb
      exact mem_iUnion.2 ⟨⟨D, hD⟩, hyD⟩

end BordismPresentation.GenusZero
