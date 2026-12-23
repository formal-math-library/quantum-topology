/-
Diffeomorphisms between open sets of space as diffeomorphisms of the directions.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SphereTransfer
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.TowerTransport

/-!
# Placements as maps of the directions

A diffeomorphism between two open sets of space that contain the outside of a compact set and are
fixed there is a diffeomorphism between two open sets of directions.

## Main definitions and results

* `FarFloer.HaydenSundberg.dirSet`.
* `FarFloer.HaydenSundberg.isDirDiffeo_sphereMap`.
-/

open Set Function Filter Knot
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The four-dimensional Euclidean space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The vectors whose direction is the point at infinity or a point of the set of space `U`. -/
def dirSet (U : Set E3) : Set E4 :=
  {u | u ≠ 0 ∧ ((sliceDir u) 3 = 1 ∨ stereoProj (sliceDir u) ∈ U)}

/-- A unit vector of `dirSet U` is the point at infinity or a point of `U`. -/
theorem mem_dirSet_iff {U : Set E3} {u : E4} (hu : ‖u‖ = 1) :
    u ∈ dirSet U ↔ u 3 = 1 ∨ ∃ x ∈ U, u = stereoInv x := by
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨fun h0 => by simp [h0] at hu, ?_⟩⟩
  · rw [sliceDir_of_norm hu] at h
    rcases eq_pole_or_stereoInv hu with h3 | ⟨x, rfl⟩
    · exact Or.inl h3
    · have hx := h.resolve_left (stereoInv_apply_three_ne_one x)
      rw [stereoProj_stereoInv] at hx
      exact Or.inr ⟨x, hx, rfl⟩
  · rw [sliceDir_of_norm hu]
    rcases h with h | ⟨x, hx, rfl⟩
    exacts [Or.inl h, Or.inr (by rwa [stereoProj_stereoInv])]

/-- An open set containing the outside of a compact set gives an open set of directions. -/
theorem isOpen_dirSet {U K : Set E3} (hU : IsOpen U) (hK : IsCompact K) (hKU : Kᶜ ⊆ U) :
    IsOpen (dirSet U) := by
  refine isOpen_iff_mem_nhds.2 fun u ⟨hu, h⟩ => ?_
  by_cases h3 : (sliceDir u) 3 = 1
  · filter_upwards [eventually_notMem_image hK hu h3, eventually_ne_nhds hu] with y hy hy0
    exact ⟨hy0, hy.imp_right fun hy' => hKU hy'⟩
  · have hc : ContinuousAt (fun y => stereoProj (sliceDir y)) u :=
      (contDiffAt_stereoProj h3).continuousAt.comp (contDiffAt_sliceDir hu).continuousAt
    filter_upwards [hc.preimage_mem_nhds (hU.mem_nhds (h.resolve_left h3)), eventually_ne_nhds hu]
      with y hy hy0
    exact ⟨hy0, Or.inr hy⟩

/-- **A diffeomorphism between open sets of space, fixed outside a compact set, gives one between
open sets of directions.** -/
theorem isDirDiffeo_sphereMap {U U' K : Set E3} (hU : IsOpen U) (hU' : IsOpen U') (hK : IsCompact K)
    (hKU : Kᶜ ⊆ U) (hKU' : Kᶜ ⊆ U') {φ φ' : E3 → E3} (hfix : ∀ x ∉ K, φ x = x ∧ φ' x = x)
    (hmap : ∀ x ∈ U, φ x ∈ U' ∧ φ' (φ x) = x ∧ ContDiffAt ℝ ∞ φ x)
    (hmap' : ∀ y ∈ U', φ' y ∈ U ∧ φ (φ' y) = y ∧ ContDiffAt ℝ ∞ φ' y) :
    IsDirDiffeo (dirSet U) (dirSet U') (sphereMap φ) (sphereMap φ') := by
  have key : ∀ {U U' : Set E3} {φ φ' : E3 → E3}, (∀ x ∉ K, φ x = x) →
      (∀ x ∈ U, φ x ∈ U' ∧ φ' (φ x) = x ∧ ContDiffAt ℝ ∞ φ x) → ∀ u, ‖u‖ = 1 → u ∈ dirSet U →
      ‖sphereMap φ u‖ = 1 ∧ sphereMap φ u ∈ dirSet U' ∧ sphereMap φ' (sphereMap φ u) = u ∧
        ContDiffAt ℝ ∞ (sphereMap φ) u := by
    intro U U' φ φ' hfix hmap u hu hmem
    rcases (mem_dirSet_iff hu).1 hmem with h | ⟨x, hx, rfl⟩
    · have h0 : u ≠ 0 := fun h0 => by simp [h0] at hu
      refine ⟨norm_sphereMap hu, ?_, by rw [sphereMap_of_pole hu h, sphereMap_of_pole hu h], ?_⟩
      · rw [sphereMap_of_pole hu h]
        exact (mem_dirSet_iff hu).2 (Or.inl h)
      · refine (contDiffAt_sliceDir h0).congr_of_eventuallyEq ?_
        filter_upwards [eventually_notMem_image hK h0 (by rwa [hu, inv_one, one_smul]),
          eventually_ne_nhds h0] with y hy hy0
        show sphereMap φ y = ‖y‖⁻¹ • y
        rw [sphereMap]
        split_ifs with h3
        · rfl
        · rw [hfix _ (hy.resolve_left h3)]
          exact stereoInv_stereoProj (norm_sliceDir hy0) h3
    · obtain ⟨a, b, c⟩ := hmap x hx
      rw [sphereMap_stereoInv]
      exact ⟨norm_coe_stereoInv _, (mem_dirSet_iff (norm_coe_stereoInv _)).2 (Or.inr ⟨_, a, rfl⟩),
        by rw [sphereMap_stereoInv, b], contDiffAt_sphereMap_stereoInv c⟩
  exact ⟨isOpen_dirSet hU hK hKU, isOpen_dirSet hU' hK hKU',
    key (fun x hx => (hfix x hx).1) hmap, key (fun x hx => (hfix x hx).2) hmap'⟩

end FarFloer.HaydenSundberg

end
