/-
The points of an unordered tuple in a coordinate disc whose boundary contains none of them.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Basic
import Canon.Lemmas.FloerAnalysis.NICE.RegularPoints
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Canon.Lemmas.SymmetricProduct.Count

/-!
# The points of a tuple in a coordinate disc

Let the closed disc of radius `r` about `c` be contained in the target of a holomorphic chart `φ`
of a surface.  Near a tuple without points on the boundary of the disc the number of the points
inside is constant, and the symmetric functions of their coordinates are holomorphic.

## Main results

* `FloerAnalysis.GenericCurves.eventually_countP_eq`: the number of the points in the disc.
* `FloerAnalysis.GenericCurves.contMDiffAt_coefficients_ite`: the symmetric functions of the
  coordinates.
-/

open Filter Metric Set SymmetricProductSpace Topology

open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}

theorem mem_compl_image_symm_closedBall (hc : closedBall c r ⊆ φ.target) {p : S} :
    p ∈ (φ.symm '' closedBall c r)ᶜ ↔ (p ∈ φ.source → r < ‖φ p - c‖) := by
  rw [mem_compl_iff, ← not_iff_not, not_not]
  push Not
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨φ.map_target (hc hz), by rwa [φ.right_inv (hc hz), ← dist_eq_norm]⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨φ p, by rwa [mem_closedBall, dist_eq_norm], φ.left_inv h₁⟩

theorem isOpen_compl_image_symm_closedBall [T2Space S] (hc : closedBall c r ⊆ φ.target) :
    IsOpen (φ.symm '' closedBall c r)ᶜ :=
  ((isCompact_closedBall c r).image_of_continuousOn
    (φ.continuousOn_symm.mono hc)).isClosed.isOpen_compl

theorem mem_union_compl_image_symm_closedBall (hc : closedBall c r ⊆ φ.target) {p : S} :
    p ∈ φ.source ∩ φ ⁻¹' ball c r ∪ (φ.symm '' closedBall c r)ᶜ ↔
      (p ∈ φ.source → ‖φ p - c‖ ≠ r) := by
  rw [mem_union, mem_compl_image_symm_closedBall hc, mem_inter_iff, mem_preimage, mem_ball,
    dist_eq_norm, ne_iff_lt_or_gt]
  tauto

open Classical in
/-- Near a tuple without points on the boundary of the disc the number of the points in the disc
is constant. -/
theorem eventually_countP_eq [T2Space S] (hc : closedBall c r ⊆ φ.target)
    {s : SymmetricProductSpace S d} (hs : ∀ p ∈ points s, p ∈ φ.source → ‖φ p - c‖ ≠ r) :
    ∀ᶠ t in 𝓝 s, (∀ p ∈ points t, p ∈ φ.source → ‖φ p - c‖ ≠ r) ∧
      (points t).countP (fun p => p ∈ φ.source ∧ ‖φ p - c‖ < r) =
        (points s).countP fun p => p ∈ φ.source ∧ ‖φ p - c‖ < r := by
  have hU : IsOpen (φ.source ∩ φ ⁻¹' ball c r) := φ.isOpen_inter_preimage isOpen_ball
  have hV := isOpen_compl_image_symm_closedBall hc
  have h (p : S) : p ∈ φ.source ∩ φ ⁻¹' ball c r ↔ p ∈ φ.source ∧ ‖φ p - c‖ < r := by
    rw [mem_inter_iff, mem_preimage, mem_ball, dist_eq_norm]
  have hs' : ∀ p ∈ points s, p ∈ φ.source ∩ φ ⁻¹' ball c r ∪ (φ.symm '' closedBall c r)ᶜ :=
    fun p hp => (mem_union_compl_image_symm_closedBall hc).2 (hs p hp)
  filter_upwards [(isOpen_setOf_forall_mem (hU.union hV)).eventually_mem hs',
    SymmetricProductSpace.eventually_countP_eq hU hV (disjoint_left.2 fun p hp h' =>
      ((h p).1 hp).2.not_gt ((mem_compl_image_symm_closedBall hc).1 h' hp.1)) hs'] with t h₁ h₂
  simp only [h] at h₂
  exact ⟨fun p hp => (mem_union_compl_image_symm_closedBall hc).1 (h₁ p hp), h₂⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

open Classical in
/-- The symmetric functions of the coordinates of the points in the disc are holomorphic where no
point is on the boundary. -/
theorem contMDiffAt_coefficients_ite (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {s : SymmetricProductSpace S d}
    (hs : ∀ p ∈ points s, p ∈ φ.source → ‖φ p - c‖ ≠ r) (w : ℂ) :
    ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      (coefficients fun p => if p ∈ φ.source ∧ ‖φ p - c‖ < r then φ p else w) s := by
  set g : S → ℂ := fun p => if p ∈ φ.source ∧ ‖φ p - c‖ < r then φ p else w
  have hU : IsOpen (φ.source ∩ φ ⁻¹' ball c r) := φ.isOpen_inter_preimage isOpen_ball
  have hV := isOpen_compl_image_symm_closedBall hc
  have hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g
      (φ.source ∩ φ ⁻¹' ball c r ∪ (φ.symm '' closedBall c r)ᶜ) := by
    rintro p (hp | hp)
    · refine (((contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn
        (by simp)).mdifferentiableAt (φ.open_source.mem_nhds hp.1)).congr_of_eventuallyEq
          ?_ |>.mdifferentiableWithinAt
      filter_upwards [hU.mem_nhds hp] with x hx
      exact if_pos ⟨hx.1, by simpa [dist_eq_norm] using hx.2⟩
    · refine ((mdifferentiableAt_const (c := w)).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
      filter_upwards [hV.mem_nhds hp] with x hx
      exact if_neg fun h => h.2.not_gt ((mem_compl_image_symm_closedBall hc).1 hx h.1)
  obtain ⟨ψ, hψ, h⟩ := exists_mem_maximalAtlas_forall_mem_source s
  refine ((NICE.analyticAt_coefficients_comp_symm hψ (hU.union hV) hg h fun p hp =>
    (mem_union_compl_image_symm_closedBall hc).2 (hs p hp)).contDiffAt.contMDiffAt.comp s
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
        (chart_mem_atlas_symmetricProduct hψ))).contMDiffAt
          ((chart ψ).open_source.mem_nhds h))).congr_of_eventuallyEq ?_
  filter_upwards [(chart ψ).open_source.mem_nhds h] with t ht
  exact (NICE.coefficients_comp_symm g ht).symm

end FloerAnalysis.GenericCurves
