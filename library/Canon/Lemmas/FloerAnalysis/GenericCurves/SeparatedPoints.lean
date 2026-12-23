/-
The points of a tuple in disjoint open sets as functions of the tuple.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.FlatTuples

/-!
# Tuples with one point in each of several open sets

Let disjoint open sets of a Riemann surface be given. If a tuple has one point in each of them,
these points are holomorphic functions of the tuple.

## Main result

* `FloerAnalysis.GenericCurves.exists_contMDiffAt_points`: these functions.
-/

open Function Metric Set SymmetricProductSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- **The points of a tuple in disjoint open sets** are holomorphic functions of the tuple. -/
theorem exists_contMDiffAt_points {W : Fin d → Set S} (hW : ∀ i, IsOpen (W i))
    (hd : Pairwise (Disjoint on W)) : ∃ π : SymmetricProductSpace S d → Fin d → S,
      ∀ p ∈ univ.pi W, π (SymmetricProductSpace.mk p) = p ∧ ∀ i,
        ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun s => π s i) (SymmetricProductSpace.mk p) := by
  have ho : IsOpen (SymmetricProductSpace.mk '' univ.pi W) :=
    isOpenMap_mk _ (isOpen_set_pi finite_univ fun i _ => hW i)
  have h1 (s) (hs : s ∈ SymmetricProductSpace.mk '' univ.pi W) :=
    And.intro (invFunOn_eq hs) fun i => invFunOn_mem hs i trivial
  set π := invFunOn SymmetricProductSpace.mk (univ.pi W)
  clear_value π
  have h2 (s) (hs : s ∈ SymmetricProductSpace.mk '' univ.pi W) (i) (p) (hp : p ∈ points s)
      (hpi : p ∈ W i) : π s i = p := by
    rw [← (h1 s hs).1] at hp
    obtain ⟨j, rfl⟩ := mem_points_mk.1 hp
    by_contra h2
    exact disjoint_left.1 (hd (by rintro rfl; exact h2 rfl)) hpi ((h1 s hs).2 j)
  refine ⟨π, fun p hp => ⟨funext fun i =>
    h2 _ (mem_image_of_mem _ hp) i _ (mem_points_mk.2 ⟨i, rfl⟩) (hp i trivial), fun i => ?_⟩⟩
  have hs := mem_image_of_mem SymmetricProductSpace.mk hp
  generalize SymmetricProductSpace.mk p = s at hs
  set φ := chartAt ℂ (π s i)
  set c := φ (π s i)
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas _
  have hs0 : π s i ∈ φ.source := mem_chart_source ℂ _
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1
    ((φ.isOpen_inter_preimage_symm (hW i)).mem_nhds (x := c)
      ⟨φ.map_source hs0, by simpa [c, φ.left_inv hs0] using (h1 s hs).2 i⟩)
  have hrt : closedBall c r ⊆ φ.target := fun z hz => (hrW hz).1
  have h3 (p) (hp : p ∈ φ.source) (hpr : ‖φ p - c‖ ≤ r) : p ∈ W i := by
    have h3 := (hrW (mem_closedBall_iff_norm.2 hpr)).2
    rwa [mem_preimage, φ.left_inv hp] at h3
  obtain ⟨h4, h5, -⟩ := onePoint_props (d := d) hφ hrt
  have h6 : s ∈ onePoint φ c r d := by
    refine ⟨π s i, _, (congrArg points (h1 s hs).1).symm.trans (points_mk_eq_cons (π s) i), hs0,
      by simpa [c] using hr, fun q hq hqs => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hq
    by_contra! h6
    exact disjoint_left.1 (hd (Finset.ne_of_mem_erase (Finset.mem_def.2 hj))) ((h1 s hs).2 j)
      (h3 _ hqs h6)
  have h7 : (fun s => π s i) =ᶠ[𝓝 s] fun s => φ.symm (c + coordinate φ c r s) := by
    filter_upwards [ho.mem_nhds hs, h4.mem_nhds h6] with s' hs' ⟨p, t, h7, h8, h9, h10⟩
    rw [coordinate_eq h7 h8 h9 h10, add_sub_cancel, φ.left_inv h8]
    exact h2 s' hs' i p (h7 ▸ Multiset.mem_cons_self _ _) (h3 p h8 h9.le)
  have h8 : c + coordinate φ c r s ∈ φ.target := by
    obtain ⟨p, t, h7, h8, h9, h10⟩ := h6
    rw [coordinate_eq h7 h8 h9 h10, add_sub_cancel]
    exact φ.map_source h8
  exact (((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds h8)).comp s
    (contMDiffAt_const.add (h5.contMDiffAt (h4.mem_nhds h6)))).congr_of_eventuallyEq h7

end FloerAnalysis.GenericCurves
