/-
Tests for smooth cyclic branched covers along a knot.
-/
import Canon.Knot.SmoothCyclicBranchedCover
import Canon.Lemmas.BranchedCover.SphereFlattening
import Canon.Lemmas.BranchedCover.SphereSquareCover
import Canon.Lemmas.BranchedCover.SphereTwist
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.PreservesId
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Topology.BranchedCover.BranchingIndex

/-!
# Tests for `Knot.IsSmoothCyclicBranchedCover`

* The identity of the 3-sphere is the smooth 1-fold cyclic cover branched along the unknot, and
  `(z, w) ↦ (z √(1 + |w|²), w²)` is the smooth 2-fold one.
* Failing cases: a wrong number of sheets, the reversed orientation, and the angle doubling
  `(z, w) ↦ (z, w² / |w|)`, which is a cyclic branched covering but not smooth, and the
  flattening `(z, w) ↦ (z √(1 + |w|² + |w|⁴), w |w|²)`, a smooth 1-fold cyclic branched covering,
  oriented off the circle, without the smooth local model along it.
* A further failing case is the twist `(z, w) ↦ (z, w exp (i φ |z|²))`, `φ s = max 0 (1/2 - s) ^ 2`,
  a `C¹` diffeomorphism with the local model along the circle, oriented off it, but not smooth.
* The cover is connected: two copies of the 3-sphere are no cyclic cover of it, although they
  form a smooth oriented covering with the local model along the circle.
* Over the knot the cover has branching index `n`, so `n ≥ 1` and `n` is determined.
* The orientation is no choice: at most one orientation of `M` makes a given map the cover.
-/

namespace Knot

open scoped Manifold ContDiff
open Metric SphereSquareCover BranchedCover Knot.OpenBook

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

theorem carrier_sphereTubeGreatCircle :
    SphereTube.greatCircle.carrier = Sphere3.greatCircle := by
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, mem_greatCircle_iff_z₂]
  constructor
  · rintro ⟨i, t, rfl⟩
    simp [z₂, SphereTube.coe_greatCircle]
  · intro hx
    refine ⟨0, (z₁ x.1).arg, BranchedCover.sphere_ext ?_ ?_⟩
    · have hn : ‖z₁ x.1‖ = 1 := norm_z₁_eq_one ((mem_greatCircle_iff_z₂ x).2 hx)
      have hne : z₁ x.1 ≠ 0 := fun h0 => by simp [h0] at hn
      rw [SphereTube.coe_greatCircle]
      have hc : Real.cos (z₁ x.1).arg = (z₁ x.1).re := by rw [Complex.cos_arg hne, hn, div_one]
      have hs : Real.sin (z₁ x.1).arg = (z₁ x.1).im := by rw [Complex.sin_arg, hn, div_one]
      apply Complex.ext
      · rw [z₁_re, ← hc]; rfl
      · rw [z₁_im, ← hs]; rfl
    · rw [hx, SphereTube.coe_greatCircle]; simp [z₂]

theorem isSmoothCyclicBranchedCover_one_id :
    IsSmoothCyclicBranchedCover 1 SphereTube.greatCircle (Manifold.sphereOrientation 3) id := by
  rw [IsSmoothCyclicBranchedCover, carrier_sphereTubeGreatCircle]
  exact ⟨⟨Sphere3.isBranchedCoveringOverLink_id, Sphere3.isTame_greatCircle,
    Sphere3.isConnected_compl_greatCircle,
    fun x => (Sphere3.range_map_restrictPreimage_id_eq_iff x 1).2 rfl⟩, contMDiff_id,
    fun x hx => hasSmoothBranchingIndex_id hx, fun x _ =>
      (Manifold.sphereOrientation 3).preservesAt_id x⟩

theorem isSmoothCyclicBranchedCover_two_sphereSq :
    IsSmoothCyclicBranchedCover 2 SphereTube.greatCircle (Manifold.sphereOrientation 3)
      sphereSq := by
  rw [IsSmoothCyclicBranchedCover, carrier_sphereTubeGreatCircle]
  refine ⟨isCyclic_sphereSq, contMDiff_sphereSq, fun x hx => ?_, fun x hx => ?_⟩
  · exact hasSmoothBranchingIndex_sphereSq (preimage_sphereSq.subset hx)
  · exact preservesAt_sphereSq fun h => hx (preimage_sphereSq.symm.subset h)

theorem hasBranchingIndex_of_isSmoothCyclicBranchedCover {n : ℕ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsSmoothCyclicBranchedCover n K o p) {x : M} (hx : p x ∈ K.carrier) :
    0 < n ∧ HasBranchingIndex ℝ p K.carrier x n :=
  ⟨(h.2.2.1 x hx).1, (h.2.2.1 x hx).hasBranchingIndex⟩

theorem isSmoothCyclicBranchedCover_id_iff (n : ℕ) :
    IsSmoothCyclicBranchedCover n SphereTube.greatCircle (Manifold.sphereOrientation 3) id ↔
      n = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ isSmoothCyclicBranchedCover_one_id⟩
  have hx : id (crossing 0) ∈ SphereTube.greatCircle.carrier := by
    rw [carrier_sphereTubeGreatCircle]; exact crossing_zero_mem
  exact ((hasBranchingIndex_of_isSmoothCyclicBranchedCover h hx).2).unique
    (hasBranchingIndex_of_isSmoothCyclicBranchedCover isSmoothCyclicBranchedCover_one_id hx).2

theorem isSmoothCyclicBranchedCover_sphereSq_iff (n : ℕ) :
    IsSmoothCyclicBranchedCover n SphereTube.greatCircle (Manifold.sphereOrientation 3) sphereSq ↔
      n = 2 := by
  refine ⟨fun h => ?_, fun h => h ▸ isSmoothCyclicBranchedCover_two_sphereSq⟩
  have hx : sphereSq (crossing 0) ∈ SphereTube.greatCircle.carrier := by
    rw [carrier_sphereTubeGreatCircle]; exact preimage_sphereSq.symm.subset crossing_zero_mem
  exact ((hasBranchingIndex_of_isSmoothCyclicBranchedCover h hx).2).unique
    (hasBranchingIndex_of_isSmoothCyclicBranchedCover isSmoothCyclicBranchedCover_two_sphereSq
      hx).2

theorem mem_closure_preimage_compl {n : ℕ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsSmoothCyclicBranchedCover n K o p) (x : M) : x ∈ closure (p ⁻¹' K.carrierᶜ) := by
  by_cases hx : p x ∈ K.carrier
  · obtain ⟨hn, e, e', hxe, he, -, hmaps, hex, hloc, hB⟩ := h.2.2.1 x hx
    have h0 : ((0 : ℂ), (0 : ℝ)) ∈ e.target := hex ▸ e.map_source hxe
    have hc : Filter.Tendsto e.symm (nhds ((0 : ℂ), (0 : ℝ))) (nhds x) := by
      have hs := (e.toOpenPartialHomeomorph.continuousAt_symm h0).tendsto
      have he0 : e.symm ((0 : ℂ), (0 : ℝ)) = x := by rw [← hex]; exact e.left_inv hxe
      exact he0 ▸ hs
    have hf : ∃ᶠ w in nhds ((0 : ℂ), (0 : ℝ)), w.1 ≠ 0 := by
      have hz : ∃ᶠ z in nhds (0 : ℂ), z ≠ 0 :=
        (Filter.Eventually.frequently (self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).filter_mono
          nhdsWithin_le_nhds
      exact (show Filter.Tendsto (fun z : ℂ => (z, (0 : ℝ))) (nhds 0) (nhds (0, 0)) from
        (Continuous.prodMk_left (0 : ℝ)).tendsto 0).frequently hz
    rw [mem_closure_iff_frequently]
    refine hc.frequently ((hf.and_eventually (e.open_target.mem_nhds h0)).mono ?_)
    rintro w ⟨hw, hwt⟩ hK
    have hs : e.symm w ∈ e.source := e.symm.map_source hwt
    have := (hB _ (hmaps hs)).1 hK
    rw [hloc _ hs, show e (e.symm w) = w from e.right_inv hwt] at this
    exact hw (eq_zero_of_pow_eq_zero this)
  · exact subset_closure hx

/-- The orientation of the cover is no further datum: it is the lifted one. -/
theorem eq_of_isSmoothCyclicBranchedCover {n : ℕ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o o' : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsSmoothCyclicBranchedCover n K o p) (h' : IsSmoothCyclicBranchedCover n K o' p) :
    o = o' := by
  have hid : ∀ x : M, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (id : M → M) x) := fun x => by
    rw [mfderiv_id]; exact Function.bijective_id
  refine Manifold.Orientation.eq_of_preserves_id fun x =>
    Manifold.Orientation.preservesAt_of_mem_closure contMDiffAt_id (hid x) ?_
  refine closure_mono (fun y hy => ?_) (mem_closure_preimage_compl h x)
  rcases o.preservesAt_or_neg o' (hid y) with hp | hp
  · exact hp
  · have hq := Manifold.Orientation.preservesAt_neg_neg_iff.2 (h'.2.2.2 y hy)
    exact absurd (hq.comp hp ((h.2.1.mdifferentiable (by simp)) _) mdifferentiableAt_id)
      (h.2.2.2 y hy).not_neg

theorem not_isSmoothCyclicBranchedCover_neg :
    ¬ IsSmoothCyclicBranchedCover 1 SphereTube.greatCircle (-Manifold.sphereOrientation 3) id := by
  intro h
  set x := BranchedCover.axisPoint ((0 : ℂ), (0 : ℝ)) with hx0
  have hx : id x ∉ SphereTube.greatCircle.carrier := by
    rw [carrier_sphereTubeGreatCircle]
    exact fun h => z₂_axisPoint_ne_zero _ ((mem_greatCircle_iff_z₂ _).1 h)
  obtain ⟨A, hA, hA'⟩ := h.2.2.2 x hx
  obtain ⟨B, hB, hB'⟩ := (Manifold.sphereOrientation 3).preservesAt_id x
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  rw [Manifold.Orientation.neg_toFun, Orientation.map_neg] at hA'
  have h' := (Orientation.reindex_neg (R := ℝ) (M := EuclideanSpace ℝ (Fin 3)) _ _).symm.trans hA'
  exact Module.Ray.ne_neg_self _ (h'.symm.trans (congrArg _ hB'))

theorem not_isSmoothCyclicBranchedCover_polarCover :
    IsCyclicBranchedCoveringOverKnot SphereTube.greatCircle.carrier 2 Sphere3.polarCover ∧
      ∀ o, ¬ IsSmoothCyclicBranchedCover 2 SphereTube.greatCircle o Sphere3.polarCover := by
  refine ⟨?_, fun o h => not_contMDiff_polarCover h.2.1⟩
  rw [carrier_sphereTubeGreatCircle]
  exact ⟨Sphere3.isBranchedCoveringOverLink_polarCover, Sphere3.isTame_greatCircle,
    by rw [Sphere3.preimage_polarCover_compl_greatCircle]
       exact Sphere3.isConnected_compl_greatCircle,
    fun x => (Sphere3.range_map_restrictPreimage_polarCover_eq_iff x 2).2 rfl⟩

/-- The flattening is a smooth, oriented 1-fold cyclic branched covering in the topological
sense, but its differential is degenerate along the circle: it is not the smooth cover. -/
theorem not_isSmoothCyclicBranchedCover_flattenMap :
    (IsCyclicBranchedCoveringOverKnot SphereTube.greatCircle.carrier 1
        SphereFlattening.flattenMap ∧
      ContMDiff (𝓡 3) (𝓡 3) ∞ SphereFlattening.flattenMap) ∧
    ¬ IsSmoothCyclicBranchedCover 1 SphereTube.greatCircle (Manifold.sphereOrientation 3)
      SphereFlattening.flattenMap := by
  refine ⟨⟨?_, SphereFlattening.contMDiff_flattenMap⟩, fun h => ?_⟩
  · rw [carrier_sphereTubeGreatCircle]
    exact SphereFlattening.isCyclic_flatten
  · have hx : SphereFlattening.flattenMap (crossing 0) ∈ SphereTube.greatCircle.carrier := by
      rw [carrier_sphereTubeGreatCircle, mem_greatCircle_iff_z₂,
        SphereFlattening.z₂_flattenMap, (mem_greatCircle_iff_z₂ _).1 crossing_zero_mem, zero_mul]
    have hb := h.2.2.1 _ hx
    rw [carrier_sphereTubeGreatCircle] at hb
    exact SphereFlattening.not_hasSmoothBranchingIndex_flattenMap hb

/-- The twist is a cyclic branched covering of class `C¹` with the local model along the circle
and the orientation off it, but it is not smooth: it is not the smooth cover. -/
theorem not_isSmoothCyclicBranchedCover_twist :
    (IsCyclicBranchedCoveringOverKnot SphereTube.greatCircle.carrier 1 (SphereTwist.twistBy 1) ∧
      ContMDiff (𝓡 3) (𝓡 3) 1 (SphereTwist.twistBy 1)) ∧
    ¬ IsSmoothCyclicBranchedCover 1 SphereTube.greatCircle (Manifold.sphereOrientation 3)
      (SphereTwist.twistBy 1) := by
  refine ⟨⟨?_, SphereTwist.contMDiff_twistBy 1⟩,
    fun h => SphereTwist.not_contMDiff_twistBy h.2.1⟩
  rw [carrier_sphereTubeGreatCircle]
  exact SphereTwist.isCyclic_twistBy 1

/-- The cover is connected: two disjoint copies of the 3-sphere, each mapped by the identity, are
not a cyclic cover of it. -/
theorem not_isSmoothCyclicBranchedCover_sum (n : ℕ) :
    ¬ IsSmoothCyclicBranchedCover n SphereTube.greatCircle
      ((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)) (Sum.elim id id) := by
  intro h
  obtain ⟨x, hx⟩ : (SphereTube.greatCircle.carrierᶜ).Nonempty := by
    rw [carrier_sphereTubeGreatCircle]
    exact Sphere3.isConnected_compl_greatCircle.nonempty
  have hc := h.1.isConnected_preimage_compl.isPreconnected.image Sum.isLeft
    (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩).continuousOn
  exact Bool.noConfusion (hc.subsingleton ⟨Sum.inl x, hx, rfl⟩ ⟨Sum.inr x, hx, rfl⟩)

end

end Knot
