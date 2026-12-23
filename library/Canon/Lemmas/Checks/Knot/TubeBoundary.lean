/-
The boundary torus of a tube of a knot is the boundary of the tube.
-/
import Canon.Knot.Peripheral
import Canon.Lemmas.Knot.SolidTorusOpen

/-!
# The boundary torus of a tube

A tube of a knot `K` is an embedded solid torus `S¹ × D²` with core `K`, and its boundary torus is
the restriction of the embedding to `S¹ × S¹`.  In a `3`-manifold without boundary, such as the
`3`-sphere, this torus is the boundary of the tube in the ambient space, by invariance of domain:
the points of the open solid torus are interior, and a neighbourhood of a point of `S¹ × S¹` does
not fit into the solid torus.

## Main results

* `Checks.TubeBoundary.interior_range`: the interior of the tube is the open solid torus.
* `Checks.TubeBoundary.exists_homeomorph_frontier`: the boundary torus is a homeomorphism of
  `S¹ × S¹` onto the frontier of the tube.
-/

open Set Metric Topology Module

namespace Checks.TubeBoundary

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Set M} {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- The interior of an embedded solid torus in a `3`-manifold is the open solid torus. -/
theorem interior_range (hν : IsEmbedding ν) :
    interior (range ν) = ν '' {p | ‖(p.2 : ℂ)‖ < 1} := by
  refine Subset.antisymm (fun y hy => ?_) (interior_maximal (image_subset_range _ _)
    (Knot.isOpen_image_openSolidTorus_of_chartedSpace hν.continuous hν.injective))
  obtain ⟨p, rfl⟩ := interior_subset hy
  refine ⟨p, lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2.2) fun h1 => ?_, rfl⟩
  -- the inverse of the embedding, on the interior of the image, as a map to `S¹ × ℂ`
  let g : interior (range ν) → Circle × ℂ := fun x =>
    Prod.map id Subtype.val (hν.toHomeomorph.symm ⟨x, interior_subset x.2⟩)
  have hg : Continuous g := by fun_prop
  have hginj : Function.Injective g := by
    intro x x' hx
    have h2 := (Function.injective_id.prodMap Subtype.val_injective) hx
    exact Subtype.ext (congrArg (fun y : range ν => (y : M)) (hν.toHomeomorph.symm.injective h2))
  have : Nonempty (interior (range ν)) := ⟨⟨_, hy⟩⟩
  have hopen := (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3))
    (F := EuclideanSpace ℝ (Fin 1) × ℂ) (by simp [finrank_prod, Complex.finrank_real_complex])
    continuous_id Function.injective_id
    (fun x => ⟨(IsOpenEmbedding.toOpenPartialHomeomorph _
      isOpen_interior.isOpenEmbedding_subtypeVal).trans (chartAt _ x.1), by simp⟩)
    (fun q => ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) q.1).prod (OpenPartialHomeomorph.refl ℂ),
      by simp⟩) hg hginj).isOpen_range
  -- a point slightly outside the solid torus would lie in it
  have hp : (p.1, (p.2 : ℂ)) ∈ range g := by
    refine ⟨⟨ν p, hy⟩, ?_⟩
    have h2 : hν.toHomeomorph.symm ⟨ν p, interior_subset hy⟩ = p :=
      hν.toHomeomorph.symm_apply_eq.2 rfl
    change Prod.map id Subtype.val (hν.toHomeomorph.symm ⟨ν p, interior_subset hy⟩) = _
    rw [h2]
    rfl
  have hc : Continuous fun t : ℝ => (p.1, ((1 + t : ℝ) : ℂ) * (p.2 : ℂ)) := by fun_prop
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), (p.1, ((1 + t : ℝ) : ℂ) * (p.2 : ℂ)) ∈ range g :=
    hc.continuousAt.eventually_mem (hopen.mem_nhds (by simpa using hp))
  obtain ⟨t, ⟨x, hx⟩, ht⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have h3 : ‖((1 + t : ℝ) : ℂ) * (p.2 : ℂ)‖ ≤ 1 := by
    have h4 : ((hν.toHomeomorph.symm ⟨x, interior_subset x.2⟩).2 : ℂ) =
        ((1 + t : ℝ) : ℂ) * (p.2 : ℂ) := congrArg Prod.snd hx
    rw [← h4]
    exact mem_closedBall_zero_iff.1 (hν.toHomeomorph.symm ⟨x, interior_subset x.2⟩).2.2
  have ht' : 0 < t := ht
  rw [norm_mul, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h3
  linarith

variable [T2Space M]

/-- The boundary torus of a tube of a knot in a `3`-manifold is a parametrisation of the boundary
`∂N` of the tube `N` by `S¹ × S¹`: a homeomorphism of the torus onto the frontier of the tube. -/
theorem exists_homeomorph_frontier (h : Knot.IsTube K ν) :
    ∃ e : Circle × Circle ≃ₜ frontier (range ν), ∀ p, (e p : M) = h.boundaryTorus p := by
  have hfr : frontier (range ν) = range fun p => (h.boundaryTorus p : M) := by
    rw [frontier, (isCompact_range h.1.continuous).isClosed.closure_eq, interior_range h.1]
    ext y
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      have h1 : ‖(p.2 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 p.2.2)
        (not_lt.1 fun hlt => hp ⟨p, hlt, rfl⟩)
      exact ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 h1⟩), rfl⟩
    · rintro ⟨p, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro ⟨q, hq, hqp⟩
      have hq' : ‖(q.2 : ℂ)‖ < 1 := hq
      rw [h.1.injective hqp] at hq'
      exact absurd (Circle.norm_coe p.2) hq'.ne
  have hemb : IsEmbedding fun p => (h.boundaryTorus p : M) := by
    have hi : Function.Injective Knot.torusInclusion := fun p q hpq =>
      Prod.ext (congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => x.1) hpq)
        (Circle.ext (congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)) hpq))
    exact h.1.comp (Knot.torusInclusion.continuous.isClosedEmbedding hi).isEmbedding
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hfr.symm), fun p => rfl⟩

end Checks.TubeBoundary
