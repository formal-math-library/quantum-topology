import Canon.Lemmas.TopManifold.Boundary
import Canon.TopManifold.Orientation

/-!
# Charts of spaces with an orientation

The orientations of a topological space `M` in dimension `n` are defined without asking that `M` be
a manifold. For Hausdorff spaces nothing is lost: a space with an orientation has a closed boundary,
and each point off the boundary has a neighbourhood homeomorphic to `ℝⁿ`.

## Main results

* `Checks.isOpen_manifoldInterior_of_orientation`: the interior of a Hausdorff space with an
  orientation is open.
* `Checks.exists_chart_of_orientation`: each point of the interior has a neighbourhood homeomorphic
  to `ℝⁿ`.
-/

open Set Metric Topology TopManifold

namespace Checks

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- Every point of a space is a limit of points off the boundary. -/
theorem mem_closure_manifoldInterior (x : M) : x ∈ closure (manifoldInterior n M) := by
  by_cases hx : x ∈ manifoldInterior n M
  · exact subset_closure hx
  obtain ⟨_, Φ, hΦ, -⟩ : ∃ _ : NeZero n, x ∈ boundary n M := by
    simpa [manifoldInterior] using hx
  let f : ℝ → EuclideanHalfSpace n := fun t =>
    ⟨(Φ x).1 + |t| • PiLp.single 2 0 1, by simpa using add_nonneg (Φ x).2 (abs_nonneg t)⟩
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hf0 : f 0 = Φ x := Subtype.ext (by simp [f])
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  have hU' : Φ.target ∩ Φ.symm ⁻¹' U ∈ 𝓝 (f 0) := by
    rw [hf0]
    exact Filter.inter_mem (Φ.open_target.mem_nhds (Φ.map_source hΦ))
      (Φ.continuousAt_symm (Φ.map_source hΦ) (by rwa [Φ.left_inv hΦ]))
  have hU'' : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ Φ.target ∩ Φ.symm ⁻¹' U :=
    nhdsWithin_le_nhds (hf.continuousAt hU')
  obtain ⟨t, ⟨ht, htU⟩, ht0⟩ := (hU''.and self_mem_nhdsWithin).exists
  refine ⟨Φ.symm (f t), htU, fun h => ?_⟩
  have h := (mem_boundary_iff_of_mem_source Φ (Φ.map_target ht)).1 h
  rw [Φ.right_inv ht] at h
  have h' : 0 < (f t).1 0 := by
    simpa [f] using add_pos_of_nonneg_of_pos (Φ x).2 (abs_pos.2 (ne_of_gt ht0))
  exact h'.ne' h

/-- The interior of a Hausdorff space with an orientation is open. -/
theorem isOpen_manifoldInterior_of_orientation [T2Space M] (o : Orientation n M) :
    IsOpen (manifoldInterior n M) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨e, hxe, het, -⟩ := o.locally_consistent ⟨x, hx⟩
  have hK : IsCompact (Subtype.val '' (e.symm '' closedBall (e ⟨x, hx⟩) 1) : Set M) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono (het ▸ subset_univ _))).image continuous_subtype_val
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1
    (e.isOpen_image_symm_of_subset_target isOpen_ball (het ▸ subset_univ (ball (e ⟨x, hx⟩) 1)))
  refine Filter.mem_of_superset (hW.mem_nhds ?_) fun y hy => ?_
  · exact hWe.ge ⟨e ⟨x, hx⟩, mem_ball_self one_pos, e.left_inv hxe⟩
  · have h : y ∈ closure (W ∩ manifoldInterior n M) :=
      hW.inter_closure ⟨hy, mem_closure_manifoldInterior y⟩
    have h' : y ∈ (Subtype.val '' (e.symm '' closedBall (e ⟨x, hx⟩) 1) : Set M) := by
      refine closure_minimal (fun z hz => ?_) hK.isClosed h
      have hz' : (⟨z, hz.2⟩ : ↥(manifoldInterior n M)) ∈ Subtype.val ⁻¹' W := hz.1
      exact ⟨_, image_mono ball_subset_closedBall (hWe.le hz'), rfl⟩
    obtain ⟨z, -, rfl⟩ := h'
    exact @Subtype.property _ _ z

/-- In a Hausdorff space with an orientation each point off the boundary has a neighbourhood
homeomorphic to `ℝⁿ`. -/
theorem exists_chart_of_orientation [T2Space M] (o : Orientation n M) {x : M}
    (hx : x ∈ manifoldInterior n M) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source ∧ e.target = univ := by
  obtain ⟨e, hxe, het, -⟩ := o.locally_consistent ⟨x, hx⟩
  have : Nonempty ↥(manifoldInterior n M) := ⟨⟨x, hx⟩⟩
  let i := (isOpen_manifoldInterior_of_orientation o).isOpenEmbedding_subtypeVal
  refine ⟨(i.toOpenPartialHomeomorph _).symm.trans e, ?_, ?_⟩
  · have h := i.toOpenPartialHomeomorph_left_inv (x := ⟨x, hx⟩)
    exact ⟨⟨⟨x, hx⟩, mem_univ _, rfl⟩, by simpa [h] using hxe⟩
  · simp [het]

end Checks
