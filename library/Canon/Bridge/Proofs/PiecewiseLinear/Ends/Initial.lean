/-
A signed subdivision from a piecewise-affine function.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex

/-!
# A signed subdivision from a piecewise-affine function

A piecewise-affine function on a cone which is negative at the apex and positive on the base is,
after subtracting a small constant, affine on the faces of a subdivision and zero at no vertex.

## Main results

* `Canon.Ends.exists_signedSubdivision`: the signed subdivision.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K₀ : SimplicialComplex ℝ E} {v : E} {F : E → ℝ} {δ : ℝ}

/-- A piecewise-affine function on a cone, negative at the apex and positive on the base, less a
small constant is given by the vertex values of a signed subdivision. -/
theorem exists_signedSubdivision (hK₀ : IsConeOnSurface K₀ v)
    (hF : IsPiecewiseAffineOn F K₀.space) (hv : F v < 0) (hbase : ∀ y ∈ baseSet K₀ v, 0 < F y)
    (hδ : 0 < δ) :
    ∃ (K : SimplicialComplex ℝ E) (P : E → ℝ) (t : ℝ), |t| < δ ∧
      IsSignedSubdivision K₀ K v P True ∧ ∀ y ∈ K.space, vertexMap K P y = F y - t := by
  classical
  obtain ⟨K, hK, hsub, haff⟩ := exists_subdivision_affineOn hK₀.finite hF
  let V := hK.toFinset.biUnion id
  have hV : ∀ {s w}, s ∈ K.faces → w ∈ s → w ∈ V := fun {s w} hs hw ↦
    Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, hw⟩
  let low : Finset ℝ := insert δ (insert (-F v) ((V.filter (· ∈ baseSet K₀ v)).image F))
  have hlow : ∀ x ∈ low, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hδ
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact neg_pos.2 hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    exact hbase w (Finset.mem_filter.1 hw).2
  set m := low.min' ⟨δ, Finset.mem_insert_self _ _⟩
  have hm : 0 < m := hlow m (low.min'_mem _)
  obtain ⟨t, ht, htV⟩ :=
    ((Ioo_infinite (neg_lt_self hm)).sdiff (V.image F).finite_toSet).nonempty
  have htm : ∀ x ∈ low, -x < t ∧ t < x := fun x hx ↦
    ⟨by linarith [ht.1, low.min'_le x hx], by linarith [ht.2, low.min'_le x hx]⟩
  refine ⟨K, fun w ↦ F w - t, t, abs_lt.2 (htm δ (Finset.mem_insert_self _ _)),
    ⟨hK, hsub, fun s hs w hw h ↦ ?_, ?_, fun s hs w hw hwb ↦ ?_⟩, fun y hy ↦ ?_⟩
  · exact htV (Finset.mem_coe.2 (Finset.mem_image.2 ⟨w, hV hs hw, sub_eq_zero.1 h⟩))
  · linarith [(htm (-F v) (by simp [low])).1]
  · refine iff_true_intro (sub_pos.2 (htm (F w) ?_).2) |>.trans (iff_true_intro trivial).symm
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hV hs hw, hwb⟩, rfl⟩
  · obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨g, hg⟩ := haff s hs
    rw [vertexMap_eq_affine hs hys (g := g - ContinuousAffineMap.const ℝ E t) fun w hw ↦ by
      simp [hg (subset_convexHull ℝ _ hw)]]
    simp [hg hys]

end Canon.Ends
