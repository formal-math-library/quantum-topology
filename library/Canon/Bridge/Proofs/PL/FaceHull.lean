import Canon.Other.Proofs.Lemmas.Manifold.PL.Face

/-!
# Simplices inside the faces of a complex

## Main results

* `Canon.convexHull_subset_of_openFace_mem`: a simplex inside a face lies in every face that
  contains one of its inner points.
-/

open Set Geometry

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- A simplex inside a face lies in every face that contains one of its inner points. -/
theorem convexHull_subset_of_openFace_mem {s r t : Finset E} (hr : r ∈ K.faces) (ht : t ∈ K.faces)
    (hsr : (s : Set E) ⊆ convexHull ℝ (r : Set E)) {c : E} (hc : c ∈ openFace s)
    (hct : c ∈ convexHull ℝ (t : Set E)) :
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨w, hw, hw₁, rfl⟩ := hc
  have hspec : ∀ y ∈ s, (∀ v, 0 ≤ bary K v y) ∧ (∀ v, v ∉ r → bary K v y = 0) ∧
      ∑ v ∈ r, bary K v y = 1 ∧ ∑ v ∈ r, bary K v y • v = y :=
    fun y hy => bary_spec hr (hsr hy)
  set W : E → ℝ := fun v => ∑ y ∈ s, w y * bary K v y
  have hW₀ : ∀ v ∈ r, 0 ≤ W v := fun v _ =>
    Finset.sum_nonneg fun y hy => mul_nonneg (hw y hy).le ((hspec y hy).1 v)
  have hW₁ : ∑ v ∈ r, W v = 1 := by
    simp only [W]
    rw [Finset.sum_comm, ← hw₁]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.mul_sum, (hspec y hy).2.2.1, mul_one]
  have hWc : ∑ v ∈ r, W v • v = ∑ y ∈ s, w y • y := by
    simp only [W, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y hy => by rw [← Finset.smul_sum, (hspec y hy).2.2.2]
  refine convexHull_min (fun y hy => ?_) (convex_convexHull ℝ _)
  have hzero : ∀ v ∈ r, v ∉ t → bary K v y = 0 := by
    intro v hvr hvt
    have h0 : bary K v (∑ y ∈ s, w y • y) = 0 := (bary_spec ht hct).2.1 v hvt
    rw [← hWc, bary_eq hr hW₀ hW₁, if_pos hvr] at h0
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun z hz =>
      mul_nonneg (hw z hz).le ((hspec z hz).1 v)).1 h0 y hy
    exact (mul_eq_zero.1 hterm).resolve_left (hw y hy).ne'
  have hf : ∀ v ∈ r, v ∉ r.filter (· ∈ t) → bary K v y = 0 := fun v hv hv' =>
    hzero v hv fun h => hv' (Finset.mem_filter.2 ⟨hv, h⟩)
  refine convexHull_mono (s := ((r.filter (· ∈ t) : Finset E) : Set E))
    (fun z hz => (Finset.mem_filter.1 hz).2) (Finset.mem_convexHull'.2
      ⟨fun v => bary K v y, fun v _ => (hspec y hy).1 v, ?_, ?_⟩)
  · rw [Finset.sum_subset (Finset.filter_subset _ r) hf]
    exact (hspec y hy).2.2.1
  · rw [Finset.sum_subset (Finset.filter_subset _ r) fun v hv hv' => by
      beta_reduce
      rw [hf v hv hv', zero_smul]]
    exact (hspec y hy).2.2.2

end Canon
