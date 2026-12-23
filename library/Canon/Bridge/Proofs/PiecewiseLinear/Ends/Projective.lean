import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Manifold.PL.Piece
import Mathlib.Algebra.BigOperators.Field

/-!
# Projective images of polyhedra

A map which is affine divided by a positive affine function takes each simplex onto the simplex on
the images of its vertices, so when it is injective on a polyhedron the piecewise-affine map with
the same values at the vertices is a bijection onto the same image.

* `Canon.Ends.isPiecewiseAffineBijOn_projective`
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **An injective projective map of a polyhedron can be made piecewise affine.** -/
theorem isPiecewiseAffineBijOn_projective {M : SimplicialComplex ℝ E} (hM : M.faces.Finite) {q : E → F}
    (ℓ : E →ᴬ[ℝ] ℝ) (A : E →ᴬ[ℝ] F) (hℓ : ∀ x ∈ M.space, 0 < ℓ x)
    (hq : ∀ x ∈ M.space, q x = (ℓ x)⁻¹ • A x) (hinj : InjOn q M.space) :
    IsPiecewiseAffineBijOn (vertexMap M q) M.space (q '' M.space) := by
  classical
  -- weights of a point and of the point with the same image
  have key : ∀ s ∈ M.faces, ∀ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
      q (∑ v ∈ s, ((w v / ℓ v) / ∑ u ∈ s, w u / ℓ u) • v) = ∑ v ∈ s, w v • q v ∧
        (∀ v ∈ s, 0 ≤ (w v / ℓ v) / ∑ u ∈ s, w u / ℓ u) ∧
        ∑ v ∈ s, (w v / ℓ v) / ∑ u ∈ s, w u / ℓ u = 1 := by
    intro s hs w hw hw1
    have hv : ∀ v ∈ s, v ∈ M.space := fun v hv ↦
      M.convexHull_subset_space hs (subset_convexHull ℝ _ hv)
    have hS : 0 < ∑ u ∈ s, w u / ℓ u := by
      obtain ⟨u, hu, hu0⟩ : ∃ u ∈ s, 0 < w u := by
        by_contra! h
        exact absurd (Finset.sum_nonpos h) (by rw [hw1]; norm_num)
      exact Finset.sum_pos' (fun v hv' ↦ div_nonneg (hw v hv') (hℓ v (hv v hv')).le)
        ⟨u, hu, div_pos hu0 (hℓ u (hv u hu))⟩
    set μ : E → ℝ := fun v ↦ (w v / ℓ v) / ∑ u ∈ s, w u / ℓ u
    have hμ : ∀ v ∈ s, 0 ≤ μ v := fun v hv' ↦
      div_nonneg (div_nonneg (hw v hv') (hℓ v (hv v hv')).le) hS.le
    have hμ1 : ∑ v ∈ s, μ v = 1 := by rw [← Finset.sum_div, div_self hS.ne']
    have hz : ∑ v ∈ s, μ v • v ∈ convexHull ℝ (s : Set E) :=
      (convex_convexHull ℝ _).sum_mem hμ hμ1 fun v hv' ↦ subset_convexHull ℝ _ hv'
    refine ⟨?_, hμ, hμ1⟩
    rw [hq _ (M.convexHull_subset_space hs hz), affine_sum_smul ℓ hμ1, affine_sum_smul A hμ1]
    have hℓz : ∑ v ∈ s, μ v • ℓ v = (∑ u ∈ s, w u / ℓ u)⁻¹ := by
      rw [← one_mul (∑ u ∈ s, w u / ℓ u)⁻¹, ← hw1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv' ↦ ?_
      have := (hℓ v (hv v hv')).ne'
      simp only [μ, smul_eq_mul]
      field_simp
    rw [hℓz, inv_inv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv' ↦ ?_
    rw [hq v (hv v hv'), smul_smul, smul_smul]
    congr 1
    simp only [μ]
    field_simp
  have hval : ∀ s ∈ M.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      vertexMap M q x = ∑ v ∈ s, bary M v x • q v := fun s hs x hx ↦ vertexMap_eq_sum hs hx q
  -- the two maps have the same values at matched points
  have hmatch : ∀ s ∈ M.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      ∃ z ∈ convexHull ℝ (s : Set E), vertexMap M q x = q z ∧
        ∀ v ∈ s, bary M v z = (bary M v x / ℓ v) / ∑ u ∈ s, bary M u x / ℓ u := by
    intro s hs x hx
    obtain ⟨hnn, -, hsum, -⟩ := bary_spec hs hx
    obtain ⟨h1, h2, h3⟩ := key s hs (fun v ↦ bary M v x) (fun v _ ↦ hnn v) hsum
    exact ⟨_, (convex_convexHull ℝ _).sum_mem h2 h3 fun v hv ↦ subset_convexHull ℝ _ hv,
      (hval s hs x hx).trans h1.symm, fun v hv ↦ by rw [bary_eq hs h2 h3, if_pos hv]⟩
  refine ⟨isPiecewiseAffineOn_vertexMap hM q, fun x hx ↦ ?_, fun x hx y hy he ↦ ?_, ?_⟩
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨z, hz, he, -⟩ := hmatch s hs x hxs
    exact ⟨z, M.convexHull_subset_space hs hz, he.symm⟩
  · obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace M hx
    obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace M hy
    obtain ⟨z, hz, hxz, hzb⟩ := hmatch s hs x (openFace_subset_convexHull s hxs)
    obtain ⟨z', hz', hyz, hzb'⟩ := hmatch t ht y (openFace_subset_convexHull t hyt)
    have hzz : z = z' := hinj (M.convexHull_subset_space hs hz) (M.convexHull_subset_space ht hz')
      ((hxz.symm.trans he).trans hyz)
    have hpos : ∀ {s x}, s ∈ M.faces → x ∈ openFace s → ∀ v ∈ s, 0 < bary M v x :=
      fun hs hx v hv ↦ (bary_pos_iff hs hx v).2 hv
    have hopen : ∀ {s x z}, s ∈ M.faces → x ∈ openFace s → z ∈ convexHull ℝ (s : Set E) →
        (∀ v ∈ s, bary M v z = (bary M v x / ℓ v) / ∑ u ∈ s, bary M u x / ℓ u) →
        z ∈ openFace s ∧ 0 < ∑ u ∈ s, bary M u x / ℓ u := by
      intro s x z hs hx hz hb
      have hd : ∀ v ∈ s, 0 < bary M v x / ℓ v := fun v hv ↦ div_pos (hpos hs hx v hv)
        (hℓ v (M.convexHull_subset_space hs (subset_convexHull ℝ _ hv)))
      have hS := Finset.sum_pos hd (M.nonempty_of_mem_faces hs)
      obtain ⟨-, -, hsum, hzz⟩ := bary_spec hs hz
      exact ⟨⟨fun v ↦ bary M v z, fun v hv ↦ by
        show 0 < bary M v z
        rw [hb v hv]
        exact div_pos (hd v hv) hS, hsum, hzz⟩, hS⟩
    obtain ⟨hzo, hS⟩ := hopen hs hxs hz hzb
    obtain ⟨hzo', hS'⟩ := hopen ht hyt hz' hzb'
    obtain rfl := face_eq_of_mem_openFace hs ht hzo (hzz ▸ hzo')
    -- the weights are proportional with the same total
    have hprop : ∀ v ∈ s, bary M v x * ∑ u ∈ s, bary M u y / ℓ u =
        bary M v y * ∑ u ∈ s, bary M u x / ℓ u := fun v hv ↦ by
      have h := (hzb v hv).symm.trans (hzz ▸ hzb' v hv)
      have := (hℓ v (M.convexHull_subset_space hs (subset_convexHull ℝ _ hv))).ne'
      field_simp at h
      linarith
    obtain ⟨-, -, hsx, hxx⟩ := bary_spec hs (openFace_subset_convexHull s hxs)
    obtain ⟨-, -, hsy, hyy⟩ := bary_spec hs (openFace_subset_convexHull s hyt)
    have htot := Finset.sum_congr rfl hprop (s₁ := s)
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsx, hsy, one_mul, one_mul] at htot
    rw [← hxx, ← hyy]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have h := hprop v hv
    rw [htot] at h
    rw [mul_right_cancel₀ hS.ne' h]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 hz
    obtain ⟨hnn, -, hsum, hzz⟩ := bary_spec hs hzs
    have hℓs : ∀ v ∈ s, 0 < ℓ v := fun v hv ↦
      hℓ v (M.convexHull_subset_space hs (subset_convexHull ℝ _ hv))
    have hℓz := hℓ z hz
    have hℓeq : ℓ z = ∑ v ∈ s, bary M v z * ℓ v := by
      conv_lhs => rw [← hzz]
      rw [affine_sum_smul ℓ hsum]
      simp [smul_eq_mul]
    set w : E → ℝ := fun v ↦ bary M v z * ℓ v / ℓ z
    have hw : ∀ v ∈ s, 0 ≤ w v := fun v hv ↦ div_nonneg (mul_nonneg (hnn v) (hℓs v hv).le) hℓz.le
    have hw1 : ∑ v ∈ s, w v = 1 := by
      simp only [w, ← Finset.sum_div, ← hℓeq, div_self hℓz.ne']
    obtain ⟨h1, -, -⟩ := key s hs w hw hw1
    refine ⟨∑ v ∈ s, w v • v, M.convexHull_subset_space hs
      ((convex_convexHull ℝ _).sum_mem hw hw1 fun v hv ↦ subset_convexHull ℝ _ hv), ?_⟩
    rw [hval s hs _ ((convex_convexHull ℝ _).sum_mem hw hw1 fun v hv ↦ subset_convexHull ℝ _ hv),
      Finset.sum_congr rfl fun v hv ↦ by rw [bary_eq hs hw hw1, if_pos hv], ← h1]
    congr 1
    conv_rhs => rw [← hzz]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    congr 1
    have hsum' : ∑ u ∈ s, w u / ℓ u = (ℓ z)⁻¹ := by
      rw [← one_mul (ℓ z)⁻¹, ← hsum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have := (hℓs u hu).ne'
      simp only [w]
      field_simp
    have := (hℓs v hv).ne'
    rw [hsum']
    simp only [w]
    field_simp

end Canon.Ends
