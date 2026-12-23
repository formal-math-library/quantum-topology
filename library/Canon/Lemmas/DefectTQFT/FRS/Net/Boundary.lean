/-
The boundary of a surface as a net.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Union
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The boundary as a net

* `DefectTQFT.Net.exists_star_boundary`, `DefectTQFT.Net.isNet_boundary`: near each of its points
  the boundary is a star of two rays along the boundary line, so it is a net.
* `DefectTQFT.Net.IsStar.inter_eq_of_subset`: a star containing one with as many rays is equal to
  it in the disc.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff Real

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The angles of the two halves of the boundary line. -/
def lineAngles : Fin 2 → ℝ → ℝ := fun j _ => if j = 0 then π / 2 else -(π / 2)

/-- A unit vector along the boundary line is one of the two of `lineAngles`. -/
theorem exists_lineAngles {t : ℝ} (ht : dir t 0 = 0) (ρ : ℝ) :
    ∃ j, dir (lineAngles j ρ) = dir t := by
  have hc : Real.cos t = 0 := ht
  have hs : (Real.sin t - 1) * (Real.sin t + 1) = 0 := by
    linear_combination Real.sin_sq_add_cos_sq t - (Real.cos t) * hc
  rcases mul_eq_zero.1 hs with h | h
  · refine ⟨0, ?_⟩
    ext i
    fin_cases i
    · simp [lineAngles, hc]
    · simp [lineAngles]; linarith
  · refine ⟨1, ?_⟩
    ext i
    fin_cases i
    · simp [lineAngles, hc]
    · simp [lineAngles]; linarith

/-- The boundary is a star of two rays along the line in a disc centred on it. -/
theorem exists_star_boundary (E : Disc X) (h0 : E.centre 0 = 0) :
    IsStar ((𝓡∂ 2).boundary X) E lineAngles := by
  have hline : ∀ (j : Fin 2) (ρ : ℝ), polar E.centre ρ (lineAngles j ρ) 0 = 0 := fun j ρ => by
    fin_cases j <;> simp [polar, lineAngles, h0]
  refine ⟨two_pos, fun j => continuous_const, fun j => contDiffOn_const, fun ρ _ j i hji => ?_, ?_⟩
  · have h := congrArg (fun v : Plane => v 1) hji
    fin_cases j <;> fin_cases i <;> simp [lineAngles] at h ⊢
    all_goals linarith
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨x, ⟨hxb, hx⟩, rfl⟩
      have hz0 : E.coord x 0 = 0 := (isBoundaryPoint_iff_zero E.chart hx.1).1 hxb
      obtain ⟨t, ht⟩ := exists_polar_eq E.centre (E.coord x)
      set ρ := dist (E.coord x) E.centre with hρ
      rcases (dist_nonneg (x := E.coord x) (y := E.centre)).eq_or_lt with h | h
      · exact mem_insert_iff.2 (Or.inl (dist_eq_zero.1 h.symm))
      · have hd : dir t 0 = 0 := by
          have : polar E.centre ρ t 0 = 0 := by rw [ht]; exact hz0
          simpa [polar, h0, h.ne', hρ] using this
        obtain ⟨j, hj⟩ := exists_lineAngles hd ρ
        refine mem_insert_of_mem _ (mem_iUnion.2 ⟨j, ρ, ⟨h.le, mem_closedBall.1 hx.2⟩, ?_⟩)
        exact (congrArg (fun v => E.centre + ρ • v) hj).trans ht
    · obtain ⟨hz1, hz0⟩ : dist z E.centre ≤ E.radius ∧ z 0 = 0 := by
        rcases mem_insert_iff.1 hz with rfl | hz
        · exact ⟨by rw [dist_self]; exact E.radius_pos.le, h0⟩
        · obtain ⟨j, ρ, hρ, rfl⟩ := mem_iUnion.1 hz
          exact ⟨by rw [dist_polar, abs_of_nonneg hρ.1]; exact hρ.2, hline j ρ⟩
      have ht := E.mem_target (mem_closedBall.2 hz1) (show 0 ≤ z 0 from hz0.ge)
      have hsrc : E.coord.symm z ∈ E.chart.source := E.coord_source ▸ E.coord.map_target ht
      refine ⟨E.coord.symm z, ⟨(isBoundaryPoint_iff_zero E.chart hsrc).2 ?_, hsrc, ?_⟩,
        E.coord.right_inv ht⟩
      · rw [show E.chart.extend (𝓡∂ 2) (E.coord.symm z) = z from E.coord.right_inv ht, hz0]
      · rw [mem_preimage, E.coord.right_inv ht]; exact hz1

/-- The boundary is a net. -/
theorem isNet_boundary [IsManifold (𝓡∂ 2) ∞ X] : IsNet ((𝓡∂ 2).boundary X) where
  isClosed := ModelWithCorners.isClosed_boundary (n := ∞) (M := X) (by simp)
  boundary_subset := subset_rfl
  hasStar x hx := by
    obtain ⟨E, hEc, hEcen, hEp⟩ := Disc.exists_centred
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) x)
      (mem_chart_source (EuclideanHalfSpace 2) x)
    have h0 : E.centre 0 = 0 := by
      rw [← E.isBoundaryPoint_centrePt_iff, hEp]
      exact hx
    exact ⟨E, 2, lineAngles, hEp, exists_star_boundary E h0⟩

/-- A set with a star in it that has as many rays is that star. -/
theorem IsStar.inter_eq_of_subset {n : ℕ} {G B : Set X} {E : Disc X} {θ η : Fin n → ℝ → ℝ}
    (h : IsStar G E θ) (hB : B ⊆ G) (hb : IsStar B E η) : G ∩ E.carrier = B ∩ E.carrier := by
  refine Subset.antisymm ?_ (inter_subset_inter_left _ hB)
  rintro x ⟨hxG, hx⟩
  refine ⟨(hb.mem_iff hx).2 ?_, hx⟩
  rcases mem_insert_iff.1 ((h.mem_iff hx).1 hxG) with hm | hm
  · exact mem_insert_iff.2 (Or.inl hm)
  obtain ⟨j, ρ, hρ, he⟩ := mem_iUnion.1 hm
  rcases hρ.1.eq_or_lt with h' | hρ0
  · refine mem_insert_iff.2 (Or.inl ?_)
    rw [← he]
    simp [← h']
  -- the rays of `B` at this radius are among those of `G`
  have hsub : ∀ i, ∃ k, dir (θ k ρ) = dir (η i ρ) := by
    intro i
    have hm' : polar E.centre ρ (η i ρ) ∈ rays E.centre η E.radius :=
      mem_insert_of_mem _ (mem_iUnion.2 ⟨i, ρ, hρ, rfl⟩)
    have him : polar E.centre ρ (η i ρ) ∈ E.coord '' (G ∩ E.carrier) :=
      image_mono (inter_subset_inter_left _ hB) (hb.image_eq.symm ▸ hm')
    rw [h.image_eq] at him
    obtain ⟨-, k, l, hk⟩ := (polar_mem_rays_iff hρ0).1 him
    exact ⟨k, dir_eq_dir_iff.2 ⟨l, hk⟩⟩
  choose f hf using hsub
  have hfinj : Function.Injective f := fun i i' hii => hb.separated ρ hρ
    (show dir (η i ρ) = dir (η i' ρ) by rw [← hf, ← hf, hii])
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hfinj) j
  refine mem_insert_of_mem _ (mem_iUnion.2 ⟨i, ρ, hρ, ?_⟩)
  rw [← he]
  exact congrArg (fun v => E.centre + ρ • v) (by rw [← hf i, hi])

/-- The closed disc is connected. -/
theorem Disc.isPreconnected_carrier (D : Disc X) : IsPreconnected D.carrier := by
  rw [D.carrier_eq_image]
  exact ((convex_closedBall _ _).inter (fun x hx y hy a b ha hb _ => by
    show 0 ≤ (a • x + b • y) 0
    have h1 : 0 ≤ x 0 := hx
    have h2 : 0 ≤ y 0 := hy
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith)).isPreconnected.image _ D.continuousOn_coord_symm

end

end DefectTQFT.Net
