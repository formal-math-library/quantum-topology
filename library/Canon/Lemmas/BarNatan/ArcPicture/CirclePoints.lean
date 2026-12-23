/-
The regions at the points of the circles of a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Invariance

/-!
# The regions at the points of the circles

Between two neighbouring marked points a circle borders one region, so that the region of every
point of a circle is known from the record of the picture.

## Main results

* `BarNatan.ArcPicture.IsNumbering.exists_region`: corresponding points of the circles of two
  pictures with one record lie in regions with the same number.
-/

open Set Metric Topology
open scoped Real

noncomputable section

namespace BarNatan

namespace ArcPicture

section Points

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k} {b : Option ι}

/-- A point of a circle that lies on an arc is a marked point. -/
theorem exists_angle_eq {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) (h : P.point b θ ∈ ⋃₀ P.arcs) :
    ∃ p, P.angle (endOn b p) = θ := by
  obtain ⟨A, hA, hθA⟩ := h
  obtain ⟨x, hx, hxθ⟩ := P.exists_mark_eq hA hθA (c := b) ⟨_, rfl⟩
  obtain ⟨p, rfl⟩ := exists_endOn hx
  refine ⟨p, ?_⟩
  rw [mark_endOn, HoledDisc.point_eq_point_iff] at hxθ
  obtain ⟨m, hm⟩ := hxθ
  have hα := P.angle_mem (endOn b p)
  have h1 : 2 * π * m < 2 * π * 1 := by linarith [hα.2, hθ.1]
  have h2 : 2 * π * (-1) < 2 * π * m := by linarith [hα.1, hθ.2]
  have h3 := lt_of_mul_lt_mul_left h1 Real.two_pi_pos.le
  have h4 := lt_of_mul_lt_mul_left h2 Real.two_pi_pos.le
  obtain rfl : m = 0 := by
    have h5 : m < 1 := by exact_mod_cast h3
    have h6 : -1 < m := by exact_mod_cast h4
    omega
  simpa using hm

/-- A connected set off the arcs that meets a region lies in it. -/
theorem subset_of_isPreconnected {R K : Set ℂ} (hR : R ∈ P.regions) (hK : IsPreconnected K)
    (hKs : K ⊆ P.surface \ ⋃₀ P.arcs) (h : (K ∩ R).Nonempty) : K ⊆ R := by
  obtain ⟨z, hzK, hzR⟩ := h
  obtain ⟨a, -, rfl⟩ := hR
  rw [connectedComponentIn_eq hzR]
  exact hK.subset_connectedComponentIn hzK hKs

/-- A piece of a circle without marked points lies in one region. -/
theorem point_mem_of_Icc {R : Set ℂ} (hR : R ∈ P.regions) {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁)
    (h₂ : θ₂ ≤ 2 * π) (h : ∀ p, P.angle (endOn b p) ∉ Icc θ₁ θ₂) {θ θ' : ℝ} (hθ : θ ∈ Icc θ₁ θ₂)
    (hθR : P.point b θ ∈ R) (hθ' : θ' ∈ Icc θ₁ θ₂) : P.point b θ' ∈ R := by
  refine subset_of_isPreconnected hR (isPreconnected_Icc.image (P.point b)
    (P.continuous_point b).continuousOn) ?_ ⟨_, mem_image_of_mem _ hθ, hθR⟩ (mem_image_of_mem _ hθ')
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨P.range_circleMap_subset_surface b ⟨_, rfl⟩, fun hsA => ?_⟩
  obtain ⟨p, rfl⟩ := exists_angle_eq ⟨h₁.trans hs.1, hs.2.trans h₂⟩ hsA
  exact h p hs

end Points

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {P P' : ArcPicture ι ks k}
  {c : PlanarArcCode ι ks k} {L L' : Fin c.toArcDiagram.loops → Set ℂ}
  {R R' : Fin c.regions → Set ℂ}

/-- Before a marked point of a hole lies its region. -/
theorem IsNumbering.point_mem_hole (h : P.IsNumbering c L R) {i : ι} {p : Fin (ks i)} {θ : ℝ}
    (hθ : 0 ≤ θ) (hp : θ < P.angle (Sum.inr ⟨i, p⟩))
    (hfree : ∀ q, P.angle (endOn (some i) q) ∉ Ico θ (P.angle (Sum.inr ⟨i, p⟩))) :
    P.point (some i) θ ∈ R (c.region (Sum.inr ⟨i, p⟩)) := by
  obtain ⟨s, hs, hsp⟩ := ((h.region_hole ⟨i, p⟩).and (Ioo_mem_nhdsLT hp)).exists
  exact point_mem_of_Icc (h.regions.mapsTo (mem_univ _)) hθ
    (hsp.2.le.trans (P.angle_mem _).2.le) (fun q hq => hfree q ⟨hq.1, hq.2.trans_lt hsp.2⟩)
    ⟨hsp.1.le, le_rfl⟩ hs ⟨le_rfl, hsp.1.le⟩

/-- After a marked point of the outer circle lies its region. -/
theorem IsNumbering.point_mem_outer (h : P.IsNumbering c L R) {p : Fin k} {θ : ℝ}
    (hθ : θ ≤ 2 * π) (hp : P.angle (Sum.inl p) < θ)
    (hfree : ∀ q, P.angle (endOn none q) ∉ Ioc (P.angle (Sum.inl p)) θ) :
    P.point none θ ∈ R (c.region (Sum.inl p)) := by
  obtain ⟨s, hs, hsp⟩ := ((h.region_outer p).and (Ioo_mem_nhdsGT hp)).exists
  exact point_mem_of_Icc (h.regions.mapsTo (mem_univ _)) ((P.angle_mem _).1.le.trans hsp.1.le) hθ
    (fun q hq => hfree q ⟨hsp.1.trans_le hq.1, hq.2⟩) ⟨le_rfl, hsp.2.le⟩ hs ⟨hsp.2.le, le_rfl⟩

/-- A point of a circle that is joined to the base point by a piece of the circle without marked
points lies in the region of the base point. -/
theorem IsNumbering.point_mem_base (h : P.IsNumbering c L R) {b : Option ι} {θ : ℝ}
    (hθ : θ ∈ Icc 0 (2 * π))
    (hfree : (∀ q, P.angle (endOn b q) < θ) ∨ ∀ q, θ < P.angle (endOn b q)) :
    P.point b θ ∈ R (c.base b) := by
  have hR := h.regions.mapsTo (mem_univ (c.base b))
  rcases hfree with hfree | hfree
  · have : P.point b (2 * π) ∈ R (c.base b) := by
      rw [(P.point_eq_point_iff (θ' := 0)).2 ⟨1, by push_cast; ring⟩]
      exact h.base b
    exact point_mem_of_Icc hR hθ.1 le_rfl (fun q hq => (hfree q).not_ge hq.1) ⟨hθ.2, le_rfl⟩ this
      ⟨le_rfl, hθ.2⟩
  · exact point_mem_of_Icc hR le_rfl hθ.2 (fun q hq => (hfree q).not_ge hq.2) ⟨le_rfl, hθ.1⟩
      (h.base b) ⟨hθ.1, le_rfl⟩

/-- **The region of a point of a circle.**  Let two pictures have one record, and let an increasing
map of the line carry the angles of the marked points of a circle in the first picture to those in
the second.  Then corresponding points of the circle lie in regions with the same number. -/
theorem IsNumbering.exists_region (h : P.IsNumbering c L R) (h' : P'.IsNumbering c L' R')
    {b : Option ι} {φ : ℝ ≃o ℝ} (h0 : φ 0 = 0) (h1 : φ (2 * π) = 2 * π)
    (hφ : ∀ p, φ (P.angle (endOn b p)) = P'.angle (endOn b p)) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π))
    (hθP : ∀ p, P.angle (endOn b p) ≠ θ) : ∃ r, P.point b θ ∈ R r ∧ P'.point b (φ θ) ∈ R' r := by
  have hθ' : φ θ ∈ Icc 0 (2 * π) := by
    rw [← h0, ← h1]
    exact ⟨φ.monotone hθ.1, φ.monotone hθ.2⟩
  cases b with
  | none =>
    by_cases hex : ∃ p : Fin k, P.angle (Sum.inl p) < θ
    · obtain ⟨p, hp, hmax⟩ := (toFinite {p : Fin k | P.angle (Sum.inl p) < θ}).exists_maximal hex
      have hfree : ∀ q : Fin k, P.angle (Sum.inl q) ∉ Ioc (P.angle (Sum.inl p)) θ := fun q hq =>
        (P.angle_outer.le_iff_le.2 (hmax (hq.2.lt_of_ne (hθP q))
          (P.angle_outer.lt_iff_lt.1 hq.1).le)).not_gt hq.1
      refine ⟨_, h.point_mem_outer hθ.2 hp hfree, h'.point_mem_outer hθ'.2 ?_ fun q hq => ?_⟩
      · exact (hφ p) ▸ φ.strictMono hp
      · rw [← hφ, show P'.angle (Sum.inl p) = φ (P.angle (Sum.inl p)) from (hφ p).symm] at hq
        exact hfree q ⟨φ.lt_iff_lt.1 hq.1, φ.le_iff_le.1 hq.2⟩
    · have hlt : ∀ q, θ < P.angle (endOn none q) := fun q =>
        (not_lt.1 fun hq => hex ⟨q, hq⟩).lt_of_ne (hθP q).symm
      refine ⟨_, h.point_mem_base hθ (Or.inr hlt), h'.point_mem_base hθ' (Or.inr fun q => ?_)⟩
      rw [← hφ]
      exact φ.strictMono (hlt q)
  | some i =>
    by_cases hex : ∃ p : Fin (ks i), θ < P.angle (Sum.inr ⟨i, p⟩)
    · obtain ⟨p, hp, hmin⟩ :=
        (toFinite {p : Fin (ks i) | θ < P.angle (Sum.inr ⟨i, p⟩)}).exists_minimal hex
      have hfree : ∀ q : Fin (ks i), P.angle (Sum.inr ⟨i, q⟩) ∉ Ico θ (P.angle (Sum.inr ⟨i, p⟩)) :=
        fun q hq => ((P.angle_hole i).le_iff_le.2 (hmin (hq.1.lt_of_ne (hθP q).symm)
          ((P.angle_hole i).lt_iff_lt.1 hq.2).le)).not_gt hq.2
      refine ⟨_, h.point_mem_hole hθ.1 hp hfree, h'.point_mem_hole hθ'.1 ?_ fun q hq => ?_⟩
      · exact (hφ p) ▸ φ.strictMono hp
      · rw [← hφ, show P'.angle (Sum.inr ⟨i, p⟩) = φ (P.angle (Sum.inr ⟨i, p⟩)) from
          (hφ p).symm] at hq
        exact hfree q ⟨φ.le_iff_le.1 hq.1, φ.lt_iff_lt.1 hq.2⟩
    · have hlt : ∀ q, P.angle (endOn (some i) q) < θ := fun q =>
        (not_lt.1 fun hq => hex ⟨q, hq⟩).lt_of_ne (hθP q)
      refine ⟨_, h.point_mem_base hθ (Or.inl hlt), h'.point_mem_base hθ' (Or.inl fun q => ?_)⟩
      rw [← hφ]
      exact φ.strictMono (hlt q)

end ArcPicture

end BarNatan
