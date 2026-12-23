import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Euler

/-!
# Closed stars as cones

The closed star of a vertex is a cone over the link: the barycentric coordinate at the vertex is
one at the apex and falls affinely along each ray to zero on the link.

* `Canon.Ends.starComplex`: the closed star as a complex.
* `Canon.Ends.starComplex_baseSet`: the link is where the coordinate vanishes.
* `Canon.Ends.add_smul_mem_starComplex`, `Canon.Ends.exists_base_of_bary`: the rays.
* `Canon.Ends.setOf_le_bary`: the part near the vertex is a cone over a level of the coordinate.
-/

open Set Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {X : SimplicialComplex ℝ E} {v x : E} {c : ℝ}

/-- The faces which span a face with `v`. -/
def starComplex (X : SimplicialComplex ℝ E) (v : E) : SimplicialComplex ℝ E where
  faces := {s | s ∈ X.faces ∧ insert v s ∈ X.faces}
  isRelLowerSet_faces := fun _ hs ↦ ⟨X.nonempty_of_mem_faces hs.1, fun u hu hne ↦
    ⟨X.down_closed hs.1 hu hne,
      X.down_closed hs.2 (Finset.insert_subset_insert v hu) (Finset.insert_nonempty v u)⟩⟩
  indep := fun hs ↦ X.indep hs.1
  inter_subset_convexHull := fun hs ht ↦ X.inter_subset_convexHull hs.1 ht.1

/-- The star lies in the complex. -/
theorem starComplex_space_subset : (starComplex X v).space ⊆ X.space := fun x hx ↦ by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact X.convexHull_subset_space hs.1 hxs

/-- A point with a positive coordinate at `v` lies in the star. -/
theorem mem_starComplex_of_bary_pos (hx : x ∈ X.space) (h : 0 < bary X v x) :
    x ∈ (starComplex X v).space := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace X hx
  have hvs : v ∈ s := (bary_pos_iff hs hxs v).1 h
  exact SimplicialComplex.mem_space_iff.2
    ⟨s, ⟨hs, by rwa [Finset.insert_eq_of_mem hvs]⟩, openFace_subset_convexHull s hxs⟩

/-- The coordinate at `v` is at most one. -/
theorem bary_le_one (hx : x ∈ X.space) : bary X v x ≤ 1 := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨hnn, hout, hsum, -⟩ := bary_spec hs hxs
  by_cases hv : v ∈ s
  · exact hsum ▸ Finset.single_le_sum (fun z _ ↦ hnn z) hv
  · simp [hout v hv]

/-- Coordinates at two vertices add up to at most one. -/
theorem bary_add_le_one (hx : x ∈ X.space) {w : E} (hne : v ≠ w) :
    bary X v x + bary X w x ≤ 1 := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨hnn, hout, hsum, -⟩ := bary_spec hs hxs
  by_cases hv : v ∈ s
  · by_cases hw : w ∈ s
    · rw [← Finset.sum_pair hne (f := fun z ↦ bary X z x)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (by simp [Finset.insert_subset_iff, hv, hw])
        fun z _ _ ↦ hnn z).trans hsum.le
    · rw [hout w hw, add_zero]
      exact hsum ▸ Finset.single_le_sum (fun z _ ↦ hnn z) hv
  · rw [hout v hv, zero_add]
    exact bary_le_one (SimplicialComplex.mem_space_iff.2 ⟨s, hs, hxs⟩)

omit [DecidableEq E] in
/-- The coordinate of the vertex at itself. -/
theorem bary_self (hv : {v} ∈ X.faces) : bary X v v = 1 := by
  simpa using (bary_spec hv (x := v) (by simp)).2.2.1

/-- Only the vertex has coordinate one. -/
theorem eq_of_bary_eq_one (hx : x ∈ X.space) (h : bary X v x = 1) : x = v := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace X hx
  have hvs : v ∈ s := (bary_pos_iff hs hxs v).1 (h ▸ one_pos)
  obtain ⟨hnn, -, hsum, hrep⟩ := bary_spec hs (openFace_subset_convexHull s hxs)
  rw [← Finset.add_sum_erase s _ hvs, h] at hsum hrep
  have h0 : ∑ z ∈ s.erase v, bary X z x = 0 := by linarith
  rw [Finset.sum_eq_zero fun z hz ↦ by
    rw [(Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hnn z).1 h0 z hz, zero_smul],
    add_zero, one_smul] at hrep
  exact hrep.symm

/-- The link is where the coordinate vanishes. -/
theorem starComplex_baseSet :
    baseSet (starComplex X v) v = {x | x ∈ (starComplex X v).space ∧ bary X v x = 0} := by
  refine Subset.antisymm (iUnion₂_subset fun s hs x hx ↦
    ⟨SimplicialComplex.mem_space_iff.2 ⟨s, hs.1, hx⟩, (bary_spec hs.1.1 hx).2.1 v hs.2⟩)
    fun x ⟨hx, h0⟩ ↦ ?_
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace _ hx
  have hvs : v ∉ s := fun h ↦ ((bary_pos_iff hs.1 hxs v).2 h).ne' h0
  exact mem_biUnion (show s ∈ {s ∈ (starComplex X v).faces | v ∉ s} from ⟨hs, hvs⟩)
    (openFace_subset_convexHull s hxs)

/-- The point on the ray to a point of the link. -/
theorem add_smul_mem_starComplex {b : E} (hb : b ∈ baseSet (starComplex X v) v) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    v + t • (b - v) ∈ (starComplex X v).space ∧ bary X v (v + t • (b - v)) = 1 - t := by
  obtain ⟨s, ⟨⟨hs, hvs⟩, hv⟩, hbs⟩ := mem_iUnion₂.1 hb
  obtain ⟨hnn, hout, hsum, hrep⟩ := bary_spec hs hbs
  let w : E → ℝ := fun z ↦ if z = v then 1 - t else t * bary X z b
  have hw₁ : ∀ z ∈ s, w z = t * bary X z b := fun z hz ↦ if_neg (ne_of_mem_of_not_mem hz hv)
  have hw : ∑ z ∈ insert v s, w z = 1 := by
    rw [Finset.sum_insert hv, Finset.sum_congr rfl hw₁, ← Finset.mul_sum, hsum]
    simp [w]
  have hpt : ∑ z ∈ insert v s, w z • z = v + t • (b - v) := by
    rw [Finset.sum_insert hv, Finset.sum_congr rfl fun z hz ↦ by rw [hw₁ z hz, mul_smul],
      ← Finset.smul_sum, hrep]
    simp only [w, if_pos rfl, sub_smul, one_smul, smul_sub]
    abel
  have hnn' : ∀ z ∈ insert v s, 0 ≤ w z := fun z hz ↦ by
    simp only [w]
    split_ifs
    · linarith [ht.2]
    · exact mul_nonneg ht.1 (hnn z)
  refine ⟨SimplicialComplex.mem_space_iff.2 ⟨insert v s, ⟨hvs, by simpa using hvs⟩,
    Finset.mem_convexHull'.2 ⟨w, hnn', hw, hpt⟩⟩, ?_⟩
  rw [← hpt, bary_eq hvs hnn' hw, if_pos (Finset.mem_insert_self v s)]
  simp [w]

/-- A point with coordinate less than one lies on a ray to the link. -/
theorem exists_base_of_bary (hx : x ∈ (starComplex X v).space) (h : bary X v x < 1) :
    v + (1 - bary X v x)⁻¹ • (x - v) ∈ baseSet (starComplex X v) v := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace _ hx
  obtain ⟨hnn, hout, hsum, hrep⟩ := bary_spec hs.1 (openFace_subset_convexHull s hxs)
  set c := bary X v x with hc
  set d := (1 - c)⁻¹ with hd
  have hd0 : 0 < d := by positivity
  have h1 : ∑ z ∈ s.erase v, bary X z x = 1 - c ∧
      ∑ z ∈ s.erase v, bary X z x • z = x - c • v := by
    by_cases hvs : v ∈ s
    · rw [← Finset.add_sum_erase s _ hvs, ← hc] at hsum hrep
      exact ⟨by linarith, eq_sub_of_add_eq (add_comm (c • v) _ ▸ hrep)⟩
    · rw [Finset.erase_eq_of_notMem hvs, hsum, hrep, hc, hout v hvs]
      simp
  have hne : (s.erase v).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [h1.1]; linarith)
  refine mem_biUnion (show s.erase v ∈ {s ∈ (starComplex X v).faces | v ∉ s} from
    ⟨(starComplex X v).down_closed hs (Finset.erase_subset v s) hne, Finset.notMem_erase v s⟩) ?_
  refine Finset.mem_convexHull'.2 ⟨fun z ↦ d * bary X z x,
    fun z _ ↦ mul_nonneg hd0.le (hnn z), ?_, ?_⟩
  · rw [← Finset.mul_sum, h1.1, hd, inv_mul_cancel₀ (by linarith)]
  · rw [Finset.sum_congr rfl fun z _ ↦ mul_smul d (bary X z x) z, ← Finset.smul_sum, h1.2]
    have hdc : d * (1 - c) = 1 := inv_mul_cancel₀ (by linarith)
    linear_combination (norm := module) hdc • v

/-- The part near the vertex is the cone over a level of the coordinate. -/
theorem setOf_le_bary (hc : 0 < c) (hc1 : c < 1)
    (hne : (baseSet (starComplex X v) v).Nonempty) :
    {x | x ∈ X.space ∧ c ≤ bary X v x} =
      coneOver v {x | x ∈ X.space ∧ bary X v x = c} := by
  refine Subset.antisymm (fun x ⟨hx, hcx⟩ ↦ ?_) ?_
  · rcases (bary_le_one (v := v) hx).eq_or_lt with h1 | h1
    · obtain ⟨b, hb⟩ := hne
      obtain ⟨hm, hbm⟩ := add_smul_mem_starComplex hb (t := 1 - c) ⟨by linarith, by linarith⟩
      rw [eq_of_bary_eq_one hx h1]
      have := add_smul_mem_coneOver (v := v)
        (B := {x | x ∈ X.space ∧ bary X v x = c})
        (show v + (1 - c) • (b - v) ∈ _ from ⟨starComplex_space_subset hm, by linarith⟩)
        (t := 0) ⟨le_rfl, zero_le_one⟩
      simpa using this
    · have hb := exists_base_of_bary (mem_starComplex_of_bary_pos hx (hc.trans_le hcx)) h1
      set d := 1 - bary X v x with hd
      obtain ⟨hm, hbm⟩ := add_smul_mem_starComplex hb (t := 1 - c) ⟨by linarith, by linarith⟩
      refine ⟨(_, d / (1 - c)), ⟨⟨starComplex_space_subset hm, by linarith⟩,
        div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      simp only [add_sub_cancel_left, smul_smul]
      rw [show d / (1 - c) * ((1 - c) * d⁻¹) = 1 by
        field_simp [show d ≠ 0 by linarith, show (1 : ℝ) - c ≠ 0 by linarith]]
      simp
  · rintro _ ⟨⟨y, t⟩, ⟨⟨hy, hyc⟩, ht⟩, rfl⟩
    have hb := exists_base_of_bary (mem_starComplex_of_bary_pos hy (hyc ▸ hc)) (hyc ▸ hc1)
    rw [hyc] at hb
    have hp : v + t • (y - v) =
        v + (t * (1 - c)) • ((v + (1 - c)⁻¹ • (y - v)) - v) := by
      rw [add_sub_cancel_left, smul_smul, mul_assoc, mul_inv_cancel₀ (by linarith), mul_one]
    obtain ⟨hm, hbm⟩ := add_smul_mem_starComplex hb (t := t * (1 - c))
      ⟨mul_nonneg ht.1 (by linarith), by nlinarith [ht.1, ht.2]⟩
    refine ⟨show v + t • (y - v) ∈ X.space by rw [hp]; exact starComplex_space_subset hm, ?_⟩
    show c ≤ bary X v (v + t • (y - v))
    rw [hp, hbm]
    nlinarith [ht.1, ht.2]

end Canon.Ends

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {X : SimplicialComplex ℝ E} {v : E} {c : ℝ}

/-- A punctured neighbourhood of the vertex in the star is connected. -/
theorem isPreconnected_setOf_le_bary (hK₀ : IsConeOnSurface (starComplex X v) v) (hc : 0 < c) :
    IsPreconnected {x | x ∈ X.space ∧ c ≤ bary X v x ∧ bary X v x < 1} := by
  have : {x | x ∈ X.space ∧ c ≤ bary X v x ∧ bary X v x < 1} =
      (fun p : E × ℝ ↦ v + p.2 • (p.1 - v)) '' (baseSet (starComplex X v) v ×ˢ Ioc 0 (1 - c)) := by
    refine Subset.antisymm (fun x ⟨hx, hcx, h1⟩ ↦ ?_) ?_
    · refine ⟨(_, 1 - bary X v x),
        ⟨exists_base_of_bary (mem_starComplex_of_bary_pos hx (hc.trans_le hcx)) h1, by linarith,
          by linarith⟩, ?_⟩
      simp only [add_sub_cancel_left, smul_smul]
      rw [mul_inv_cancel₀ (by linarith)]
      simp
    · rintro _ ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
      obtain ⟨hm, hbm⟩ := add_smul_mem_starComplex hb (t := t) ⟨ht.1.le, by linarith [ht.2]⟩
      exact ⟨starComplex_space_subset hm, by
        show c ≤ bary X v _ ∧ bary X v _ < 1
        rw [hbm]; constructor <;> linarith [ht.1, ht.2]⟩
  rw [this]
  exact ((isConnected_baseSet hK₀).isPreconnected.prod isPreconnected_Ioc).image _ (by fun_prop)

end Canon.Ends
