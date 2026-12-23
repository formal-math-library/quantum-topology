/-
The boxes round vertices.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Rounding
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Boxes

The box round a vertex is the window of the vertex times a short interval of heights.  It is cut
out by five affine functions, its boundary is made of eight triangles, and a rounding keeps boxes
apart.

## Main definitions

* `LowDimensionalTopology.Tower.boxFacet`, `LowDimensionalTopology.Tower.box`.
-/

open Set Filter Topology Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The five facets of the box round a vertex. -/
def boxFacet (c : ℂ) (ρ η : ℝ) (v : Space3) : Fin 5 → Space3 →ᵃ[ℝ] ℝ :=
  Fin.append
    (fun i : Fin 3 => ((windowForm c i).toLinearMap ∘ₗ planeProj).toAffineMap -
      AffineMap.const ℝ Space3 (windowForm c i (planeProj v) + ρ))
    ![(EuclideanSpace.projₗ (2 : Fin 3)).toAffineMap - AffineMap.const ℝ Space3 (v 2 + η),
      AffineMap.const ℝ Space3 (v 2 - η) - (EuclideanSpace.projₗ (2 : Fin 3)).toAffineMap]

/-- The box round a vertex: the window times a short interval of heights. -/
def box (c : ℂ) (ρ η : ℝ) (v : Space3) : Set Space3 :=
  {x | planeProj x ∈ window c ρ v ∧ |x 2 - v 2| ≤ η}

variable {c : ℂ} {ρ η : ℝ} {v : Space3}

/-- The box is cut out by its facets. -/
theorem box_eq : box c ρ η v = {x | ∀ i, boxFacet c ρ η v i x ≤ 0} := by
  ext x
  simp only [box, window, boxFacet, mem_ofPred_eq, Fin.forall_fin_succ,
    abs_le, map_sub]
  simp [Fin.append, Fin.addCases]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> repeat' apply And.intro
  all_goals linarith

/-- A window is convex. -/
theorem convex_window : Convex ℝ (window c ρ v) := by
  simp only [window, ofPred_forall, map_sub, sub_le_iff_le_add]
  exact convex_iInter fun i => convex_halfSpace_le (windowForm c i).isLinear _

/-- A window is compact. -/
theorem isCompact_window (hc : c ≠ 0) : IsCompact (window c ρ v) := by
  refine (isCompact_closedBall (planeProj v) (4 * ρ / ‖c‖)).of_isClosed_subset ?_ fun z hz => ?_
  · simp only [window, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_sub_le_of_mem_window hc hz

/-- The forms are not zero. -/
theorem windowForm_surjective (hc : c ≠ 0) (i : Fin 3) : Function.Surjective (windowForm c i) := by
  intro r
  refine ⟨(![(r : ℂ), r * Complex.I, -(r : ℂ)] i) / c, ?_⟩
  obtain ⟨h0, h1, h2⟩ := windowForm_apply c ((![(r : ℂ), r * Complex.I, -(r : ℂ)] i) / c)
  fin_cases i <;> simp [mul_div_cancel₀ _ hc] at h0 h1 h2 ⊢ <;> assumption

/-- The interior of a window. -/
theorem mem_interior_window (hc : c ≠ 0) {z : ℂ} :
    z ∈ interior (window c ρ v) ↔ ∀ i, windowForm c i (z - planeProj v) < ρ := by
  have hpre : ∀ i, IsOpenMap fun y => windowForm c i (y - planeProj v) := fun i =>
    ((windowForm c i).isOpenMap (windowForm_surjective hc i)).comp
      (Homeomorph.subRight (planeProj v)).isOpenMap
  simp only [window, ofPred_forall, interior_iInter_of_finite, mem_iInter]
  refine forall_congr' fun i => ?_
  rw [show {y | windowForm c i (y - planeProj v) ≤ ρ} =
      (fun y => windowForm c i (y - planeProj v)) ⁻¹' Iic ρ from rfl,
    ← (hpre i).preimage_interior_eq_interior_preimage (by fun_prop), interior_Iic]
  rfl

/-- The place of the vertex is inside its window. -/
theorem planeProj_mem_interior_window (hc : c ≠ 0) (hρ : 0 < ρ) :
    planeProj v ∈ interior (window c ρ v) :=
  (mem_interior_window hc).2 fun i => by simp [hρ]

/-- Space as the plane times the heights. -/
theorem exists_place_height :
    ∃ Φ : Space3 ≃ₜ ℂ × ℝ, ∀ x, Φ x = (planeProj x, x 2) :=
  ⟨{ toFun := fun x => (planeProj x, x 2)
     invFun := fun q => atLevel q.2 q.1
     left_inv := fun x => atLevel_planeProj x
     right_inv := fun q => by simp
     continuous_toFun := (LinearMap.continuous_of_finiteDimensional planeProj).prodMk (by fun_prop)
     continuous_invFun := continuous_atLevel.comp (continuous_snd.prodMk continuous_fst) },
    fun _ => rfl⟩

/-- The box as the window times the interval. -/
theorem box_eq_preimage (Φ : Space3 ≃ₜ ℂ × ℝ) (hΦ : ∀ x, Φ x = (planeProj x, x 2)) :
    box c ρ η v = Φ ⁻¹' (window c ρ v ×ˢ Icc (v 2 - η) (v 2 + η)) := by
  ext x
  simp only [box, mem_ofPred_eq, mem_preimage, hΦ, mem_prod, mem_Icc, abs_le]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨h₁, ?_, ?_⟩ <;> linarith

/-- A box is compact. -/
theorem isCompact_box (hc : c ≠ 0) : IsCompact (box c ρ η v) := by
  obtain ⟨Φ, hΦ⟩ := exists_place_height
  rw [box_eq_preimage Φ hΦ, Φ.isCompact_preimage]
  exact (isCompact_window hc).prod isCompact_Icc

/-- The interior of a box. -/
theorem mem_interior_box {x : Space3} :
    x ∈ interior (box c ρ η v) ↔ planeProj x ∈ interior (window c ρ v) ∧ |x 2 - v 2| < η := by
  obtain ⟨Φ, hΦ⟩ := exists_place_height
  rw [box_eq_preimage Φ hΦ, ← Φ.preimage_interior, interior_prod_eq, interior_Icc]
  simp only [mem_preimage, hΦ, mem_prod, mem_Ioo, abs_lt]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨h₁, ?_, ?_⟩ <;> linarith

/-- The boundary of a box: top and bottom, and the sides. -/
theorem mem_frontier_box (hc : c ≠ 0) (hη : 0 < η) {x : Space3} :
    x ∈ frontier (box c ρ η v) ↔ (planeProj x ∈ window c ρ v ∧ |x 2 - v 2| = η) ∨
      (planeProj x ∈ frontier (window c ρ v) ∧ |x 2 - v 2| ≤ η) := by
  obtain ⟨Φ, hΦ⟩ := exists_place_height
  rw [box_eq_preimage Φ hΦ, ← Φ.preimage_frontier, frontier_prod_eq,
    (isCompact_window hc).isClosed.closure_eq, closure_Icc, frontier_Icc (by linarith)]
  simp only [mem_preimage, hΦ, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_Icc,
    abs_le, abs_eq hη.le]
  refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_)
  · constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
  · constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- A point of the window is the combination of the corners with its slacks as weights. -/
theorem eq_sum_windowCorner (hc : c ≠ 0) (hρ : 0 < ρ) (z : ℂ) :
    ∑ k, ((ρ - windowForm c (k + 2) (z - planeProj v)) / (3 * ρ)) • windowCorner c ρ v k = z := by
  set w : Fin 3 → ℝ := fun k => (ρ - windowForm c (k + 2) (z - planeProj v)) / (3 * ρ) with hw
  have hsum : w 0 + w 1 + w 2 = 1 := by
    have h := sum_windowForm c (z - planeProj v)
    simp only [hw, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]
    field_simp
    linarith
  have hdiff : ∑ k, w k • windowCorner c ρ v k - planeProj v =
      ∑ k, w k • (windowCorner c ρ v k - planeProj v) := by
    have key : ∀ (a b d : ℝ) (x y u p : ℂ), a + b + d = 1 →
        a • x + b • y + d • u - p = a • (x - p) + b • (y - p) + d • (u - p) := by
      intro a b d x y u p h
      obtain rfl : d = 1 - a - b := by linarith
      module
    simp only [Fin.sum_univ_three]
    exact key _ _ _ _ _ _ _ hsum
  have hform : ∀ i, windowForm c i (∑ k, w k • windowCorner c ρ v k - planeProj v) =
      windowForm c i (z - planeProj v) := fun i => by
    rw [hdiff]
    simp only [Fin.sum_univ_three, map_add, map_smul, windowForm_corner hc, smul_eq_mul, hw]
    have h := sum_windowForm c (z - planeProj v)
    rw [map_sub, map_sub, map_sub] at h
    fin_cases i <;> simp <;> field_simp <;> linarith
  obtain ⟨a0, a1, -⟩ := windowForm_apply c (∑ k, w k • windowCorner c ρ v k - planeProj v)
  obtain ⟨b0, b1, -⟩ := windowForm_apply c (z - planeProj v)
  exact sub_left_injective (mul_left_cancel₀ hc (Complex.ext
    (by rw [← a0, ← b0]; exact hform 0) (by rw [← a1, ← b1]; exact hform 1)))

/-- A window is the triangle of its corners. -/
theorem window_eq_convexHull (hc : c ≠ 0) (hρ : 0 < ρ) :
    window c ρ v = convexHull ℝ (range (windowCorner c ρ v)) := by
  refine Subset.antisymm (fun z hz => ?_) (convexHull_min ?_ convex_window)
  · rw [← eq_sum_windowCorner (v := v) hc hρ z]
    refine (convex_convexHull ℝ _).sum_mem (fun k _ => ?_) ?_
      fun k _ => subset_convexHull ℝ _ (mem_range_self k)
    · have := hz (k + 2)
      exact div_nonneg (by linarith) (by linarith)
    · rw [← Finset.sum_div, Fin.sum_univ_three, div_eq_one_iff_eq (by linarith),
        show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl]
      have h := sum_windowForm c (z - planeProj v)
      linarith
  · rintro _ ⟨k, rfl⟩ i
    rw [windowForm_corner hc]
    split_ifs <;> linarith

/-- A side of a window is the segment between its two corners. -/
theorem mem_segment_windowCorner_iff (hc : c ≠ 0) (hρ : 0 < ρ) (i : Fin 3) {z : ℂ} :
    z ∈ segment ℝ (windowCorner c ρ v i) (windowCorner c ρ v (i + 2)) ↔
      z ∈ window c ρ v ∧ windowForm c i (z - planeProj v) = ρ := by
  refine ⟨fun hz => ⟨?_, ?_⟩, fun ⟨hz, hi⟩ => ?_⟩
  · rw [window_eq_convexHull hc hρ]
    exact segment_subset_convexHull (mem_range_self _) (mem_range_self _) hz
  · obtain ⟨a, b, -, -, hab, rfl⟩ := hz
    have e : a • windowCorner c ρ v i + b • windowCorner c ρ v (i + 2) - planeProj v =
        a • (windowCorner c ρ v i - planeProj v) +
          b • (windowCorner c ρ v (i + 2) - planeProj v) := by
      obtain rfl : b = 1 - a := by linarith
      module
    rw [e, map_add, map_smul, map_smul, windowForm_corner hc, windowForm_corner hc]
    fin_cases i <;> simp [← add_mul, hab]
  · set w : Fin 3 → ℝ := fun k => (ρ - windowForm c (k + 2) (z - planeProj v)) / (3 * ρ) with hw
    have hw0 : ∀ k, 0 ≤ w k := fun k => div_nonneg (by linarith [hz (k + 2)]) (by linarith)
    have hwi : w (i + 1) = 0 := by
      simp only [hw]
      rw [show i + 1 + 2 = i by fin_cases i <;> rfl, hi, sub_self, zero_div]
    have hsum := eq_sum_windowCorner (v := v) hc hρ z
    have h1 : w 0 + w 1 + w 2 = 1 := by
      have h := sum_windowForm c (z - planeProj v)
      simp only [hw, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl]
      field_simp
      linarith
    change ∑ k, w k • windowCorner c ρ v k = z at hsum
    refine ⟨w i, w (i + 2), hw0 _, hw0 _, ?_, ?_⟩
    · fin_cases i <;> simp at hwi ⊢ <;> linarith
    · rw [← hsum, Fin.sum_univ_three]
      fin_cases i <;> simp at hwi ⊢ <;> simp [hwi] <;> ring

/-- The boundary of a window is its three sides. -/
theorem mem_frontier_window_iff (hc : c ≠ 0) (hρ : 0 < ρ) {z : ℂ} :
    z ∈ frontier (window c ρ v) ↔
      ∃ i, z ∈ segment ℝ (windowCorner c ρ v i) (windowCorner c ρ v (i + 2)) := by
  rw [(isCompact_window hc).isClosed.frontier_eq, Set.mem_sdiff, mem_interior_window hc]
  simp only [mem_segment_windowCorner_iff hc hρ, not_forall, not_lt]
  exact ⟨fun ⟨hz, i, hi⟩ => ⟨i, hz, le_antisymm (hz i) hi⟩,
    fun ⟨i, hz, hi⟩ => ⟨hz, i, hi.ge⟩⟩

/-- Points at heights over a segment lie in one of the two triangles of the quadrilateral. -/
theorem mem_convexHull_side {A B z : ℂ} (hz : z ∈ segment ℝ A B) {a b h : ℝ} (hab : a < b)
    (hh : h ∈ Icc a b) :
    atLevel h z ∈ convexHull ℝ {atLevel a A, atLevel a B, atLevel b B} ∪
      convexHull ℝ {atLevel a A, atLevel b A, atLevel b B} := by
  obtain ⟨p, u, hp, hu, hpu, rfl⟩ := hz
  set w := (h - a) / (b - a) with hwdef
  have hw0 : 0 ≤ w := div_nonneg (by linarith [hh.1]) (by linarith)
  have hw1 : w ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hh.2])
  have hh' : h = (1 - w) * a + w * b := by
    rw [hwdef]
    field_simp [(sub_pos.2 hab).ne']
    ring
  obtain rfl : p = 1 - u := by linarith
  have hlin : ∀ (r₁ r₂ r₃ s₁ s₂ s₃ : ℝ) (x₁ x₂ x₃ : ℂ),
      r₁ • atLevel s₁ x₁ + r₂ • atLevel s₂ x₂ + r₃ • atLevel s₃ x₃ =
        atLevel (r₁ * s₁ + r₂ * s₂ + r₃ * s₃) (r₁ • x₁ + r₂ • x₂ + r₃ • x₃) := by
    intros
    ext i
    fin_cases i <;> simp [atLevel]
  have hmem : ∀ (x₁ x₂ x₃ : Space3) (r₁ r₂ r₃ : ℝ), 0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ r₃ →
      r₁ + r₂ + r₃ = 1 →
      r₁ • x₁ + r₂ • x₂ + r₃ • x₃ ∈ convexHull ℝ ({x₁, x₂, x₃} : Set Space3) := by
    intro x₁ x₂ x₃ r₁ r₂ r₃ h₁ h₂ h₃ hs
    have := (convex_convexHull ℝ ({x₁, x₂, x₃} : Set Space3)).sum_mem
      (t := (Finset.univ : Finset (Fin 3))) (w := ![r₁, r₂, r₃]) (z := ![x₁, x₂, x₃])
      (fun i _ => by fin_cases i <;> assumption) (by simpa [Fin.sum_univ_three] using hs)
      fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp)
    simpa [Fin.sum_univ_three] using this
  rcases le_total w u with huw | huw
  · left
    convert hmem (atLevel a A) (atLevel a B) (atLevel b B) (1 - u) (u - w) w (by linarith)
      (by linarith) hw0 (by ring) using 1
    rw [hlin, hh']
    congr 1
    · ring
    · module
  · right
    convert hmem (atLevel a A) (atLevel b A) (atLevel b B) (1 - w) (w - u) u (by linarith)
      (by linarith) hu (by ring) using 1
    rw [hlin, hh']
    congr 1
    · ring
    · module

/-- The boundary of a box is made of eight triangles. -/
theorem exists_hulls_frontier_box (hc : c ≠ 0) (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ S : Fin 8 → Finset Space3, (∀ j, (S j).card ≤ 3) ∧
      ⋃ j, convexHull ℝ (S j : Set Space3) = frontier (box c ρ η v) := by
  classical
  let C : Fin 3 → ℂ := windowCorner c ρ v
  let A : Fin 3 → Space3 := fun k => atLevel (v 2 - η) (C k)
  let B : Fin 3 → Space3 := fun k => atLevel (v 2 + η) (C k)
  refine ⟨![{A 0, A 1, A 2}, {B 0, B 1, B 2}, {A 0, A 2, B 2}, {A 0, B 0, B 2}, {A 1, A 0, B 0},
    {A 1, B 1, B 0}, {A 2, A 1, B 1}, {A 2, B 2, B 1}], fun j => ?_, ?_⟩
  · fin_cases j <;> exact Finset.card_le_three
  -- flat sets in the boundary
  have hflat : ∀ h, |h - v 2| = η → Convex ℝ {x : Space3 | planeProj x ∈ window c ρ v ∧ x 2 = h} ∧
      {x : Space3 | planeProj x ∈ window c ρ v ∧ x 2 = h} ⊆ frontier (box c ρ η v) := fun h hh =>
    ⟨(convex_window.linear_preimage planeProj).inter
      (convex_hyperplane (EuclideanSpace.projₗ (2 : Fin 3)).isLinear h),
      fun x hx => (mem_frontier_box hc hη).2 (.inl ⟨hx.1, by rw [hx.2, hh]⟩)⟩
  have hside : ∀ i, Convex ℝ ({x : Space3 | planeProj x ∈ segment ℝ (C i) (C (i + 2))} ∩
      {x : Space3 | x 2 ∈ Icc (v 2 - η) (v 2 + η)}) ∧
      {x : Space3 | planeProj x ∈ segment ℝ (C i) (C (i + 2))} ∩
        {x : Space3 | x 2 ∈ Icc (v 2 - η) (v 2 + η)} ⊆ frontier (box c ρ η v) := fun i =>
    ⟨((convex_segment _ _).linear_preimage planeProj).inter
      ((convex_Icc _ _).linear_preimage (EuclideanSpace.projₗ (2 : Fin 3))),
      fun x hx => (mem_frontier_box hc hη).2 (.inr ⟨(mem_frontier_window_iff hc hρ).2 ⟨i, hx.1⟩,
        abs_le.2 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩)⟩
  have hC : ∀ k, C k ∈ window c ρ v := fun k => by
    rw [window_eq_convexHull hc hρ]
    exact subset_convexHull ℝ _ (mem_range_self k)
  refine Subset.antisymm (iUnion_subset fun j => ?_) fun x hx => ?_
  · have hA : ∀ (i k : Fin 3), k = i ∨ k = i + 2 →
        (A k ∈ {x : Space3 | planeProj x ∈ segment ℝ (C i) (C (i + 2))} ∩
          {x : Space3 | x 2 ∈ Icc (v 2 - η) (v 2 + η)}) ∧
        (B k ∈ {x : Space3 | planeProj x ∈ segment ℝ (C i) (C (i + 2))} ∩
          {x : Space3 | x 2 ∈ Icc (v 2 - η) (v 2 + η)}) := by
      rintro i k (rfl | rfl) <;>
        simp [A, B, left_mem_segment, right_mem_segment] <;> linarith
    have hs : ∀ (i : Fin 3) (s : Finset Space3),
        (∀ x ∈ s, ∃ k, (k = i ∨ k = i + 2) ∧ (x = A k ∨ x = B k)) →
        convexHull ℝ (s : Set Space3) ⊆ frontier (box c ρ η v) := fun i s h =>
      (convexHull_min (fun x hx => by
        obtain ⟨k, hk, rfl | rfl⟩ := h x hx
        exacts [(hA i k hk).1, (hA i k hk).2]) (hside i).1).trans (hside i).2
    fin_cases j
    · exact (convexHull_min (by simp [insert_subset_iff, A, hC])
        (hflat (v 2 - η) (by simp [abs_of_pos hη])).1).trans
          (hflat (v 2 - η) (by simp [abs_of_pos hη])).2
    · exact (convexHull_min (by simp [insert_subset_iff, B, hC])
        (hflat (v 2 + η) (by simp [abs_of_pos hη])).1).trans
          (hflat (v 2 + η) (by simp [abs_of_pos hη])).2
    · exact hs 0 _ (by simp)
    · exact hs 0 _ (by simp)
    · exact hs 1 _ (by simp)
    · exact hs 1 _ (by simp)
    · exact hs 2 _ (by simp)
    · exact hs 2 _ (by simp)
  · obtain ⟨h, z, rfl⟩ : ∃ h z, atLevel h z = x := ⟨x 2, planeProj x, atLevel_planeProj x⟩
    rw [mem_frontier_box hc hη, planeProj_atLevel, atLevel_apply_two] at hx
    rcases hx with ⟨hz, hh⟩ | ⟨hz, hh⟩
    · rw [window_eq_convexHull hc hρ] at hz
      have hmap : ∀ s, atLevel s z ∈ convexHull ℝ (atLevel s '' range C) := fun s => by
        let L : ℂ →ᵃ[ℝ] Space3 :=
          { toFun := atLevel s
            linear :=
              { toFun := fun y => atLevel 0 y
                map_add' := fun y y' => by ext i; fin_cases i <;> simp [atLevel]
                map_smul' := fun r y => by ext i; fin_cases i <;> simp [atLevel] }
            map_vadd' := fun y y' => by ext i; fin_cases i <;> simp [atLevel] }
        exact L.image_convexHull (range C) ▸ mem_image_of_mem L hz
      have hrange : range C = {C 0, C 1, C 2} := by
        ext y
        simp [Fin.exists_fin_succ, eq_comm]
      rcases (abs_eq hη.le).1 hh with hh | hh
      · refine mem_iUnion.2 ⟨1, ?_⟩
        have := hmap h
        rw [show h = v 2 + η by linarith, hrange, image_insert_eq, image_pair] at this
        simpa [show h = v 2 + η by linarith, A, B] using this
      · refine mem_iUnion.2 ⟨0, ?_⟩
        have := hmap h
        rw [show h = v 2 - η by linarith, hrange, image_insert_eq, image_pair] at this
        simpa [show h = v 2 - η by linarith, A, B] using this
    · obtain ⟨i, hi⟩ := (mem_frontier_window_iff hc hρ).1 hz
      have hh' : h ∈ Icc (v 2 - η) (v 2 + η) := by
        rw [abs_le] at hh
        exact ⟨by linarith, by linarith⟩
      have := mem_convexHull_side hi (show v 2 - η < v 2 + η by linarith) hh'
      fin_cases i <;> rcases this with h' | h'
      · exact mem_iUnion.2 ⟨2, by simpa [A, B, C] using h'⟩
      · exact mem_iUnion.2 ⟨3, by simpa [A, B, C] using h'⟩
      · exact mem_iUnion.2 ⟨4, by simpa [A, B, C] using h'⟩
      · exact mem_iUnion.2 ⟨5, by simpa [A, B, C] using h'⟩
      · exact mem_iUnion.2 ⟨6, by simpa [A, B, C] using h'⟩
      · exact mem_iUnion.2 ⟨7, by simpa [A, B, C] using h'⟩

/-- The boundary of a window has no isolated points. -/
theorem mem_closure_frontier_window_diff (hc : c ≠ 0) (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∈ frontier (window c ρ v)) {F : Set ℂ} (hF : F.Finite) :
    z ∈ closure (frontier (window c ρ v) \ F) := by
  obtain ⟨i, hi⟩ := (mem_frontier_window_iff hc hρ).1 hz
  set A := windowCorner c ρ v i
  set B := windowCorner c ρ v (i + 2)
  have hne : A ≠ B := fun h => by
    have h' := windowForm_corner hc ρ v i (i + 2)
    rw [show windowCorner c ρ v i = windowCorner c ρ v (i + 2) from h,
      windowForm_corner hc] at h'
    fin_cases i <;> simp at h' <;> linarith
  rw [segment_eq_image_lineMap] at hi
  obtain ⟨u, hu, rfl⟩ := hi
  have hinj : Function.Injective (AffineMap.lineMap A B : ℝ → ℂ) :=
    AffineMap.lineMap_injective ℝ hne
  have hfin : ((AffineMap.lineMap A B : ℝ → ℂ) ⁻¹' F).Finite := hF.preimage hinj.injOn
  have hdense : Dense ((AffineMap.lineMap A B : ℝ → ℂ) ⁻¹' F)ᶜ := by
    simpa [compl_eq_univ_sdiff] using dense_univ.sdiff_finite hfin
  have hu' : u ∈ closure (Ioo (0 : ℝ) 1 ∩ ((AffineMap.lineMap A B : ℝ → ℂ) ⁻¹' F)ᶜ) := by
    refine closure_minimal (hdense.open_subset_closure_inter isOpen_Ioo) isClosed_closure ?_
    rwa [closure_Ioo zero_ne_one]
  refine closure_mono ?_ (image_closure_subset_closure_image AffineMap.lineMap_continuous
    (mem_image_of_mem _ hu'))
  rintro _ ⟨r, ⟨hr, hrF⟩, rfl⟩
  refine ⟨(mem_frontier_window_iff hc hρ).2 ⟨i, ?_⟩, hrF⟩
  rw [segment_eq_image_lineMap]
  exact mem_image_of_mem _ (Ioo_subset_Icc_self hr)

variable {T : Finset (Finset Space3)}

/-- The boxes of two vertices are apart. -/
theorem IsRounding.disjoint_box (hR : IsRounding T c ρ η) {w : Space3} (hv : v ∈ vertices T)
    (hw : w ∈ vertices T) (hne : v ≠ w) : Disjoint (box c ρ η v) (box c ρ η w) := by
  refine disjoint_left.2 fun x hxv hxw => ?_
  have h := hR.heights v hv w hw hne
  have hvw : |v 2 - w 2| ≤ |x 2 - v 2| + |x 2 - w 2| := by
    refine (abs_sub_le (v 2) (x 2) (w 2)).trans_eq ?_
    rw [abs_sub_comm (v 2)]
  linarith [hxv.2, hxw.2]

/-- A box misses the triangles not at its vertex. -/
theorem IsRounding.disjoint_box_convexHull (hR : IsRounding T c ρ η) {t : Finset Space3}
    (ht : t ∈ T) (hv : v ∈ vertices T) (hvt : v ∉ t) :
    Disjoint (box c ρ η v) (convexHull ℝ (t : Set Space3)) :=
  disjoint_left.2 fun x hxv hxt => hR.far t ht v hv hvt x hxt hxv.2 hxv.1

end LowDimensionalTopology.Tower
