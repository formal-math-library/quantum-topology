/-
Horizontal slices of triangles in space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Mathlib.Analysis.Convex.Combination

/-!
# Slices of triangles

A horizontal plane that misses the vertices of a triangle and crosses it meets it in the segment
between the points of the two edges that it crosses; these points move affinely with the height.
In a complex two slices meet only at the point of a common edge.

## Main definitions

* `LowDimensionalTopology.Tower.planeProj`, `LowDimensionalTopology.Tower.sliceSet`: places and slices.
* `LowDimensionalTopology.Tower.linePos`, `LowDimensionalTopology.Tower.labelPos`: the moving point of an edge, and
  the line through the lowest and highest vertex of a set.
* `LowDimensionalTopology.Tower.crossEdges`: the edges of a triangle that a height crosses.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The place of a point in the plane. -/
def planeProj : Space3 →ₗ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' r x := by apply Complex.ext <;> simp

@[simp]
theorem planeProj_atLevel (s : ℝ) (z : ℂ) : planeProj (atLevel s z) = z := by
  apply Complex.ext <;> simp [planeProj, atLevel]

@[simp]
theorem atLevel_planeProj (x : Space3) : atLevel (x 2) (planeProj x) = x := by
  ext i
  fin_cases i <;> simp [planeProj, atLevel]

/-- The places of the points of a set at a height. -/
def sliceSet (S : Set Space3) (s : ℝ) : Set ℂ :=
  atLevel s ⁻¹' S

theorem mem_sliceSet {S : Set Space3} {s : ℝ} {z : ℂ} : z ∈ sliceSet S s ↔ atLevel s z ∈ S :=
  Iff.rfl

/-- The place at a height of the line through two points. -/
def linePos (x y : Space3) : ℝ →ᵃ[ℝ] ℂ :=
  (AffineMap.lineMap (planeProj x) (planeProj y)).comp
    ((y 2 - x 2)⁻¹ • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (x 2)))

/-- The moving place as a combination of the two places. -/
theorem linePos_apply (x y : Space3) (s : ℝ) :
    linePos x y s = AffineMap.lineMap (planeProj x) (planeProj y) ((s - x 2) / (y 2 - x 2)) := by
  simp [linePos, div_eq_inv_mul]

/-- The line does not depend on the order of its two points. -/
theorem linePos_symm {x y : Space3} (h : x 2 ≠ y 2) : linePos x y = linePos y x := by
  ext1 s
  rw [linePos_apply, linePos_apply, ← AffineMap.lineMap_apply_one_sub]
  congr 1
  have : y 2 - x 2 ≠ 0 := sub_ne_zero.2 h.symm
  have : x 2 - y 2 ≠ 0 := sub_ne_zero.2 h
  field_simp
  ring

@[simp]
theorem linePos_left (x y : Space3) : linePos x y (x 2) = planeProj x := by
  simp [linePos_apply]

theorem linePos_right {x y : Space3} (h : x 2 ≠ y 2) : linePos x y (y 2) = planeProj y := by
  rw [linePos_symm h, linePos_left]

/-- The moving place is the place of the point of the line at that height. -/
theorem atLevel_linePos {x y : Space3} (h : x 2 ≠ y 2) (s : ℝ) :
    atLevel s (linePos x y s) = AffineMap.lineMap x y ((s - x 2) / (y 2 - x 2)) := by
  set u := (s - x 2) / (y 2 - x 2) with hu
  have hs : (AffineMap.lineMap x y u) 2 = s := by
    have : y 2 - x 2 ≠ 0 := sub_ne_zero.2 h.symm
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu]
    field_simp
    ring
  have hz : planeProj (AffineMap.lineMap x y u) = linePos x y s := by
    rw [linePos_apply, ← hu]
    simp [AffineMap.lineMap_apply_module, map_add, map_smul]
  rw [← hz]
  conv_lhs => rw [← hs]
  exact atLevel_planeProj _

/-- A point at a height on a segment that is not horizontal is the moving one. -/
theorem eq_linePos_of_mem_segment {x y p : Space3} (h : x 2 ≠ y 2) (hp : p ∈ segment ℝ x y) :
    planeProj p = linePos x y (p 2) := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨u, -, rfl⟩ := hp
  have hu : ((AffineMap.lineMap x y u) 2 - x 2) / (y 2 - x 2) = u := by
    have : y 2 - x 2 ≠ 0 := sub_ne_zero.2 h.symm
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [linePos_apply, hu]
  simp [AffineMap.lineMap_apply_module, map_add, map_smul]

/-- **The slice of a triangle** on the side of a vertex from which both edges cross. -/
theorem sliceSet_triangle {p q r : Space3} {s : ℝ}
    (hq : (s - p 2) / (q 2 - p 2) ∈ Ioc (0 : ℝ) 1)
    (hr : (s - p 2) / (r 2 - p 2) ∈ Ioc (0 : ℝ) 1) :
    sliceSet (convexHull ℝ {p, q, r}) s = segment ℝ (linePos p q s) (linePos p r s) := by
  have hq0 : p 2 ≠ q 2 := fun h => by simp [h] at hq
  have hr0 : p 2 ≠ r 2 := fun h => by simp [h] at hr
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · rw [mem_sliceSet, show ({p, q, r} : Set Space3) = range ![p, q, r] by
      simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union],
      convexHull_range_eq_exists_affineCombination] at hz
    obtain ⟨S, w, hw0, hw1, hx⟩ := hz
    set w' : Fin 3 → ℝ := (S : Set (Fin 3)).indicator w with hw'
    have hw'0 : ∀ i, 0 ≤ w' i := fun i => by
      by_cases hi : i ∈ S <;> simp [hw', hi, hw0]
    have hw'1 : w' 0 + w' 1 + w' 2 = 1 := by
      rw [← Fin.sum_univ_three, hw', Finset.sum_indicator_subset w (Finset.subset_univ S), hw1]
    have hx' : w' 0 • p + w' 1 • q + w' 2 • r = atLevel s z := by
      rw [← hx, S.affineCombination_eq_linear_combination _ w hw1,
        ← Finset.sum_indicator_subset _ (Finset.subset_univ S), Fin.sum_univ_three]
      simp only [hw', Set.indicator_apply, Finset.mem_coe]
      split_ifs <;> simp
    set u := (s - p 2) / (q 2 - p 2)
    set v := (s - p 2) / (r 2 - p 2)
    have hh : w' 1 * (q 2 - p 2) + w' 2 * (r 2 - p 2) = s - p 2 := by
      have := congrArg (fun x : Space3 => x 2) hx'
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, atLevel_apply_two] at this
      linear_combination this - p 2 * hw'1
    have hs : s - p 2 ≠ 0 := fun h => by simp [u, h] at hq
    have hsum : w' 1 / u + w' 2 / v = 1 := by
      rw [show w' 1 / u + w' 2 / v = (w' 1 * (q 2 - p 2) + w' 2 * (r 2 - p 2)) / (s - p 2) by
        simp only [u, v]; field_simp, hh, div_self hs]
    refine ⟨w' 1 / u, w' 2 / v, div_nonneg (hw'0 1) hq.1.le, div_nonneg (hw'0 2) hr.1.le, hsum, ?_⟩
    rw [← planeProj_atLevel s z, ← hx']
    simp only [map_add, map_smul, linePos_apply, AffineMap.lineMap_apply_module]
    simp only [Complex.real_smul, u, v] at hsum ⊢
    have hsum' := congrArg (fun x : ℝ => (x : ℂ)) hsum
    have hw'' := congrArg (fun x : ℝ => (x : ℂ)) hw'1
    push_cast at hsum' hw'' ⊢
    have : ((s : ℂ) - (p 2 : ℝ)) ≠ 0 := by exact_mod_cast hs
    have : ((q 2 : ℝ) : ℂ) - (p 2 : ℝ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hq0.symm)
    have : ((r 2 : ℝ) : ℂ) - (p 2 : ℝ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hr0.symm)
    linear_combination (norm := (field_simp; ring)) planeProj p * (hsum' - hw'')
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have h1 : AffineMap.lineMap p q ((s - p 2) / (q 2 - p 2)) ∈ convexHull ℝ {p, q, r} :=
      segment_subset_convexHull (by simp) (by simp)
        (segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ (Ioc_subset_Icc_self hq))
    have h2 : AffineMap.lineMap p r ((s - p 2) / (r 2 - p 2)) ∈ convexHull ℝ {p, q, r} :=
      segment_subset_convexHull (by simp) (by simp)
        (segment_eq_image_lineMap ℝ p r ▸ mem_image_of_mem _ (Ioc_subset_Icc_self hr))
    rw [← atLevel_linePos hq0] at h1
    rw [← atLevel_linePos hr0] at h2
    have : atLevel s (a • linePos p q s + b • linePos p r s) =
        a • atLevel s (linePos p q s) + b • atLevel s (linePos p r s) := by
      ext i
      fin_cases i <;> simp [atLevel, Complex.add_re, Complex.add_im]
      rw [← add_mul, hab, one_mul]
    rw [mem_sliceSet, this]
    exact convex_convexHull ℝ _ h1 h2 ha hb hab

/-- A height outside a set of points misses its hull. -/
theorem sliceSet_eq_empty {t : Set Space3} {s : ℝ}
    (h : (∀ x ∈ t, s < x 2) ∨ ∀ x ∈ t, x 2 < s) : sliceSet (convexHull ℝ t) s = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
  let f : Space3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ).toLinearMap
  have hf : ∀ x, f x = x 2 := fun x => rfl
  have hz2 : f (atLevel s z) = s := atLevel_apply_two s z
  rcases h with h | h
  · have : f (atLevel s z) ∈ Ioi s := convexHull_min (fun x hx => h x hx : t ⊆ f ⁻¹' Ioi s)
      ((convex_Ioi s).linear_preimage f) hz
    rw [hz2] at this
    exact lt_irrefl s this
  · have : f (atLevel s z) ∈ Iio s := convexHull_min (fun x hx => h x hx : t ⊆ f ⁻¹' Iio s)
      ((convex_Iio s).linear_preimage f) hz
    rw [hz2] at this
    exact lt_irrefl s this

/-! ### Lowest, highest and middle vertices -/

/-- A lowest vertex. -/
def lowest (e : Finset Space3) : Space3 :=
  if h : e.Nonempty then (e.exists_min_image (fun x => x 2) h).choose else 0

/-- A highest vertex. -/
def highest (e : Finset Space3) : Space3 :=
  if h : e.Nonempty then (e.exists_max_image (fun x => x 2) h).choose else 0

open Classical in
/-- A vertex strictly between the lowest and the highest in height. -/
def middle (e : Finset Space3) : Space3 :=
  if h : ∃ x ∈ e, (lowest e) 2 < x 2 ∧ x 2 < (highest e) 2 then h.choose else 0

/-- The moving place on the line through the lowest and the highest vertex. -/
def labelPos (e : Finset Space3) : ℝ →ᵃ[ℝ] ℂ :=
  linePos (lowest e) (highest e)

/-- A vertex below all the others is the lowest. -/
theorem lowest_eq {e : Finset Space3} {x : Space3} (hx : x ∈ e)
    (h : ∀ y ∈ e, y ≠ x → x 2 < y 2) : lowest e = x := by
  rw [lowest, dif_pos ⟨x, hx⟩]
  obtain ⟨hm, hle⟩ := (e.exists_min_image (fun x : Space3 => x 2) ⟨x, hx⟩).choose_spec
  by_contra hne
  exact (h _ hm hne).not_ge (hle x hx)

/-- A vertex above all the others is the highest. -/
theorem highest_eq {e : Finset Space3} {x : Space3} (hx : x ∈ e)
    (h : ∀ y ∈ e, y ≠ x → y 2 < x 2) : highest e = x := by
  rw [highest, dif_pos ⟨x, hx⟩]
  obtain ⟨hm, hle⟩ := (e.exists_max_image (fun x : Space3 => x 2) ⟨x, hx⟩).choose_spec
  by_contra hne
  exact (h _ hm hne).not_ge (hle x hx)

/-- The named vertices of three sorted ones. -/
theorem middle_eq {b m a : Space3} (h₁ : b 2 < m 2) (h₂ : m 2 < a 2) :
    lowest {b, m, a} = b ∧ middle {b, m, a} = m ∧ highest {b, m, a} = a := by
  classical
  have hl : lowest {b, m, a} = b := lowest_eq (by simp) fun y hy hne => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [absurd rfl hne, h₁, h₁.trans h₂]
  have hh : highest {b, m, a} = a := highest_eq (by simp) fun y hy hne => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [h₁.trans h₂, h₂, absurd rfl hne]
  refine ⟨hl, ?_, hh⟩
  have hex : ∃ x ∈ ({b, m, a} : Finset Space3),
      (lowest {b, m, a}) 2 < x 2 ∧ x 2 < (highest {b, m, a}) 2 :=
    ⟨m, by simp, by rw [hl, hh]; exact ⟨h₁, h₂⟩⟩
  rw [middle, dif_pos hex]
  have hspec := hex.choose_spec
  generalize hex.choose = c at hspec ⊢
  obtain ⟨hx, hlo', hhi'⟩ := hspec
  have hlo := (congrArg (fun x : Space3 => x 2) hl).symm.trans_lt hlo'
  have hhi := hhi'.trans_eq (congrArg (fun x : Space3 => x 2) hh)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h
  · rw [h] at hlo; exact absurd hlo (lt_irrefl _)
  · exact h
  · rw [h] at hhi; exact absurd hhi (lt_irrefl _)

/-- The moving place of a pair. -/
theorem labelPos_pair {x y : Space3} (h : x 2 < y 2) : labelPos {x, y} = linePos x y := by
  rw [labelPos, lowest_eq (x := x) (by simp) (by simp [h]),
    highest_eq (x := y) (by simp) (by simp [h])]

/-- Three vertices at different heights sort. -/
theorem exists_sorted {t : Finset Space3} (ht : t.card = 3)
    (hinj : InjOn (fun x : Space3 => x 2) (t : Set Space3)) :
    ∃ b m a, t = {b, m, a} ∧ b 2 < m 2 ∧ m 2 < a 2 := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 ht
  have key : ∀ u ∈ ({x, y, z} : Finset Space3), ∀ w ∈ ({x, y, z} : Finset Space3), u ≠ w →
      u 2 < w 2 ∨ w 2 < u 2 := fun u hu w hw h => lt_or_gt_of_ne fun he => h (hinj hu hw he)
  rcases key x (by simp) y (by simp) hxy with h1 | h1 <;>
    rcases key x (by simp) z (by simp) hxz with h2 | h2 <;>
    rcases key y (by simp) z (by simp) hyz with h3 | h3
  · exact ⟨x, y, z, rfl, h1, h3⟩
  · exact ⟨x, z, y, by rw [Finset.pair_comm], h2, h3⟩
  · exact absurd (h1.trans h3) h2.not_gt
  · exact ⟨z, x, y, by ext; simp; tauto, h2, h1⟩
  · exact ⟨y, x, z, by ext; simp; tauto, h1, h2⟩
  · exact absurd (h3.trans h1) h2.not_gt
  · exact ⟨y, z, x, by ext; simp; tauto, h3, h2⟩
  · exact ⟨z, y, x, by ext; simp; tauto, h3, h1⟩

/-! ### Crossed edges -/

/-- The height has vertices on both sides. -/
def Crosses (s : ℝ) (e : Finset Space3) : Prop :=
  (∃ x ∈ e, x 2 < s) ∧ ∃ x ∈ e, s < x 2

open Classical in
/-- The edges of a triangle that a height crosses. -/
def crossEdges (t : Finset Space3) (s : ℝ) : Finset (Finset Space3) :=
  (t.powersetCard 2).filter (Crosses s)

theorem Crosses.mono {s : ℝ} {e t : Finset Space3} (h : Crosses s e) (hsub : e ⊆ t) :
    Crosses s t :=
  ⟨h.1.imp fun _ hx => ⟨hsub hx.1, hx.2⟩, h.2.imp fun _ hx => ⟨hsub hx.1, hx.2⟩⟩

theorem mem_crossEdges {t e : Finset Space3} {s : ℝ} :
    e ∈ crossEdges t s ↔ e ⊆ t ∧ e.card = 2 ∧ Crosses s e := by
  simp [crossEdges, Finset.mem_powersetCard, and_assoc]

/-- A crossed pair has its moving point in its hull. -/
theorem atLevel_labelPos_mem {e : Finset Space3} {s : ℝ} (he : e.card = 2) (hc : Crosses s e) :
    atLevel s (labelPos e s) ∈ convexHull ℝ (e : Set Space3) := by
  classical
  obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.1 he
  obtain ⟨⟨a, ha, has⟩, c, hc', hcs⟩ := hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc'
  obtain ⟨u, w, huw, hset⟩ : ∃ u w : Space3,
      u 2 < s ∧ s < w 2 ∧ ({x, y} : Finset Space3) = {u, w} := by
    rcases ha with rfl | rfl <;> rcases hc' with rfl | rfl
    · linarith
    · exact ⟨_, _, has, hcs, rfl⟩
    · exact ⟨_, _, has, hcs, Finset.pair_comm _ _⟩
    · linarith
  obtain ⟨hwu, hset⟩ := hset
  rw [hset, labelPos_pair (huw.trans hwu), atLevel_linePos (huw.trans hwu).ne]
  simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_image_lineMap]
  refine mem_image_of_mem _ ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- The moving point is the only point of a crossed pair at the height. -/
theorem eq_labelPos_of_mem {e : Finset Space3} {p : Space3} (he : e.card = 2)
    (hinj : InjOn (fun x : Space3 => x 2) (e : Set Space3))
    (hp : p ∈ convexHull ℝ (e : Set Space3)) : planeProj p = labelPos e (p 2) := by
  classical
  obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.1 he
  simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hp hinj
  rcases lt_or_gt_of_ne fun h => hne (hinj (by simp) (by simp) h) with h | h
  · rw [labelPos_pair h]
    exact eq_linePos_of_mem_segment h.ne hp
  · rw [Finset.pair_comm, labelPos_pair h]
    exact eq_linePos_of_mem_segment h.ne (segment_symm ℝ x y ▸ hp)

/-- **The slice below the middle vertex.** -/
theorem sliceSet_lower {b m a : Space3} {s : ℝ} (h₁ : b 2 < m 2) (h₂ : m 2 < a 2)
    (hs : s ∈ Ioc (b 2) (m 2)) :
    sliceSet (convexHull ℝ (({b, m, a} : Finset Space3) : Set Space3)) s =
      segment ℝ (linePos b a s) (linePos b m s) := by
  classical
  have key : ∀ x : Space3, m 2 ≤ x 2 → (s - b 2) / (x 2 - b 2) ∈ Ioc (0 : ℝ) 1 := fun x hx =>
    ⟨div_pos (by linarith [hs.1]) (by linarith), by
      rw [div_le_one (by linarith)]; linarith [hs.2]⟩
  rw [← sliceSet_triangle (key a h₂.le) (key m le_rfl)]
  congr 2
  ext x
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
  tauto

/-- **The slice above the middle vertex.** -/
theorem sliceSet_upper {b m a : Space3} {s : ℝ} (h₁ : b 2 < m 2) (h₂ : m 2 < a 2)
    (hs : s ∈ Ico (m 2) (a 2)) :
    sliceSet (convexHull ℝ (({b, m, a} : Finset Space3) : Set Space3)) s =
      segment ℝ (linePos b a s) (linePos m a s) := by
  classical
  have key : ∀ x : Space3, x 2 ≤ m 2 → (s - a 2) / (x 2 - a 2) ∈ Ioc (0 : ℝ) 1 := fun x hx =>
    ⟨div_pos_of_neg_of_neg (by linarith [hs.2]) (by linarith), by
      rw [div_le_one_of_neg (by linarith)]; linarith [hs.1]⟩
  rw [linePos_symm (h₁.trans h₂).ne, linePos_symm h₂.ne,
    ← sliceSet_triangle (key b h₁.le) (key m le_rfl)]
  congr 2
  ext x
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
  tauto

/-- The edges crossed below and above the middle vertex. -/
theorem crossEdges_eq {b m a : Space3} {s : ℝ} (h₁ : b 2 < m 2) (h₂ : m 2 < a 2) :
    (s ∈ Ioo (b 2) (m 2) → crossEdges {b, m, a} s = {{b, a}, {b, m}}) ∧
      (s ∈ Ioo (m 2) (a 2) → crossEdges {b, m, a} s = {{b, a}, {m, a}}) := by
  classical
  have hsub : ({b, m, a} : Finset Space3).powersetCard 2 =
      {{b, m}, {b, a}, {m, a}} := by
    have hbm : b ≠ m := fun h => by simp [h] at h₁
    have hma : m ≠ a := fun h => by simp [h] at h₂
    have hba : b ≠ a := fun h => by subst h; linarith
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [Finset.mem_powersetCard]
      rcases he with rfl | rfl | rfl <;>
        exact ⟨by intro x; simp; tauto, Finset.card_pair (by assumption)⟩
    · rw [Finset.card_powersetCard, show ({b, m, a} : Finset Space3).card = 3 from
        Finset.card_eq_three.2 ⟨b, m, a, hbm, hba, hma, rfl⟩,
        show ({{b, m}, {b, a}, {m, a}} : Finset (Finset Space3)).card = 3 from
          Finset.card_eq_three.2
            ⟨{b, m}, {b, a}, {m, a}, fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩]
      · rfl
      all_goals
        simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at h
        have := h b; have := h m; have := h a
        tauto
  refine ⟨fun hs => ?_, fun hs => ?_⟩ <;> obtain ⟨hs₁, hs₂⟩ := hs
  · have n1 : ¬ Crosses s {m, a} := fun ⟨⟨x, hx, h⟩, _⟩ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> linarith
    have p1 : Crosses s {b, m} := ⟨⟨b, by simp, hs₁⟩, m, by simp, hs₂⟩
    have p2 : Crosses s {b, a} := ⟨⟨b, by simp, hs₁⟩, a, by simp, hs₂.trans h₂⟩
    rw [crossEdges, hsub, Finset.filter_insert, if_pos p1, Finset.filter_insert, if_pos p2,
      Finset.filter_singleton, if_neg n1]
    exact Finset.pair_comm _ _
  · have n1 : ¬ Crosses s {b, m} := fun ⟨_, x, hx, h⟩ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> linarith
    have p1 : Crosses s {m, a} := ⟨⟨m, by simp, hs₁⟩, a, by simp, hs₂⟩
    have p2 : Crosses s {b, a} := ⟨⟨b, by simp, h₁.trans hs₁⟩, a, by simp, hs₂⟩
    rw [crossEdges, hsub, Finset.filter_insert, if_neg n1, Finset.filter_insert, if_pos p2,
      Finset.filter_singleton, if_pos p1]

/-- **The slice at a height between the vertices** is the segment between the crossed edges. -/
theorem sliceSet_crossEdges {t : Finset Space3} {s : ℝ} (ht : t.card = 3)
    (hinj : InjOn (fun x : Space3 => x 2) (t : Set Space3)) (hs : ∀ x ∈ t, x 2 ≠ s)
    (hc : Crosses s t) :
    (crossEdges t s).card = 2 ∧ sliceSet (convexHull ℝ (t : Set Space3)) s =
      convexHull ℝ ((fun e => labelPos e s) '' (crossEdges t s : Set (Finset Space3))) := by
  classical
  obtain ⟨b, m, a, rfl, h₁, h₂⟩ := exists_sorted ht hinj
  obtain ⟨⟨x, hx, hxs⟩, y, hy, hys⟩ := hc
  have hbs : b 2 < s := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  have hsa : s < a 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> linarith
  have hbm : b ≠ m := fun h => by simp [h] at h₁
  have hma : m ≠ a := fun h => by simp [h] at h₂
  have hba : b ≠ a := fun h => by subst h; linarith
  rcases lt_or_gt_of_ne (hs m (by simp)) with h | h
  · rw [(crossEdges_eq h₁ h₂).2 ⟨h, hsa⟩, sliceSet_upper h₁ h₂ ⟨h.le, hsa⟩]
    refine ⟨Finset.card_pair fun he => hbm ?_, ?_⟩
    · have := Finset.ext_iff.1 he b
      simp at this
      tauto
    · simp [image_insert_eq, labelPos_pair, h₁.trans h₂, h₂, convexHull_pair]
  · rw [(crossEdges_eq h₁ h₂).1 ⟨hbs, h⟩, sliceSet_lower h₁ h₂ ⟨hbs, h.le⟩]
    refine ⟨Finset.card_pair fun he => hma ?_, ?_⟩
    · have := Finset.ext_iff.1 he m
      simp at this
      tauto
    · simp [image_insert_eq, labelPos_pair, h₁.trans h₂, h₁, convexHull_pair]

/-! ### Slices in a complex -/

variable {T : Finset (Finset Space3)}

/-- Faces of triangles of a complex meet in their common face. -/
theorem convexHull_inter_faces (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    {t u e f : Finset Space3} (ht : t ∈ T) (hu : u ∈ T) (he : e ⊆ t) (hf : f ⊆ u) :
    convexHull ℝ (e : Set Space3) ∩ convexHull ℝ (f : Set Space3) ⊆
      convexHull ℝ ((e : Set Space3) ∩ f) := by
  classical
  have hpart : ∀ {w a c : Finset Space3}, w ∈ T → a ⊆ w → c ⊆ w →
      convexHull ℝ (a : Set Space3) ∩ convexHull ℝ (c : Set Space3) ⊆
        convexHull ℝ ((a : Set Space3) ∩ c) := fun {w a c} hw ha hc => by
    rw [← (hind w hw).convexHull_inter ha hc]
  rintro x ⟨hxe, hxf⟩
  have hx := hint t ht u hu ⟨convexHull_mono (Finset.coe_subset.2 he) hxe,
    convexHull_mono (Finset.coe_subset.2 hf) hxf⟩
  rw [← Finset.coe_inter] at hx
  have h1 := hpart ht he (Finset.inter_subset_left (s₂ := u)) ⟨hxe, hx⟩
  rw [← Finset.coe_inter] at h1
  have h2 := hpart hu (Finset.inter_subset_right.trans Finset.inter_subset_right) hf ⟨h1, hxf⟩
  exact convexHull_mono (fun y hy => by
    simp only [Finset.coe_inter, mem_inter_iff, Finset.mem_coe] at hy ⊢
    exact ⟨hy.1.1, hy.2⟩) h2

/-- Crossed pairs of a complex with the same moving point are equal. -/
theorem eq_of_labelPos_eq (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    {t u e f : Finset Space3} {s : ℝ} (ht : t ∈ T) (hu : u ∈ T) (he : e ⊆ t) (hf : f ⊆ u)
    (he2 : e.card = 2) (hf2 : f.card = 2) (hec : Crosses s e) (hfc : Crosses s f)
    (heq : labelPos e s = labelPos f s) : e = f := by
  classical
  by_contra hne
  have hx := convexHull_inter_faces hind hint ht hu he hf
    ⟨atLevel_labelPos_mem he2 hec, heq ▸ atLevel_labelPos_mem hf2 hfc⟩
  rw [← Finset.coe_inter] at hx
  have hcard : (e ∩ f).card ≤ 1 := by
    by_contra h
    have h1 := Finset.eq_of_subset_of_card_le (s := e ∩ f) Finset.inter_subset_left (by omega)
    have h2 := Finset.eq_of_subset_of_card_le (s := e ∩ f) Finset.inter_subset_right (by omega)
    exact hne (h1.symm.trans h2)
  rcases (e ∩ f).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
  · simp [h0] at hx
  have hsingle : e ∩ f = {v} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun y hy => Finset.card_le_one.1 hcard y hy v hv⟩
  rw [hsingle, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx
  have hvs : v 2 = s := by rw [← hx, atLevel_apply_two]
  obtain ⟨⟨x, hxe, hxs⟩, y, hye, hys⟩ := hec
  have hve := Finset.mem_of_mem_inter_left hv
  obtain ⟨p, q, -, rfl⟩ := Finset.card_eq_two.1 he2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxe hye hve
  rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl <;> rcases hve with rfl | rfl <;>
    linarith

/-- **Two slices meet only at the point of a common edge.** -/
theorem exists_common_edge
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (h3 : ∀ t ∈ T, t.card = 3) {t u : Finset Space3} {s : ℝ} {z : ℂ} (ht : t ∈ T) (hu : u ∈ T)
    (hne : t ≠ u) (hinj : InjOn (fun x : Space3 => x 2) (t : Set Space3))
    (hs : ∀ x ∈ t, x ∈ u → x 2 ≠ s) (hzt : z ∈ sliceSet (convexHull ℝ (t : Set Space3)) s)
    (hzu : z ∈ sliceSet (convexHull ℝ (u : Set Space3)) s) :
    ∃ e, e ⊆ t ∧ e ⊆ u ∧ e.card = 2 ∧ Crosses s e ∧ z = labelPos e s := by
  classical
  have hx := hint t ht u hu ⟨hzt, hzu⟩
  rw [← Finset.coe_inter] at hx
  have hside : Crosses s (t ∩ u) := by
    refine ⟨?_, ?_⟩ <;> by_contra h <;> push Not at h
    · have : z ∈ sliceSet (convexHull ℝ ((t ∩ u : Finset Space3) : Set Space3)) s := hx
      rw [sliceSet_eq_empty (.inl fun x hx' => (h x hx').lt_of_ne' (hs x
        (Finset.mem_of_mem_inter_left hx') (Finset.mem_of_mem_inter_right hx')))] at this
      exact this
    · have : z ∈ sliceSet (convexHull ℝ ((t ∩ u : Finset Space3) : Set Space3)) s := hx
      rw [sliceSet_eq_empty (.inr fun x hx' => (h x hx').lt_of_ne (hs x
        (Finset.mem_of_mem_inter_left hx') (Finset.mem_of_mem_inter_right hx')))] at this
      exact this
  have hcard : (t ∩ u).card = 2 := by
    obtain ⟨⟨x, hx₁, hxs⟩, y, hy₁, hys⟩ := hside
    have h2 : 1 < (t ∩ u).card :=
      Finset.one_lt_card.2 ⟨x, hx₁, y, hy₁, fun h => by subst h; linarith⟩
    have h3' : (t ∩ u).card < 3 := by
      by_contra h
      have h1 := Finset.eq_of_subset_of_card_le (s := t ∩ u) Finset.inter_subset_left
        (by rw [h3 t ht]; omega)
      have h2 := Finset.eq_of_subset_of_card_le (s := t ∩ u) Finset.inter_subset_right
        (by rw [h3 u hu]; omega)
      exact hne (h1.symm.trans h2)
    omega
  refine ⟨t ∩ u, Finset.inter_subset_left, Finset.inter_subset_right, hcard, hside, ?_⟩
  have := eq_labelPos_of_mem hcard
    (hinj.mono (Finset.coe_subset.2 Finset.inter_subset_left)) hx
  simpa using this

end LowDimensionalTopology.Tower
