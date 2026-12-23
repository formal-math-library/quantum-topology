import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Basic
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StarFlip
import Canon.Other.Proofs.Lemmas.Manifold.PL.ThreeManifoldComplex

/-!
# The closed star of an interior vertex and a change of the sign there

The tetrahedra at an interior vertex of a three-manifold complex form an interior star. When the
value at the vertex changes its sign, the two sides of the level change by the wedge between the
old and the new level in the closed star, which is the cone from the vertex over the two pieces of
level that bound it.

* `Canon.Ends.isInteriorStar_starTets`: the tetrahedra at the vertex.
* `Canon.Ends.nonposSet_eq_union`, `Canon.Ends.nonnegSet_eq_union`: the change of the sides.
* `Canon.Ends.coneOver_rim_union`: the wedge is a cone.
-/

noncomputable section

open Set Geometry
open Canon.TriangleSurface

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {P : E → ℝ} {u : E}

/-- The tetrahedra at a vertex. -/
def starTets (hK : K.faces.Finite) (u : E) : Finset (Finset E) :=
  (topFaces hK 3).filter (u ∈ ·)

/-- The union of the faces at a vertex. -/
def closedStar (K : SimplicialComplex ℝ E) (u : E) : Set E :=
  ⋃ s ∈ {s ∈ K.faces | u ∈ s}, convexHull ℝ (s : Set E)

/-- The values with the sign at one vertex changed. -/
def changedSign (P : E → ℝ) (u : E) : E → ℝ :=
  Function.update P u (-P u)

/-- The part of the closed star of `u` between the level and the level with the sign at `u`
changed. -/
def wedge (K : SimplicialComplex ℝ E) (P : E → ℝ) (u : E) : Set E :=
  {y | y ∈ closedStar K u ∧ vertexMap K P y ≤ 0 ∧ 0 ≤ vertexMap K (changedSign P u) y}

/-- The piece of the level in the closed star. -/
def starLevel (K : SimplicialComplex ℝ E) (P : E → ℝ) (u : E) : Set E :=
  levelSet K P ∩ closedStar K u

/-- Membership among the tetrahedra at a vertex. -/
theorem mem_starTets {hK : K.faces.Finite} {q : Finset E} :
    q ∈ starTets hK u ↔ (q ∈ K.faces ∧ q.card = 4) ∧ u ∈ q := by
  simp [starTets, mem_topFaces]

omit [DecidableEq E] in
/-- The closed star lies in the space. -/
theorem closedStar_subset_space : closedStar K u ⊆ K.space :=
  iUnion₂_subset fun _ hs ↦ K.convexHull_subset_space hs.1

omit [DecidableEq E] in
/-- A point of positive coordinate at the vertex is in its closed star. -/
theorem mem_closedStar_of_pos {y : E} (hy : y ∈ K.space) (hu : 0 < bary K u y) :
    y ∈ closedStar K u := by
  obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hy
  exact mem_biUnion (show s ∈ {s ∈ K.faces | u ∈ s} from ⟨hs, (bary_pos_iff hs hys u).1 hu⟩)
    (openFace_subset_convexHull s hys)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A change of sign twice. -/
theorem changedSign_changedSign (P : E → ℝ) (u : E) : changedSign (changedSign P u) u = P := by
  funext w
  rcases eq_or_ne w u with rfl | hw <;> simp [changedSign, *]

/-- The map with the changed value. -/
theorem vertexMap_changedSign (P : E → ℝ) {y : E} (hy : y ∈ K.space) :
    vertexMap K (changedSign P u) y = vertexMap K P y - 2 * P u * bary K u y := by
  obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
  rw [vertexMap_eq_sum ht hyt, vertexMap_eq_sum ht hyt]
  by_cases hu : u ∈ t
  · rw [← Finset.add_sum_erase t _ hu, ← Finset.add_sum_erase t _ hu,
      Finset.sum_congr rfl fun w hw ↦ by
        rw [changedSign, Function.update_of_ne (Finset.ne_of_mem_erase hw)]]
    simp only [changedSign, Function.update_self, smul_eq_mul]
    ring
  · rw [(bary_spec ht hyt).2.1 u hu, Finset.sum_congr rfl fun w hw ↦ by
      rw [changedSign, Function.update_of_ne fun he : w = u ↦ hu (he ▸ hw)]]
    ring

variable (hu : P u < 0)
include hu

/-- The map grows when a negative value becomes positive. -/
theorem vertexMap_le_changedSign {y : E} (hy : y ∈ K.space) :
    vertexMap K P y ≤ vertexMap K (changedSign P u) y := by
  obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
  rw [vertexMap_changedSign P hy]
  nlinarith [(bary_spec ht hyt).1 u]

/-- The old nonpositive side is the new one with the wedge. -/
theorem nonposSet_eq_union :
    nonposSet K P = nonposSet K (changedSign P u) ∪ wedge K P u := by
  ext y
  constructor
  · rintro ⟨hy, h⟩
    rcases le_or_gt (vertexMap K (changedSign P u) y) 0 with h' | h'
    · exact .inl ⟨hy, h'⟩
    refine .inr ⟨mem_closedStar_of_pos hy ?_, h, h'.le⟩
    rw [vertexMap_changedSign P hy] at h'
    nlinarith
  · rintro (⟨hy, h⟩ | ⟨hy, h, -⟩)
    · exact ⟨hy, (vertexMap_le_changedSign hu hy).trans h⟩
    · exact ⟨closedStar_subset_space hy, h⟩

/-- The new nonnegative side is the old one with the wedge. -/
theorem nonnegSet_eq_union :
    nonnegSet K (changedSign P u) = nonnegSet K P ∪ wedge K P u := by
  ext y
  constructor
  · rintro ⟨hy, h⟩
    rcases le_or_gt 0 (vertexMap K P y) with h' | h'
    · exact .inl ⟨hy, h'⟩
    refine .inr ⟨mem_closedStar_of_pos hy ?_, h'.le, h⟩
    rw [vertexMap_changedSign P hy] at h
    nlinarith
  · rintro (⟨hy, h⟩ | ⟨hy, -, h⟩)
    · exact ⟨hy, h.trans (vertexMap_le_changedSign hu hy)⟩
    · exact ⟨closedStar_subset_space hy, h⟩

/-- The new nonpositive side meets the wedge in the new piece of level. -/
theorem nonposSet_inter_wedge :
    nonposSet K (changedSign P u) ∩ wedge K P u = starLevel K (changedSign P u) u := by
  ext y
  constructor
  · rintro ⟨⟨hy, h⟩, hst, -, h'⟩
    exact ⟨⟨hy, le_antisymm h h'⟩, hst⟩
  · rintro ⟨⟨hy, h⟩, hst⟩
    exact ⟨⟨hy, h.le⟩, hst, (vertexMap_le_changedSign hu hy).trans h.le, h.ge⟩

/-- The old nonnegative side meets the wedge in the old piece of level. -/
theorem nonnegSet_inter_wedge : nonnegSet K P ∩ wedge K P u = starLevel K P u := by
  ext y
  constructor
  · rintro ⟨⟨hy, h⟩, hst, h', -⟩
    exact ⟨⟨hy, le_antisymm h' h⟩, hst⟩
  · rintro ⟨⟨hy, h⟩, hst⟩
    exact ⟨⟨hy, h.ge⟩, hst, h.le, h.ge.trans (vertexMap_le_changedSign hu hy)⟩

/-- The two pieces of level meet where the coordinate at the vertex is zero. -/
theorem starLevel_inter :
    starLevel K P u ∩ starLevel K (changedSign P u) u =
      starLevel K P u ∩ {y | bary K u y = 0} := by
  ext y
  constructor
  · rintro ⟨h, ⟨hy, h'⟩, -⟩
    rw [vertexMap_changedSign P hy, h.1.2] at h'
    refine ⟨h, ?_⟩
    rcases mul_eq_zero.1 (show 2 * P u * bary K u y = 0 by linarith) with h0 | h0
    · linarith
    · exact h0
  · rintro ⟨h, hb⟩
    refine ⟨h, ⟨h.1.1, ?_⟩, h.2⟩
    rw [vertexMap_changedSign P h.1.1, h.1.2, show bary K u y = 0 from hb]
    ring

omit hu in
/-- Off the pieces in the closed star the two levels agree. -/
theorem levelSet_diff :
    levelSet K (changedSign P u) \ starLevel K (changedSign P u) u =
      levelSet K P \ starLevel K P u := by
  have key : ∀ y ∈ K.space, y ∉ closedStar K u →
      vertexMap K (changedSign P u) y = vertexMap K P y := fun y hy hst ↦ by
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    have : bary K u y = 0 := le_antisymm (not_lt.1 fun h ↦ hst (mem_closedStar_of_pos hy h))
      ((bary_spec ht hyt).1 u)
    rw [vertexMap_changedSign P hy, this]
    ring
  ext y
  constructor <;> rintro ⟨⟨hy, h⟩, hn⟩ <;>
    have hst : y ∉ closedStar K u := fun h' ↦ hn ⟨⟨hy, h⟩, h'⟩
  · exact ⟨⟨hy, key y hy hst ▸ h⟩, fun h' ↦ hst h'.2⟩
  · exact ⟨⟨hy, (key y hy hst).trans h⟩, fun h' ↦ hst h'.2⟩

/-- The two pieces of level are where the part of the map off the vertex balances the vertex. -/
theorem mem_starLevel_union_iff {y : E} (hy : y ∈ closedStar K u) :
    y ∈ starLevel K P u ∪ starLevel K (changedSign P u) u ↔
      |vertexMap K P y - bary K u y * P u| = -bary K u y * P u := by
  have hyK := closedStar_subset_space hy
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
  have hnn := (bary_spec hs.1 hys).1 u
  rw [abs_eq (by nlinarith)]
  simp only [mem_union, starLevel, levelSet, mem_inter_iff, mem_ofPred_eq, hyK, hy, true_and,
    and_true, vertexMap_changedSign P hyK]
  constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)

omit hu in
/-- The wedge is where the part of the map off the vertex is outweighed by the vertex. -/
theorem mem_wedge_iff {y : E} :
    y ∈ wedge K P u ↔ y ∈ closedStar K u ∧
      |vertexMap K P y - bary K u y * P u| ≤ -bary K u y * P u := by
  simp only [wedge, mem_ofPred_eq, and_congr_right_iff, abs_le]
  intro hy
  rw [vertexMap_changedSign P (closedStar_subset_space hy)]
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by linarith, by linarith⟩

omit hu in
/-- The coordinates along a segment from the vertex, in a face at it. -/
theorem bary_add_smul {s : Finset E} (hs : s ∈ K.faces) (hus : u ∈ s) {y : E}
    (hy : y ∈ convexHull ℝ (s : Set E)) {a : ℝ}
    (ha : ∀ w ∈ s, 0 ≤ a * bary K w y + if w = u then 1 - a else 0) :
    u + a • (y - u) ∈ convexHull ℝ (s : Set E) ∧
      bary K u (u + a • (y - u)) = 1 - a * (1 - bary K u y) ∧
      vertexMap K P (u + a • (y - u)) = P u + a * (vertexMap K P y - P u) := by
  obtain ⟨-, -, hsum, hrep⟩ := bary_spec hs hy
  set w : E → ℝ := fun x ↦ a * bary K x y + if x = u then 1 - a else 0 with hw
  have hw1 : ∑ x ∈ s, w x = 1 := by
    simp [hw, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hus]
  have hwp : ∑ x ∈ s, w x • x = u + a • (y - u) := by
    simp only [hw, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hrep]
    simp [hus, sub_smul, smul_sub]
    abel
  have hmem : u + a • (y - u) ∈ convexHull ℝ (s : Set E) :=
    Finset.mem_convexHull'.2 ⟨w, ha, hw1, hwp⟩
  have hb : ∀ x ∈ s, bary K x (u + a • (y - u)) = w x := fun x hx ↦ by
    rw [← hwp, bary_eq hs ha hw1, if_pos hx]
  refine ⟨hmem, ?_, ?_⟩
  · rw [hb u hus, hw]
    simp
    ring
  · rw [vertexMap_eq_sum hs hmem, vertexMap_eq_sum hs hy, Finset.sum_congr rfl fun x hx ↦ by
      rw [hb x hx]]
    simp only [hw, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', hus, if_true, mul_assoc, ← Finset.mul_sum]
    ring

/-- Segments from the vertex to the two pieces of level meet only at the vertex. -/
theorem coneOver_rim_unique :
    ∀ y ∈ starLevel K P u ∪ starLevel K (changedSign P u) u,
    ∀ z ∈ starLevel K P u ∪ starLevel K (changedSign P u) u,
    ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1,
      u + a • (y - u) = u + b • (z - u) → y = z ∧ a = b := by
  intro y hy z hz a ha b hb he
  have data : ∀ y ∈ starLevel K P u ∪ starLevel K (changedSign P u) u, ∀ a ∈ Ioc (0 : ℝ) 1,
      bary K u (u + a • (y - u)) = 1 - a * (1 - bary K u y) ∧
      |vertexMap K P (u + a • (y - u)) - bary K u (u + a • (y - u)) * P u| =
        a * (-bary K u y * P u) := fun y hy a ha ↦ by
    have hst : y ∈ closedStar K u := hy.elim (·.2) (·.2)
    have h := (mem_starLevel_union_iff hu hst).1 hy
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hst
    obtain ⟨-, h1, h2⟩ := bary_add_smul (P := P) hs.1 hs.2 hys (a := a) fun w _ ↦ by
      have := (bary_spec hs.1 hys).1 w
      split_ifs <;> nlinarith [ha.1, ha.2]
    refine ⟨h1, ?_⟩
    rw [h2, h1, show P u + a * (vertexMap K P y - P u) - (1 - a * (1 - bary K u y)) * P u =
      a * (vertexMap K P y - bary K u y * P u) by ring, abs_mul, abs_of_pos ha.1, h]
  obtain ⟨hy1, hy2⟩ := data y hy a ha
  obtain ⟨hz1, hz2⟩ := data z hz b hb
  rw [he, hz1] at hy1
  rw [he, hz2] at hy2
  have hab : a = b := by
    have hyz : a * bary K u y = b * bary K u z :=
      mul_left_cancel₀ hu.ne (by linarith)
    linarith
  subst hab
  exact ⟨sub_left_injective (smul_right_injective E ha.1.ne' (add_left_cancel he)), rfl⟩

/-- The wedge is the cone from the vertex over the two pieces of level. -/
theorem coneOver_rim_union (hrim : (starLevel K P u ∪ starLevel K (changedSign P u) u).Nonempty) :
    coneOver u (starLevel K P u ∪ starLevel K (changedSign P u) u) = wedge K P u := by
  ext p
  constructor
  · rintro ⟨⟨y, a⟩, ⟨hy, ha⟩, rfl⟩
    have hst : y ∈ closedStar K u := hy.elim (·.2) (·.2)
    have h := (mem_starLevel_union_iff hu hst).1 hy
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hst
    obtain ⟨hmem, h1, h2⟩ := bary_add_smul (P := P) hs.1 hs.2 hys (a := a) fun w _ ↦ by
      have := (bary_spec hs.1 hys).1 w
      split_ifs <;> nlinarith [ha.1, ha.2]
    refine mem_wedge_iff.2 ⟨mem_biUnion hs hmem, ?_⟩
    rw [h2, h1, show P u + a * (vertexMap K P y - P u) - (1 - a * (1 - bary K u y)) * P u =
      a * (vertexMap K P y - bary K u y * P u) by ring, abs_mul, abs_of_nonneg ha.1, h]
    nlinarith [ha.1, ha.2]
  · intro hp
    obtain ⟨hst, hle⟩ := mem_wedge_iff.1 hp
    obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 hst
    obtain ⟨hnn, -, hsum, -⟩ := bary_spec hs.1 hps
    -- the scale of the point
    set a := |vertexMap K P p - bary K u p * P u| / -P u + (1 - bary K u p) with hadef
    have ha0 : 0 ≤ a := by
      have := hsum ▸ Finset.single_le_sum (fun w _ ↦ hnn w) hs.2
      have : 0 ≤ |vertexMap K P p - bary K u p * P u| / -P u :=
        div_nonneg (abs_nonneg _) (by linarith)
      linarith
    have ha1 : a ≤ 1 := by
      have : |vertexMap K P p - bary K u p * P u| / -P u ≤ bary K u p := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    rcases ha0.eq_or_lt with ha | ha
    · obtain ⟨y, hy⟩ := hrim
      refine ⟨(y, 0), ⟨hy, left_mem_Icc.2 zero_le_one⟩, ?_⟩
      simp only [zero_smul, add_zero]
      have hb : bary K u p = 1 := by
        have := hsum ▸ Finset.single_le_sum (fun w _ ↦ hnn w) hs.2
        have : 0 ≤ |vertexMap K P p - bary K u p * P u| / -P u :=
          div_nonneg (abs_nonneg _) (by linarith)
        linarith
      obtain ⟨-, -, -, hrep⟩ := bary_spec hs.1 hps
      rw [← hrep, ← Finset.add_sum_erase s _ hs.2, hb, one_smul, Finset.sum_eq_zero, add_zero]
      intro w hw
      have := Finset.sum_erase_add s (fun w ↦ bary K w p) hs.2
      simp only [hsum, hb, add_eq_right] at this
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hnn x).1 this w hw, zero_smul]
    obtain ⟨hmem, h1, h2⟩ := bary_add_smul (P := P) hs.1 hs.2 hps (a := a⁻¹) fun w _ ↦ by
      split_ifs with hw
      · subst hw
        have : 1 - bary K w p ≤ a := by
          have : 0 ≤ |vertexMap K P p - bary K w p * P w| / -P w :=
            div_nonneg (abs_nonneg _) (by linarith)
          linarith
        rw [show a⁻¹ * bary K w p + (1 - a⁻¹) = a⁻¹ * (a - (1 - bary K w p)) by field_simp; ring]
        exact mul_nonneg (inv_nonneg.2 ha0) (by linarith)
      · simpa using mul_nonneg (inv_nonneg.2 ha0) (hnn w)
    refine ⟨(u + a⁻¹ • (p - u), a), ⟨?_, ha0, ha1⟩, ?_⟩
    · refine (mem_starLevel_union_iff hu (mem_biUnion hs hmem)).2 ?_
      rw [h2, h1, show P u + a⁻¹ * (vertexMap K P p - P u) -
        (1 - a⁻¹ * (1 - bary K u p)) * P u =
        a⁻¹ * (vertexMap K P p - bary K u p * P u) by ring, abs_mul,
        abs_of_pos (inv_pos.2 ha)]
      have hX : |vertexMap K P p - bary K u p * P u| = -(a - (1 - bary K u p)) * P u := by
        have := hu.ne
        rw [hadef]
        field_simp
        ring
      rw [hX]
      field_simp
    · simp [smul_smul, mul_inv_cancel₀ ha.ne']

end Canon.Ends

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LinearOrder E] {K : SimplicialComplex ℝ E} {U : Set E} {f : E → Fin 3 → ℝ} {u : E}

omit [FiniteDimensional ℝ E] [LinearOrder E] in
/-- Near an interior vertex every face at it has a point in the chart. -/
theorem exists_mem_openFace_chart (hf : IsPLChartOn 3 K.space U f) (huU : u ∈ U)
    {c : Finset E} (huc : u ∈ c) :
    ∃ y ∈ openFace c, y ∈ U :=
  exists_mem_openFace_inter (subset_convexHull ℝ _ (Finset.mem_coe.2 huc)) hf.isOpen huU

/-- Every face at an interior vertex lies in a tetrahedron at it. -/
theorem exists_starTets_superset (hK : K.faces.Finite) (hf : IsPLChartOn 3 K.space U f)
    (huU : u ∈ U) {c : Finset E} (hc : c ∈ K.faces) (huc : u ∈ c) :
    ∃ q ∈ starTets hK u, c ⊆ q := by
  obtain ⟨y, hy, hyU⟩ := exists_mem_openFace_chart hf huU huc
  obtain ⟨q, hq, hcq⟩ := exists_facet_superset hK hc
  exact ⟨q, mem_starTets.2 ⟨⟨hq.1, card_facet hK hf hy hyU hq hcq⟩, hcq huc⟩, hcq⟩

/-- The tetrahedra at an interior vertex are an interior star. -/
theorem isInteriorStar_starTets (hK : K.faces.Finite) (hu : ({u} : Finset E) ∈ K.faces)
    (hf : IsPLChartOn 3 K.space U f) (huU : u ∈ U) (hint : u ∉ plBoundary 3 K.space) :
    IsInteriorStar (starTets hK u) u := by
  have hdeg : ∀ c : Finset E, u ∈ c → degree (starTets hK u) c = degree (topFaces hK 3) c :=
    fun c huc ↦ by
      rw [degree, degree, starTets, Finset.filter_filter]
      exact congrArg Finset.card (Finset.filter_congr fun q _ ↦ ⟨And.right, fun h ↦ ⟨h huc, h⟩⟩)
  have hno : ∀ t : Finset E, t.card = 3 → u ∈ t → degree (topFaces hK 3) t ≠ 1 :=
    fun t ht hut hd ↦ hint ((mem_plBoundary_iff_isBoundaryFace hK hf hu
      (openFace_singleton u ▸ mem_singleton u) huU).2
      ⟨t, ht, Finset.singleton_subset_iff.2 hut, hd⟩)
  refine ⟨?_, fun q hq ↦ (mem_starTets.1 hq).1.2, fun q hq ↦ (mem_starTets.1 hq).2,
    fun t ht hut ⟨q, hq, htq⟩ ↦ ?_, fun c huc _ q hq hcq q' hq' hcq' ↦ ?_, fun c hc huc hc2 ↦ ?_⟩
  · obtain ⟨q, hq, -⟩ := exists_starTets_superset hK hf huU hu (Finset.mem_singleton_self u)
    exact ⟨q, hq⟩
  · have htf := K.down_closed (mem_starTets.1 hq).1.1 htq ⟨u, hut⟩
    obtain ⟨y, hy, hyU⟩ := exists_mem_openFace_chart hf huU hut
    have h1 := card_filter_topFaces hK hf htf ht hy hyU
    have h2 := hno t ht hut
    rw [hdeg t hut]
    simp only [degree] at h2 ⊢
    omega
  · obtain ⟨⟨hqf, hq4⟩, -⟩ := mem_starTets.1 hq
    obtain ⟨⟨hqf', hq4'⟩, -⟩ := mem_starTets.1 hq'
    have hcf := K.down_closed hqf hcq ⟨u, huc⟩
    obtain ⟨y, hy, hyU⟩ := exists_mem_openFace_chart hf huU huc
    refine Relation.ReflTransGen.mono (fun a b hab ↦ ?_) _ _
      (reflTransGen_adjAround hK hf hcf hy hyU hqf hcq hq4 hqf' hcq' hq4')
    obtain ⟨⟨ha, hca, hac⟩, ⟨hb, hcb, hbc⟩, hab⟩ := hab
    exact ⟨mem_starTets.2 ⟨⟨ha, hac⟩, hca huc⟩, mem_starTets.2 ⟨⟨hb, hbc⟩, hcb huc⟩, a ∩ b, hab,
      Finset.subset_inter hca hcb, Finset.inter_subset_left, Finset.inter_subset_right⟩
  · obtain ⟨-, q, hq, hcq⟩ := mem_simplices.1 hc
    have hcf := K.down_closed (mem_starTets.1 hq).1.1 hcq ⟨u, huc⟩
    obtain ⟨y, hy, hyU⟩ := exists_mem_openFace_chart hf huU huc
    have hsum := euler_star_eq hK hf hcf hy hyU
    have hb : ¬ IsBoundaryFace (topFaces hK 3) c := fun ⟨t, ht, hct, hd⟩ ↦ hno t ht (hct huc) hd
    rw [← mem_plBoundary_iff_isBoundaryFace hK hf hcf hy hyU] at hb
    rw [if_neg hb] at hsum
    have hset : (simplices (starTets hK u)).filter (c ⊆ ·) = hK.toFinset.filter (c ⊆ ·) := by
      ext s
      simp only [Finset.mem_filter, mem_simplices, hK.mem_toFinset]
      exact ⟨fun ⟨⟨hne, r, hr, hsr⟩, hcs⟩ ↦
          ⟨K.down_closed (mem_starTets.1 hr).1.1 hsr hne, hcs⟩,
        fun ⟨hs, hcs⟩ ↦ ⟨⟨⟨u, hcs huc⟩,
          exists_starTets_superset hK hf huU hs (hcs huc)⟩, hcs⟩⟩
    have hflip : ∀ t ∈ hK.toFinset.filter (c ⊆ ·), (-1 : ℤ) ^ t.card = -(-1) ^ (t.card - 1) :=
      fun t ht ↦ by
        obtain ⟨k, hk⟩ : ∃ k, t.card = k + 1 := ⟨t.card - 1, by
          have := (K.nonempty_of_mem_faces
            (hK.mem_toFinset.1 (Finset.mem_filter.1 ht).1)).card_pos
          omega⟩
        simp [hk, pow_succ]
    rw [starCount, alternatingCount, hset, Finset.sum_congr rfl hflip, Finset.sum_neg_distrib, hsum]
    norm_num

end Canon.Ends
