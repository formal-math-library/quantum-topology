import Canon.Lemmas.BordismPresentation.StringNet.Chain.Polygon
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Twist
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.LocallyFinite
import Canon.PL.Orientable

/-!
# Cone maps between polygons

Two polygons with the same corners and an inner point in each give a map of the plane that is
affine with positive determinant on every sector over a side, carries the corners, the sides and
the two insides to one another, and has the cone map back as inverse.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology

variable {ι : Type*} {s : Set ι} {next : ι → ι} {pos pos' : ι → ℂ} {c c' : ℂ}

/-- The cross product with a fixed vector on the right. -/
noncomputable def crossWith (q : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun v := cross v q
  map_add' u v := by simp only [cross, Complex.add_re, Complex.add_im]; ring
  map_smul' a v := cross_smul_left a v q

@[simp]
theorem crossWith_apply (q v : ℂ) : crossWith q v = cross v q := rfl

/-- The linear part of the map of the sector over side `i` to the one of the other polygon. -/
noncomputable def sectorLinear (next : ι → ι) (pos : ι → ℂ) (c : ℂ) (pos' : ι → ℂ) (c' : ℂ)
    (i : ι) : ℂ →ₗ[ℝ] ℂ :=
  ((cross (pos i - c) (pos (next i) - c))⁻¹ • crossWith (pos (next i) - c)).smulRight
      (pos' i - c') -
    ((cross (pos i - c) (pos (next i) - c))⁻¹ • crossWith (pos i - c)).smulRight
      (pos' (next i) - c')

/-- The affine map of the sector over side `i` to the one of the other polygon. -/
noncomputable def sectorMap (next : ι → ι) (pos : ι → ℂ) (c : ℂ) (pos' : ι → ℂ) (c' : ℂ)
    (i : ι) : ℂ →ᵃ[ℝ] ℂ :=
  (sectorLinear next pos c pos' c' i).toAffineMap +
    AffineMap.const ℝ ℂ (c' - sectorLinear next pos c pos' c' i c)

/-- The point `z` is in the closed sector at `c` over side `i`. -/
def InSector (next : ι → ι) (pos : ι → ℂ) (c : ℂ) (i : ι) (z : ℂ) : Prop :=
  0 ≤ cross (z - c) (pos (next i) - c) ∧ 0 ≤ cross (pos i - c) (z - c)

open Classical in
/-- The cone map of two polygons with inner points `c` and `c'`. -/
noncomputable def coneMap (s : Set ι) (next : ι → ι) (pos : ι → ℂ) (c : ℂ) (pos' : ι → ℂ)
    (c' : ℂ) (z : ℂ) : ℂ :=
  if h : ∃ i ∈ s, InSector next pos c i z then sectorMap next pos c pos' c' h.choose z else c'

theorem cross_sector (i : ι) : cross (pos i - c) (pos (next i) - c) = sideHeight next pos i c := by
  simp only [sideHeight, cross, Complex.sub_re, Complex.sub_im]; ring

theorem sectorMap_apply (i : ι) (z : ℂ) : sectorMap next pos c pos' c' i z =
    c' + (cross (z - c) (pos (next i) - c) / sideHeight next pos i c) • (pos' i - c') +
      (cross (pos i - c) (z - c) / sideHeight next pos i c) • (pos' (next i) - c') := by
  have e : sectorMap next pos c pos' c' i z = c' + sectorLinear next pos c pos' c' i (z - c) := by
    simp [sectorMap, map_sub]; abel
  rw [e, cross_swap (z - c) (pos i - c)]
  simp only [sectorLinear, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    crossWith_apply, cross_sector, smul_eq_mul, div_eq_inv_mul]
  module

/-- Every point is `c` plus its two coordinates times the two corners of a side. -/
theorem eq_add_sector {i : ι} (hi : sideHeight next pos i c ≠ 0) (z : ℂ) :
    z = sectorMap next pos c pos c i z := by
  rw [sectorMap_apply]
  apply smul_right_injective ℂ hi
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ hi]
  rw [← cross_sector]
  apply Complex.ext <;>
    simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

theorem sectorMap_combination {i : ι} (hi : sideHeight next pos i c ≠ 0) (a b : ℝ) :
    sectorMap next pos c pos' c' i (c + a • (pos i - c) + b • (pos (next i) - c)) =
      c' + a • (pos' i - c') + b • (pos' (next i) - c') := by
  have e : c + a • (pos i - c) + b • (pos (next i) - c) - c =
      a • (pos i - c) + b • (pos (next i) - c) := by abel
  have h1 : cross (a • (pos i - c) + b • (pos (next i) - c)) (pos (next i) - c) =
      a * sideHeight next pos i c := by
    rw [cross_swap, cross_add_right, cross_smul_right, cross_smul_right, cross_self, cross_swap,
      cross_sector]; ring
  have h2 : cross (pos i - c) (a • (pos i - c) + b • (pos (next i) - c)) =
      b * sideHeight next pos i c := by
    rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self, cross_sector]; ring
  rw [sectorMap_apply, e, h1, h2, mul_div_cancel_right₀ _ hi, mul_div_cancel_right₀ _ hi]

namespace IsPolygon

variable (h : IsPolygon s next pos) (hc : c ∈ openPolygon s next pos)
include h hc

omit h in
theorem inSector_iff {i : ι} (hi : i ∈ s) {z : ℂ} : InSector next pos c i z ↔
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = c + a • (pos i - c) + b • (pos (next i) - c) := by
  have hD := hc i hi
  constructor
  · intro hz
    exact ⟨_, _, div_nonneg hz.1 hD.le, div_nonneg hz.2 hD.le,
      (eq_add_sector hD.ne' z).trans (sectorMap_apply i z)⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    have e : c + a • (pos i - c) + b • (pos (next i) - c) - c =
        a • (pos i - c) + b • (pos (next i) - c) := by abel
    rw [InSector, e]
    constructor
    · rw [cross_swap, cross_add_right, cross_smul_right, cross_smul_right, cross_self, cross_swap,
        cross_sector]
      nlinarith
    · rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self, cross_sector]
      nlinarith

/-- The sectors cover the plane. -/
theorem exists_inSector (z : ℂ) : ∃ i ∈ s, InSector next pos c i z := by
  rcases eq_or_ne z c with rfl | hz
  · obtain ⟨i, hi⟩ := h.nonempty
    exact ⟨i, hi, by simp [InSector, cross]⟩
  obtain ⟨j, hj, t, ht, l, hl, e⟩ := h.exists_ray hc hz
  refine ⟨j, hj, (inSector_iff hc hj).2 ⟨l * (1 - t), l * t,
    mul_nonneg hl.le (by linarith [ht.2]), mul_nonneg hl.le ht.1, ?_⟩⟩
  rw [e, sidePoint_eq]
  module

/-- A point of a sector other than the centre, and its image, on the ray to a side point. -/
theorem exists_ray_of_inSector {i : ι} (hi : i ∈ s) {z : ℂ} (hz : InSector next pos c i z)
    (hzc : z ≠ c) : ∃ j ∈ s, ∃ t ∈ Ico (0 : ℝ) 1, ∃ l : ℝ, 0 < l ∧
      z = c + l • (sidePoint next pos j t - c) ∧
      sectorMap next pos c pos' c' i z = c' + l • (sidePoint next pos' j t - c') := by
  obtain ⟨a, b, ha, hb, rfl⟩ := (inSector_iff hc hi).1 hz
  rw [sectorMap_combination (hc i hi).ne']
  rcases eq_or_lt_of_le ha with rfl | ha0
  · have hb0 : 0 < b := hb.lt_of_ne' fun e => hzc (by simp [e])
    exact ⟨next i, h.mapsTo hi, 0, ⟨le_rfl, one_pos⟩, b, hb0, by simp, by simp⟩
  · have hab : 0 < a + b := add_pos_of_pos_of_nonneg ha0 hb
    refine ⟨i, hi, b / (a + b), ⟨div_nonneg hb hab.le, (div_lt_one hab).2 (by linarith)⟩, a + b,
      hab, ?_, ?_⟩ <;>
    · simp only [sidePoint_eq, smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hab.ne']
      module

/-- On a sector the cone map is its affine map. -/
theorem coneMap_eq {i : ι} (hi : i ∈ s) {z : ℂ} (hz : InSector next pos c i z) :
    coneMap s next pos c pos' c' z = sectorMap next pos c pos' c' i z := by
  have hex : ∃ i ∈ s, InSector next pos c i z := ⟨i, hi, hz⟩
  rw [coneMap, dif_pos hex]
  rcases eq_or_ne z c with rfl | hzc
  · simp [sectorMap_apply, cross]
  obtain ⟨j, hj, t, ht, l, hl, e, e'⟩ :=
    h.exists_ray_of_inSector hc (pos' := pos') (c' := c') hex.choose_spec.1 hex.choose_spec.2 hzc
  obtain ⟨j₂, hj₂, t₂, ht₂, l₂, hl₂, e₂, e₂'⟩ :=
    h.exists_ray_of_inSector hc (pos' := pos') (c' := c') hi hz hzc
  obtain ⟨rfl, rfl, rfl⟩ :=
    h.ray_unique hc hj hj₂ ht ht₂ hl hl₂ (add_left_cancel (e.symm.trans e₂))
  rw [e', e₂']

theorem coneMap_combination {i : ι} (hi : i ∈ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    coneMap s next pos c pos' c' (c + a • (pos i - c) + b • (pos (next i) - c)) =
      c' + a • (pos' i - c') + b • (pos' (next i) - c') :=
  (h.coneMap_eq hc hi ((inSector_iff hc hi).2 ⟨a, b, ha, hb, rfl⟩)).trans
    (sectorMap_combination (hc i hi).ne' a b)

theorem coneMap_sidePoint {i : ι} (hi : i ∈ s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    coneMap s next pos c pos' c' (sidePoint next pos i t) = sidePoint next pos' i t := by
  have e : ∀ (p : ι → ℂ) (x : ℂ),
      sidePoint next p i t = x + (1 - t) • (p i - x) + t • (p (next i) - x) := fun p x => by
    rw [sidePoint_eq]; module
  rw [e pos c, h.coneMap_combination hc hi (by linarith [ht.2]) ht.1, ← e pos' c']

omit h hc in
theorem isClosed_inSector (i : ι) : IsClosed {z | InSector next pos c i z} := by
  refine (isClosed_le (α := ℝ) continuous_const ?_).inter
    (isClosed_le (α := ℝ) continuous_const ?_) <;>
    · unfold cross; fun_prop

theorem continuous_coneMap : Continuous (coneMap s next pos c pos' c') := by
  have := h.finite.to_subtype
  refine (locallyFinite_of_finite fun i : s => {z | InSector next pos c i z}).continuous
    (iUnion_eq_univ_iff.2 fun z => ?_) (fun i => isClosed_inSector (i := i.1)) fun i => ?_
  · obtain ⟨i, hi, hz⟩ := h.exists_inSector hc z
    exact ⟨⟨i, hi⟩, hz⟩
  · exact (sectorMap next pos c pos' c' i).continuous_of_finiteDimensional.continuousOn.congr
      fun z hz => h.coneMap_eq hc i.2 hz

theorem exists_coneMap_eq (z : ℂ) :
    ∃ i ∈ s, coneMap s next pos c pos' c' z = sectorMap next pos c pos' c' i z := by
  obtain ⟨i, hi, hz⟩ := h.exists_inSector hc z
  exact ⟨i, hi, h.coneMap_eq hc hi hz⟩

variable (hc' : c' ∈ openPolygon s next pos')
include hc'

omit h in
theorem det_sectorMap_pos {i : ι} (hi : i ∈ s) :
    0 < LinearMap.det (sectorMap next pos c pos' c' i).linear := by
  have e : (sectorMap next pos c pos' c' i).linear = sectorLinear next pos c pos' c' i := by
    simp [sectorMap]
  have hD := hc i hi
  rw [e, det_eq_cross]
  have : cross (sectorLinear next pos c pos' c' i 1) (sectorLinear next pos c pos' c' i Complex.I) =
      (sideHeight next pos i c)⁻¹ * sideHeight next pos' i c' := by
    rw [← cross_sector, ← cross_sector]
    simp only [sectorLinear, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      crossWith_apply, smul_eq_mul]
    rw [← cross_sector] at hD
    simp only [cross, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul] at hD ⊢
    field_simp
    ring
  rw [this]
  exact mul_pos (inv_pos.2 hD) (hc' i hi)

theorem isSignedAffineSelectionAt_coneMap (z : ℂ) :
    PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) (coneMap s next pos c pos' c') z := by
  classical
  refine ⟨univ, univ_mem, h.finite.toFinset.image (sectorMap next pos c pos' c'), ?_, fun y _ => ?_⟩
  · simp only [Finset.mem_image, Finite.mem_toFinset]
    rintro _ ⟨i, hi, rfl⟩
    simpa using det_sectorMap_pos hc hc' hi
  · obtain ⟨i, hi, e⟩ := h.exists_coneMap_eq hc (pos' := pos') (c' := c') y
    exact ⟨_, Finset.mem_image.2 ⟨i, h.finite.mem_toFinset.2 hi, rfl⟩, e⟩

/-- The cone map back is the inverse. -/
theorem coneMap_coneMap (h' : IsPolygon s next pos') (z : ℂ) :
    coneMap s next pos' c' pos c (coneMap s next pos c pos' c' z) = z := by
  obtain ⟨i, hi, hz⟩ := h.exists_inSector hc z
  obtain ⟨a, b, ha, hb, rfl⟩ := (inSector_iff hc hi).1 hz
  rw [h.coneMap_combination hc hi ha hb, h'.coneMap_combination hc' hi ha hb]

omit hc' in
/-- The polygon and its inside in the coordinates of a sector. -/
theorem mem_polygon_iff {i : ι} (hi : i ∈ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (c + a • (pos i - c) + b • (pos (next i) - c) ∈ polygon s next pos ↔ a + b ≤ 1) ∧
    (c + a • (pos i - c) + b • (pos (next i) - c) ∈ openPolygon s next pos ↔ a + b < 1) := by
  have key : ∀ j, sideHeight next pos j (c + a • (pos i - c) + b • (pos (next i) - c)) =
      (1 - a - b) * sideHeight next pos j c + a * sideHeight next pos j (pos i) +
        b * sideHeight next pos j (pos (next i)) := fun j => by
    simp only [sideHeight, cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  refine ⟨⟨fun hm => ?_, fun hab j hj => ?_⟩, ⟨fun hm => ?_, fun hab j hj => ?_⟩⟩
  · have := hm i hi
    rw [key, sideHeight_pos, sideHeight_pos_next] at this
    nlinarith [hc i hi]
  · rw [key]
    have := mul_nonneg ha (h.weak j hj i hi)
    have := mul_nonneg hb (h.weak j hj _ (h.mapsTo hi))
    nlinarith [hc j hj]
  · have := hm i hi
    rw [key, sideHeight_pos, sideHeight_pos_next] at this
    nlinarith [hc i hi]
  · rw [key]
    have := mul_nonneg ha (h.weak j hj i hi)
    have := mul_nonneg hb (h.weak j hj _ (h.mapsTo hi))
    nlinarith [mul_pos (show 0 < 1 - a - b by linarith) (hc j hj)]

/-- The cone map carries polygon to polygon and inside to inside. -/
theorem coneMap_mem_iff (h' : IsPolygon s next pos') (z : ℂ) :
    (coneMap s next pos c pos' c' z ∈ polygon s next pos' ↔ z ∈ polygon s next pos) ∧
    (coneMap s next pos c pos' c' z ∈ openPolygon s next pos' ↔ z ∈ openPolygon s next pos) := by
  obtain ⟨i, hi, hz⟩ := h.exists_inSector hc z
  obtain ⟨a, b, ha, hb, rfl⟩ := (inSector_iff hc hi).1 hz
  rw [h.coneMap_combination hc hi ha hb]
  exact ⟨(h'.mem_polygon_iff hc' hi ha hb).1.trans (h.mem_polygon_iff hc hi ha hb).1.symm,
    (h'.mem_polygon_iff hc' hi ha hb).2.trans (h.mem_polygon_iff hc hi ha hb).2.symm⟩

omit hc hc' in
/-- A polygon is in every convex set with its corners. -/
theorem polygon_subset_of_convex {K : Set ℂ} (hK : Convex ℝ K) (hmem : ∀ i ∈ s, pos i ∈ K) :
    polygon s next pos ⊆ K := by
  obtain ⟨c, hc, hcK⟩ := h.exists_center
  intro z hz
  obtain ⟨i, hi, hzi⟩ := h.exists_inSector hc z
  obtain ⟨a, b, ha, hb, rfl⟩ := (IsPolygon.inSector_iff hc hi).1 hzi
  have hab := (h.mem_polygon_iff hc hi ha hb).1.1 hz
  have := hK.sum_mem (t := Finset.univ) (w := ![1 - a - b, a, b])
    (z := ![c, pos i, pos (next i)])
    (fun j _ => by fin_cases j <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
    (fun j _ => by
      fin_cases j
      · exact hcK K hK hmem
      · exact hmem i hi
      · exact hmem _ (h.mapsTo hi))
  rw [Fin.sum_univ_three] at this
  convert this using 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  module

end IsPolygon

end BordismPresentation.StringNets
