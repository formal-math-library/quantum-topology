/-
Two ideal triangles and an ideal quadrilateral on one square.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Polygons

/-!
# The triangles and the quadrilaterals in the square

The square without its corners is an ideal quadrilateral, and without the segment between the
midpoints of two opposite sides it consists of two ideal triangles.

## Main definitions

* `Pinching.triangleHomeo`: the two triangles.
* `Pinching.quadrilateralHomeo`: the quadrilaterals.
-/

open Set Topology MeasureTheory UpperHalfPlane
open scoped MatrixGroups ENNReal

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- The points of the region over the segment. -/
theorem regionHomeo_mem_segment {q : Region} : regionHomeo q ∈ Square.segment ↔ q.1.2 = 0 := by
  obtain ⟨hr0, hr1, hr2⟩ := sqrt_one_sub_sq q.2.1
  have hD : 0 < 1 + |q.1.2| * (1 - √(1 - q.1.1 ^ 2)) := by
    have := abs_nonneg q.1.2
    nlinarith
  show q.1.2 / (1 + |q.1.2| * (1 - √(1 - q.1.1 ^ 2))) = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left hD.ne']

/-- The real and the imaginary part of a point of the triangle. -/
theorem mem_chamber_triangle_iff {z : ℍ} :
    z ∈ triangle.chamber ↔ |z.re| ≤ 1 ∧ 1 - z.re ^ 2 ≤ z.im ^ 2 := by
  have h := z.im_pos
  rw [mem_chamber_triangle, height_leftSide, height_bottomSide, height_rightSide,
    le_div_iff₀ h, le_div_iff₀ (mul_pos two_pos h), le_div_iff₀ (mul_pos two_pos h), zero_mul,
    zero_mul, abs_le]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The point of the triangle with given coordinates in the region. -/
def regionPoint (q : Region) (h : q.1.2 ≠ 0) : triangle.chamber :=
  ⟨planePoint q.1.1 |q.1.2|⁻¹ (inv_pos.2 (abs_pos.2 h)), mem_chamber_triangle_iff.2 ⟨q.2.1, by
    rw [planePoint_re, planePoint_im, inv_pow, sq_abs, ← one_div, le_div_iff₀ (by positivity),
      mul_comm]
    exact q.2.2⟩⟩

/-- The point of the region over or under a point of the triangle. -/
def toRegion (s : Bool) (z : triangle.chamber) : Region :=
  ⟨((z : ℍ).re, Square.sign s / (z : ℍ).im), by
    obtain ⟨h1, h2⟩ := mem_chamber_triangle_iff.1 z.2
    have h := (z : ℍ).im_pos
    refine ⟨h1, ?_⟩
    rw [div_pow, sq (Square.sign _), Square.sign_mul_sign, one_div_mul_eq_div,
      div_le_one (by positivity)]
    exact h2⟩

/-- The points of the region that come from the triangle do not lie on the segment. -/
theorem toRegion_ne_zero (s : Bool) (z : triangle.chamber) : (toRegion s z).1.2 ≠ 0 := fun h => by
  have h1 := Square.abs_sign s
  rw [(div_eq_zero_iff.1 h).resolve_right (z : ℍ).im_pos.ne', abs_zero] at h1
  exact zero_ne_one h1

/-- The heights over the sides of the triangle, by the coordinates in the region. -/
theorem triPoint_toRegion (s : Bool) (z : triangle.chamber) : triPoint (toRegion s z).1 =
    (leftSide.height z, bottomSide.height z, (rightSide 0).height z) := by
  have h := (z : ℍ).im_pos
  have h1 : |(toRegion s z).1.2| = 1 / (z : ℍ).im := by
    rw [toRegion, abs_div, abs_of_pos h, Square.abs_sign]
  rw [triPoint, height_leftSide, height_bottomSide, height_rightSide, h1, toRegion]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    ring
  · dsimp only
    field_simp
    ring
  · dsimp only
    field_simp
    ring

/-- **The two triangles** are the complement of the segment in the square. -/
def triangleHomeo : (Σ _ : Bool, triangle.chamber) ≃ₜ (Square.segmentᶜ : Set Square) where
  toFun a := ⟨regionHomeo (toRegion a.1 a.2), fun h =>
    toRegion_ne_zero _ _ (regionHomeo_mem_segment.1 h)⟩
  invFun x :=
    have h : (regionHomeo.symm x.1).1.2 ≠ 0 := fun h => x.2 (by
      rw [← regionHomeo.apply_symm_apply x.1]
      exact regionHomeo_mem_segment.2 h)
    if 0 < (regionHomeo.symm x.1).1.2 then ⟨true, regionPoint _ h⟩ else ⟨false, regionPoint _ h⟩
  left_inv a := by
    obtain ⟨s, z⟩ := a
    simp only [Homeomorph.symm_apply_apply, toRegion]
    have h := (z : ℍ).im_pos
    have h1 : |Square.sign s / (z : ℍ).im|⁻¹ = (z : ℍ).im := by
      rw [abs_div, abs_of_pos h, Square.abs_sign, one_div, inv_inv]
    cases s
    · rw [if_neg (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by simp [Square.sign]) h.le))]
      exact congrArg _ (Subtype.ext (ext_re_im rfl h1))
    · rw [if_pos (div_pos (by simp [Square.sign]) h)]
      exact congrArg _ (Subtype.ext (ext_re_im rfl h1))
  right_inv x := by
    refine Subtype.ext (regionHomeo.symm.injective ?_)
    simp only [Homeomorph.symm_apply_apply]
    have h : (regionHomeo.symm x.1).1.2 ≠ 0 := fun h => x.2 (by
      rw [← regionHomeo.apply_symm_apply x.1]
      exact regionHomeo_mem_segment.2 h)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · split_ifs <;> rfl
    · split_ifs with h1
      · show 1 / |(regionHomeo.symm x.1).1.2|⁻¹ = _
        rw [one_div, inv_inv, abs_of_pos h1]
      · show -1 / |(regionHomeo.symm x.1).1.2|⁻¹ = _
        rw [neg_div, one_div, inv_inv, abs_of_nonpos (not_lt.1 h1), neg_neg]
  continuous_toFun := by
    refine continuous_sigma fun s => Continuous.subtype_mk (regionHomeo.continuous.comp
      (Continuous.subtype_mk ?_ _)) _
    have h1 := continuous_re.comp (continuous_subtype_val (p := (· ∈ triangle.chamber)))
    have h2 := continuous_im.comp (continuous_subtype_val (p := (· ∈ triangle.chamber)))
    exact h1.prodMk ((continuous_const (y := Square.sign s)).div h2 fun z => z.1.im_pos.ne')
  continuous_invFun := by
    have h : ∀ x : (Square.segmentᶜ : Set Square), (regionHomeo.symm x.1).1.2 ≠ 0 := fun x h =>
      x.2 (by
        rw [← regionHomeo.apply_symm_apply x.1]
        exact regionHomeo_mem_segment.2 h)
    have h1 : Continuous fun x : (Square.segmentᶜ : Set Square) => (regionHomeo.symm x.1).1 :=
      continuous_subtype_val.comp (regionHomeo.symm.continuous.comp continuous_subtype_val)
    have h2 : Continuous fun x : (Square.segmentᶜ : Set Square) => regionPoint _ (h x) :=
      Continuous.subtype_mk (continuous_planePoint h1.fst
        (h1.snd.abs.inv₀ fun x => abs_ne_zero.2 (h x)) _) _
    refine Continuous.if (fun x hx => ?_) (continuous_sigmaMk.comp h2) (continuous_sigmaMk.comp h2)
    have h3 := frontier_lt_subset_eq continuous_const h1.snd hx
    exact absurd h3.symm (h x)

/-- The points of the open triangle. -/
theorem mem_openChamber_triangle {z : ℍ} : z ∈ triangle.openChamber ↔
    0 < leftSide.height z ∧ 0 < bottomSide.height z ∧ 0 < (rightSide 0).height z := by
  refine ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => ?_⟩
  fin_cases i
  exacts [h0, h1, h2]

/-- The points of the open quadrilateral. -/
theorem mem_openChamber_quadrilateral {k : ℝ} {hk : 0 < k} {z : ℍ} :
    z ∈ (quadrilateral k hk).openChamber ↔ 0 < leftSide.height z ∧ 0 < bottomSide.height z ∧
      0 < (rightSide k).height z ∧ 0 < (topSide k).height z := by
  refine ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i => ?_⟩
  fin_cases i
  exacts [h0, h1, h2, h3]

/-- The triangle has finite area. -/
theorem volume_triangle : volume triangle.openChamber ≠ ∞ := by
  refine ((measure_mono fun z hz => ?_).trans_lt (volume_triangle_lt_top 0 one_pos)).ne
  obtain ⟨h1, h2⟩ := mem_chamber_triangle_iff.1 (triangle.openChamber_subset hz)
  rw [mem_ofPred_eq, sub_zero]
  exact ⟨h1, by linarith⟩

/-- The quadrilateral has finite area. -/
theorem volume_quadrilateral {k : ℝ} (hk : 0 < k) :
    volume (quadrilateral k hk).openChamber ≠ ∞ := by
  refine ((measure_mono (t := {z : ℍ | |z.re - 0| ≤ 1 ∧ 1 ^ 2 ≤ (z.re - 0) ^ 2 + z.im ^ 2} ∪
    {z : ℍ | |z.re - (1 + 1 / k)| ≤ 1 / k ∧ (1 / k) ^ 2 ≤ (z.re - (1 + 1 / k)) ^ 2 + z.im ^ 2})
    fun z hz => ?_).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2
      ⟨volume_triangle_lt_top 0 one_pos, volume_triangle_lt_top _ (one_div_pos.2 hk)⟩))).ne
  have h := z.im_pos
  obtain ⟨h0, h1, h2, h3⟩ := mem_openChamber_quadrilateral.1 hz
  rw [height_leftSide, lt_div_iff₀ h, zero_mul] at h0
  rw [height_bottomSide, lt_div_iff₀ (by positivity), zero_mul] at h1
  rw [height_rightSide, lt_div_iff₀ (by positivity), zero_mul] at h2
  rw [height_topSide, lt_div_iff₀ h, zero_mul] at h3
  rcases le_total z.re 1 with h4 | h4
  · left
    rw [mem_ofPred_eq, sub_zero, abs_le]
    exact ⟨⟨by linarith, h4⟩, by linarith⟩
  · right
    have h5 : 2 / k = 2 * (1 / k) := by ring
    have h6 : k * (1 / k) = 1 := mul_one_div_cancel hk.ne'
    have h7 := one_div_pos.2 hk
    generalize 1 / k = r at *
    rw [h5] at h3
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    have h8 : r * (k * (z.re ^ 2 + z.im ^ 2) - 2 * (1 + k) * z.re + k + 2) =
        (z.re - (1 + r)) ^ 2 + z.im ^ 2 - r ^ 2 := by
      linear_combination (z.re ^ 2 + z.im ^ 2 - 2 * z.re + 1) * h6
    have h9 := mul_pos h7 h2
    linarith

/-- The sides of the triangles go to the sides of the square. -/
theorem triangleHomeo_mem_openSquare (s : Bool) (z : triangle.chamber) :
    (triangleHomeo ⟨s, z⟩).1.1 ∈ Square.openSquare ↔ (z : ℍ) ∈ triangle.openChamber :=
  (regionHomeo_mem_openSquare _).trans ((triPoint_pos_iff (toRegion_ne_zero s z)).symm.trans (by
    rw [triPoint_toRegion, mem_openChamber_triangle]))

variable {σ k : ℝ} {e : Quad k ≃ₜ Region}

/-- **The quadrilateral** is the square. -/
def quadrilateralHomeo (hk : 0 < k) (e : Quad k ≃ₜ Region) :
    (Σ _ : Unit, (quadrilateral k hk).chamber) ≃ₜ ((∅ : Set Square)ᶜ : Set Square) where
  toFun a := ⟨regionHomeo (e (chamberHomeoQuad k hk a.2)), notMem_empty _⟩
  invFun x := ⟨(), (chamberHomeoQuad k hk).symm (e.symm (regionHomeo.symm x.1))⟩
  left_inv a := by simp
  right_inv x := by simp
  continuous_toFun := Continuous.subtype_mk (continuous_sigma fun _ =>
    regionHomeo.continuous.comp (e.continuous.comp (chamberHomeoQuad k hk).continuous)) _
  continuous_invFun := continuous_sigmaMk.comp ((chamberHomeoQuad k hk).symm.continuous.comp
    (e.symm.continuous.comp (regionHomeo.symm.continuous.comp continuous_subtype_val)))

/-- The sides of the quadrilateral go to the sides of the square. -/
theorem IsMarking.quadrilateralHomeo_mem_openSquare (he : IsMarking σ k e) (hσ : 0 < σ)
    (hk : 0 < k) (hσ' : σ ≤ 1 / 4) (z : (quadrilateral k hk).chamber) :
    (quadrilateralHomeo hk e ⟨(), z⟩).1.1 ∈ Square.openSquare ↔
      (z : ℍ) ∈ (quadrilateral k hk).openChamber := by
  refine (he.mem_openSquare_iff hσ hk hσ' _).trans ?_
  show 0 < leftSide.height z ∧ 0 < (rightSide k).height z ∧
    2 * k * |((topSide k).height z - bottomSide.height z) / 2| <
      leftSide.height z + (rightSide k).height z ↔ _
  rw [mem_openChamber_quadrilateral, height_add_height hk, abs_div, abs_two, ← mul_div_assoc,
    mul_assoc 2, mul_div_cancel_left₀ _ two_ne_zero, mul_lt_mul_iff_right₀ hk, abs_lt]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, by linarith, h1, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, h2, by linarith, by linarith⟩

end ComplementaryLemmas.Pinching
