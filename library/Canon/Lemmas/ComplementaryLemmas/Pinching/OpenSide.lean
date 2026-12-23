/-
A side of the square without its ends, and the ideal triangle that is left without it.
-/
import Canon.Lemmas.ComplementaryLemmas.Orbifold.Suborbifold
import Canon.Lemmas.ComplementaryLemmas.Pinching.Pinched

/-!
# An open side of the square

The square without its corners is an ideal triangle when one side is taken away. This side, whose
ends are missing, is a one-dimensional suborbifold that is not compact.

## Main definitions and results

* `Pinching.Square.side`, `Pinching.Square.isSuborbifold_side`,
  `Pinching.Square.not_isCompact_side`.
* `Pinching.sideHomeo`: the triangle.
-/

open Set Topology UpperHalfPlane

noncomputable section

namespace ComplementaryLemmas.Pinching

namespace Square

/-- The lower side of the square, without its ends. -/
def side : Set Square := {x | x.1 1 = -1}

/-- The collar is symmetric in the two coordinates. -/
theorem swap_mem (y : collar) : !₂[y.1 1, y.1 0] ∈ collar := by
  have h : |y.1 0| + |y.1 1| < 1 := y.2
  rwa [add_comm] at h

/-- The collar with the coordinates in the other order. -/
def swap : collar ≃ₜ collar where
  toFun y := ⟨!₂[y.1 1, y.1 0], swap_mem y⟩
  invFun y := ⟨!₂[y.1 1, y.1 0], swap_mem y⟩
  left_inv _ := Subtype.ext (ext_plane rfl rfl)
  right_inv _ := Subtype.ext (ext_plane rfl rfl)
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- The points of the collar over the side. -/
theorem sideProj_swap_mem_side (y : collar) :
    sideProj (true, false) (swap y) ∈ side ↔ y.1 1 = 0 := by
  show -1 * (1 - |y.1 1|) = -1 ↔ _
  rw [← abs_eq_zero]
  constructor <;> intro h <;> linarith

/-- **The open side is a one-dimensional suborbifold.** -/
theorem isSuborbifold_side : orbifold.IsSuborbifold 1 side := by
  have hmem : sideChart (true, false) ∈ orbifold.atlas := Or.inr ⟨_, rfl⟩
  refine ⟨one_le_two, fun x hx => ⟨_,
    Suborbifold.isChart_changeChart (FreeChart.isChart_of_mem hmem) swap, ?_, ?_⟩⟩
  · have h1 : x.1 1 = -1 := hx
    have h2 : toSide (true, false) x ∈ collar := by
      show |1 - -1 * x.1 1| + |x.1 0| < 1
      rw [h1]
      have h3 := x.2.2.2.resolve_right (by rw [h1]; norm_num)
      simpa using h3
    obtain ⟨y, hy⟩ := mem_range_sideProj.2 h2
    exact ⟨swap.symm y, (congrArg (sideProj _) (swap.apply_symm_apply y)).trans hy⟩
  · ext y
    refine (sideProj_swap_mem_side y).trans ⟨fun h i hi => ?_, fun h => h 1 le_rfl⟩
    obtain rfl : i = 1 := Fin.ext (by omega)
    exact h

/-- **The open side is not compact.** -/
theorem not_isCompact_side : ¬ IsCompact side := fun h => by
  have h1 := (h.image (f := fun x : Square => x.1 0) (by fun_prop)).isClosed
  have h2 : (fun x : Square => x.1 0) '' side = Ioo (-1) 1 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h3 : x.1 1 = -1 := hx
      exact abs_lt.1 (x.2.2.2.resolve_right (by rw [h3]; norm_num))
    · intro ht
      have h3 : |t| < 1 := abs_lt.2 ht
      exact ⟨⟨!₂[t, -1], h3.le, by simp, Or.inl h3⟩, rfl, rfl⟩
  rw [h2] at h1
  have h3 := h1.closure_eq
  rw [closure_Ioo (by norm_num)] at h3
  exact lt_irrefl _ (h3 ▸ right_mem_Icc.2 (by norm_num) : (1 : ℝ) ∈ Ioo (-1) 1).2

/-- Stretching the upper half of the square to the whole square. -/
def double : {x : Square // 0 < x.1 1} ≃ₜ (sideᶜ : Set Square) where
  toFun x := ⟨⟨!₂[x.1.1 0, 2 * x.1.1 1 - 1], x.1.2.1, by
      have h1 := (abs_le.1 x.1.2.2.1).2
      have h2 := x.2
      show |2 * x.1.1 1 - 1| ≤ 1
      exact abs_le.2 ⟨by linarith, by linarith⟩, by
      refine x.1.2.2.2.imp_right fun h => ?_
      have h1 := (abs_lt.1 h).2
      have h2 := x.2
      show |2 * x.1.1 1 - 1| < 1
      exact abs_lt.2 ⟨by linarith, by linarith⟩⟩, fun h => by
    have h1 : 2 * x.1.1 1 - 1 = -1 := h
    linarith [x.2]⟩
  invFun x :=
    have h0 : -1 < x.1.1 1 := (abs_le.1 x.1.2.2.1).1.lt_of_ne fun h => x.2 h.symm
    ⟨⟨!₂[x.1.1 0, (x.1.1 1 + 1) / 2], x.1.2.1, by
      have h1 := (abs_le.1 x.1.2.2.1).2
      show |(x.1.1 1 + 1) / 2| ≤ 1
      exact abs_le.2 ⟨by linarith, by linarith⟩, by
      refine x.1.2.2.2.imp_right fun h => ?_
      have h1 := (abs_lt.1 h).2
      show |(x.1.1 1 + 1) / 2| < 1
      exact abs_lt.2 ⟨by linarith, by linarith⟩⟩, by
    show 0 < (x.1.1 1 + 1) / 2
    linarith⟩
  left_inv x := Subtype.ext (Subtype.ext (ext_plane rfl (by
    show (2 * x.1.1 1 - 1 + 1) / 2 = x.1.1 1
    ring)))
  right_inv x := Subtype.ext (Subtype.ext (ext_plane rfl (by
    show 2 * ((x.1.1 1 + 1) / 2) - 1 = x.1.1 1
    ring)))
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _

/-- Stretching maps the sides to the sides. -/
theorem double_mem_openSquare (x : {x : Square // 0 < x.1 1}) :
    (double x).1.1 ∈ openSquare ↔ x.1.1 ∈ openSquare := by
  have h1 := x.2
  show |x.1.1 0| < 1 ∧ |2 * x.1.1 1 - 1| < 1 ↔ |x.1.1 0| < 1 ∧ |x.1.1 1| < 1
  rw [abs_lt (a := 2 * x.1.1 1 - 1), abs_lt (a := x.1.1 1)]
  constructor
  · rintro ⟨h, h2, h3⟩
    exact ⟨h, by linarith, by linarith⟩
  · rintro ⟨h, h2, h3⟩
    exact ⟨h, by linarith, by linarith⟩

end Square

/-- One of the two triangles is the upper half of the square. -/
theorem triangleHomeo_pos_iff (s : Bool) (z : triangle.chamber) :
    0 < (triangleHomeo ⟨s, z⟩).1.1 1 ↔ s = true := by
  obtain ⟨hr0, hr1, hr2⟩ := sqrt_one_sub_sq (toRegion s z).2.1
  have hD : 0 < 1 + |(toRegion s z).1.2| * (1 - √(1 - (toRegion s z).1.1 ^ 2)) := by
    have := abs_nonneg (toRegion s z).1.2
    nlinarith
  have h := (z : ℍ).im_pos
  show 0 < (toRegion s z).1.2 / (1 + |(toRegion s z).1.2| * (1 - √(1 - (toRegion s z).1.1 ^ 2))) ↔ _
  rw [div_pos_iff_of_pos_right hD]
  show 0 < Square.sign s / (z : ℍ).im ↔ _
  rw [div_pos_iff_of_pos_right h]
  cases s <;> simp [Square.sign]

/-- The points of the upper half of the square do not lie on the segment. -/
theorem notMem_segment (x : {x : Square // 0 < x.1 1}) : x.1 ∈ Square.segmentᶜ :=
  fun h => x.2.ne' h

/-- **Without an open side the square is an ideal triangle.** -/
def sideHomeo : (Σ _ : Unit, triangle.chamber) ≃ₜ (Square.sideᶜ : Set Square) where
  toFun a := Square.double ⟨triangleHomeo ⟨true, a.2⟩, (triangleHomeo_pos_iff _ _).2 rfl⟩
  invFun x := ⟨(), (triangleHomeo.symm ⟨_, notMem_segment (Square.double.symm x)⟩).2⟩
  left_inv a := by simp
  right_inv x := by
    obtain ⟨⟨s, z⟩, hz⟩ := triangleHomeo.surjective ⟨_, notMem_segment (Square.double.symm x)⟩
    obtain rfl : s = true := (triangleHomeo_pos_iff s z).1 (by
      rw [hz]
      exact (Square.double.symm x).2)
    rw [← Homeomorph.eq_symm_apply, Subtype.ext_iff]
    simp only [← hz, Homeomorph.symm_apply_apply]
    exact congrArg Subtype.val hz
  continuous_toFun := Square.double.continuous.comp (Continuous.subtype_mk
    (continuous_subtype_val.comp (triangleHomeo.continuous.comp (continuous_sigma fun _ =>
      continuous_sigmaMk (σ := fun _ : Bool => triangle.chamber) (i := true)))) _)
  continuous_invFun := continuous_sigmaMk.comp ((continuous_sigma fun _ => continuous_id).comp
    (triangleHomeo.symm.continuous.comp (Continuous.subtype_mk
      (continuous_subtype_val.comp Square.double.symm.continuous) _)))

/-- The sides of the triangle go to the sides of the square. -/
theorem sideHomeo_mem_openSquare (z : triangle.chamber) :
    (sideHomeo ⟨(), z⟩).1.1 ∈ Square.openSquare ↔ (z : ℍ) ∈ triangle.openChamber :=
  (Square.double_mem_openSquare ⟨triangleHomeo ⟨true, z⟩, (triangleHomeo_pos_iff _ _).2 rfl⟩).trans
    (triangleHomeo_mem_openSquare true z)

end ComplementaryLemmas.Pinching
