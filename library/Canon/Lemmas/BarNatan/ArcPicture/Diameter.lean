/-
Closed arcs through a hole that is filled again.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Strung
import Canon.Lemmas.Jordan.LocalDiameter

/-!
# Closed arcs through a hole

A string whose ends are opposite points of a hole forms a closed arc together with the diameter of
the hole between them.  The two halves of the boundary of the hole lie on different sides of it.

## Main definitions and results

* `BarNatan.HoledDisc.diameter`
* `BarNatan.HoledDisc.isJordanCurve_union_diameter`
* `BarNatan.HoledDisc.not_isPreconnected_of_sin`
-/

open Set Metric Jordan
open scoped Real

noncomputable section

namespace BarNatan.HoledDisc

variable {ι : Type} (H : HoledDisc ι) (i : ι)

/-- The point of the plane with the coordinate `w` in the hole `i`, whose base point has the
coordinate `1`. -/
def coord (w : ℂ) : ℂ := H.centre i + H.radius i * H.start (some i) * w

/-- The diameter of the hole `i` through its base point. -/
def diameter : Set ℂ := H.coord i '' segment ℝ (-1) 1

theorem point_eq_coord (θ : ℝ) : H.point (some i) θ = H.coord i (Circle.exp θ) := by
  simp only [point, coord, Option.elim_some, Circle.coe_mul, mul_assoc]

theorem radius_mul_start_ne_zero : (H.radius i * H.start (some i) : ℂ) ≠ 0 :=
  mul_ne_zero (H.radius_ne_zero (some i)) (H.start (some i)).coe_ne_zero

theorem injective_coord : Function.Injective (H.coord i) := fun _ _ h =>
  mul_left_cancel₀ (H.radius_mul_start_ne_zero i) (add_left_cancel h)

theorem dist_coord (w : ℂ) : dist (H.coord i w) (H.centre i) = H.radius i * ‖w‖ := by
  rw [dist_eq_norm, coord, add_sub_cancel_left, norm_mul, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (H.radius_pos i).le]

theorem coord_mem_closedBall {w : ℂ} :
    H.coord i w ∈ closedBall (H.centre i) (H.radius i) ↔ ‖w‖ ≤ 1 := by
  rw [mem_closedBall, dist_coord, mul_le_iff_le_one_right (H.radius_pos i)]

theorem diameter_subset : H.diameter i ⊆ H.plate (some i) := by
  rintro _ ⟨w, hw, rfl⟩
  exact (H.coord_mem_closedBall i).2 ((mem_segment_neg_one_one w).1 hw).2

theorem isArc_diameter : IsArc (H.diameter i) (H.point (some i) π) (H.point (some i) 0) := by
  have h := (isArc_segment (x := (-1 : ℂ)) (y := 1) (by norm_num)).image
    (f := H.coord i) (by unfold coord; fun_prop) (H.injective_coord i).injOn
  simpa [point_eq_coord, Circle.coe_exp, diameter] using h

variable {i} in
/-- The diameter meets the boundary of the hole in its ends. -/
theorem eq_or_of_mem_diameter {z : ℂ} (hz : z ∈ H.diameter i) (hzs : z ∈ H.surface) :
    z = H.point (some i) 0 ∨ z = H.point (some i) π := by
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨hw, hw'⟩ := (mem_segment_neg_one_one w).1 hw
  have h₁ : ¬H.coord i w ∈ ball (H.centre i) (H.radius i) := fun h => hzs.2 (mem_iUnion.2 ⟨i, h⟩)
  rw [mem_ball, dist_coord, mul_lt_iff_lt_one_right (H.radius_pos i), not_lt] at h₁
  have h₂ : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hw)
  have h₃ := le_antisymm hw' h₁
  rw [h₂, Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at h₃
  rw [h₂]
  refine h₃.imp (fun h => ?_) fun h => ?_ <;> simp [h, point_eq_coord, Circle.coe_exp]

variable {H i} {S : Set ℂ}

theorem mem_or_of_mem_plate (hSi : S \ {H.point (some i) 0, H.point (some i) π} ⊆ H.inner) {z : ℂ}
    (hz : z ∈ S) (hzi : z ∈ H.plate (some i)) :
    z = H.point (some i) 0 ∨ z = H.point (some i) π := by
  by_contra h
  exact (H.mem_inner_iff.1 (hSi ⟨hz, h⟩)).2 _ hzi

variable (hS : IsArc S (H.point (some i) 0) (H.point (some i) π))
  (hSi : S \ {H.point (some i) 0, H.point (some i) π} ⊆ H.inner)
include hS hSi

/-- A string between opposite points of a hole and the diameter between them form a closed arc. -/
theorem isJordanCurve_union_diameter : IsJordanCurve (S ∪ H.diameter i) := by
  refine hS.isJordanCurve_union (H.isArc_diameter i) (Subset.antisymm
    (fun z hz => mem_or_of_mem_plate hSi hz.1 (H.diameter_subset i hz.2)) (pair_subset ?_ ?_))
  · exact ⟨hS.left_mem, (H.isArc_diameter i).right_mem⟩
  · exact ⟨hS.right_mem, (H.isArc_diameter i).left_mem⟩

/-- The two halves of the boundary of the hole lie on different sides of the closed arc. -/
theorem not_isPreconnected_of_sin {R : Set ℂ} (hd : Disjoint R (S ∪ H.diameter i)) {θ θ' : ℝ}
    (h : H.point (some i) θ ∈ R) (h' : H.point (some i) θ' ∈ R) (hθ : 0 < Real.sin θ)
    (hθ' : Real.sin θ' < 0) : ¬IsPreconnected R := fun hR => by
  obtain ⟨b, hb, hside⟩ := (isJordanCurve_union_diameter hS hSi).sides_of_diameter
    (m := H.centre i) (a := H.radius i * H.start (some i)) (H.radius_mul_start_ne_zero i)
    fun w hw => by
      refine ⟨fun h => ?_, fun h => Or.inr ⟨w, (mem_segment_neg_one_one w).2 ⟨h, hw⟩, rfl⟩⟩
      rcases h with h | ⟨w', hw', h⟩
      · rcases mem_or_of_mem_plate hSi h ((H.coord_mem_closedBall i).2 hw) with h | h
        · rw [point_eq_coord] at h
          rw [H.injective_coord i h]
          simp
        · rw [point_eq_coord] at h
          rw [H.injective_coord i h]
          simp [Circle.coe_exp]
      · rw [← H.injective_coord i h]
        exact ((mem_segment_neg_one_one w').1 hw').1
  have him : ∀ θ : ℝ, (Circle.exp θ : ℂ).im = Real.sin θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hn : ∀ θ : ℝ, ‖(Circle.exp θ : ℂ)‖ ≤ 1 := fun θ => (Circle.norm_coe _).le
  rw [point_eq_coord] at h h'
  rcases hb with rfl | rfl
  · exact disjoint_left.1 (disjoint_inside_outside _)
      (subset_inside_of_isPreconnected hR hd h ((hside _ (hn θ)).1 (by rwa [him])) h')
      ((hside _ (hn θ')).2 (by rwa [him]))
  · have h₁ := (hside (-Circle.exp θ') (by rw [norm_neg]; exact hn θ')).1
      (by rw [Complex.neg_im, him]; exact neg_pos.2 hθ')
    have h₂ := (hside (-Circle.exp θ) (by rw [norm_neg]; exact hn θ)).2
      (by rw [Complex.neg_im, him]; exact neg_neg_iff_pos.2 hθ)
    rw [neg_mul_neg] at h₁ h₂
    exact disjoint_left.1 (disjoint_inside_outside _)
      (subset_inside_of_isPreconnected hR hd h' h₁ h) h₂

end BarNatan.HoledDisc

namespace BarNatan.HoledDisc

variable {ι μ : Type} (H : HoledDisc (ι ⊕ μ))

/-- The disc with the holes in `μ` filled. -/
@[simps]
def fill : HoledDisc ι where
  centre i := H.centre (Sum.inl i)
  radius i := H.radius (Sum.inl i)
  radius_pos _ := H.radius_pos _
  closedBall_subset _ := H.closedBall_subset _
  pairwise_disjoint _ _ h := H.pairwise_disjoint (Sum.inl_injective.ne h)
  start c := H.start (c.map Sum.inl)

theorem fill_point (c : Option ι) (θ : ℝ) : H.fill.point c θ = H.point (c.map Sum.inl) θ := by
  cases c <;> rfl

theorem surface_subset_fill : H.surface ⊆ H.fill.surface :=
  sdiff_subset_sdiff_right (iUnion_subset fun i => subset_iUnion
    (fun j => ball (H.centre j) (H.radius j)) (Sum.inl i))

theorem inner_subset_fill : H.inner ⊆ H.fill.inner :=
  sdiff_subset_sdiff_right (iUnion_subset fun i => subset_iUnion
    (fun j => closedBall (H.centre j) (H.radius j)) (Sum.inl i))

theorem plate_subset_fill_inner (j : μ) :
    H.plate (some (Sum.inr j)) ⊆ H.fill.inner := fun z hz => by
  refine ⟨H.closedBall_subset _ hz, fun h => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact Sum.inr_ne_inl (Option.some_injective _ (H.eq_of_mem_plate hz
    (c' := some (Sum.inl i)) hi))

end BarNatan.HoledDisc
