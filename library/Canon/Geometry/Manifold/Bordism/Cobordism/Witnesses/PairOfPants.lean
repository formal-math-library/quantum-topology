/-
The pair of pants as a cobordism and as a sphere with three round holes.
-/
import Canon.Lemmas.Manifold.CollarImmersion
import Canon.Models.PantsTrace.Atlas
import Canon.Models.PantsTrace.Ends
import Canon.Models.PantsTrace.Orientation

/-!
# The pair of pants as a sphere with round holes

The planar pair of pants is a cobordism from one circle to two circles.  A translation and the
inverse of the stereographic projection carry it onto the unit sphere without three round discs of
the same size.

## Main definitions

* `ClosedOrientedManifold.PairOfPants.pants`: the cobordism.

## Main results

* `ClosedOrientedManifold.PairOfPants.isElementary_pants`: it is a sphere with one hole at the
  source and two at the target.
-/

open Set Function Module Manifold PlaneCircles PantsTrace
open scoped Manifold ContDiff

noncomputable section

namespace ClosedOrientedManifold.PairOfPants

/-- The planar pair of pants, as a cobordism from one circle to two circles. -/
def pants : Cobordism (sigmaCircles 1) (sigmaCircles 2) :=
  let _ := pantsCharted
  have := pants_isManifold
  have hb := pantsBoundary pants_chartSpec
  have he := pantsEnds pants_chartSpec hb.2.2
  let o := pantsOrientation pants_chartSpec hb.2.2
  { W := Pants
    compactSpace := hb.2.1
    orientation := o.o
    inclIn := inclIn
    inclOut := inclOut
    isSmoothEmbedding_inclIn := he.1
    isSmoothEmbedding_inclOut := he.2.1
    disjoint_range := he.2.2.1
    range_union := he.2.2.2
    isBoundaryOrientation_in := o.isBoundaryOrientation_in
    isBoundaryOrientation_out := o.isBoundaryOrientation_out }

/-- The height by which the plane is moved before it is put on the sphere. -/
def lift : ℝ := √(14 / 5)

theorem lift_sq : lift ^ 2 = 14 / 5 := Real.sq_sqrt (by norm_num)

/-- The denominator of the inverse of the stereographic projection. -/
def den (w : EuclideanSpace ℝ (Fin 2)) : ℝ := w 0 ^ 2 + (w 1 + lift) ^ 2 + 1

theorem den_pos (w : EuclideanSpace ℝ (Fin 2)) : 0 < den w := by unfold den; positivity

/-- The plane, moved and put on the unit sphere. -/
def toSphere (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin (1 + 2)) :=
  WithLp.toLp 2 ![2 * w 0 / den w, 2 * (w 1 + lift) / den w, (den w - 2) / den w]

theorem toSphere_zero (w : EuclideanSpace ℝ (Fin 2)) : toSphere w 0 = 2 * w 0 / den w := rfl

theorem toSphere_one (w : EuclideanSpace ℝ (Fin 2)) : toSphere w 1 = 2 * (w 1 + lift) / den w := rfl

theorem toSphere_two (w : EuclideanSpace ℝ (Fin 2)) : toSphere w 2 = (den w - 2) / den w := rfl

/-- The stereographic projection, moved back. -/
def fromSphere (x : EuclideanSpace ℝ (Fin (1 + 2))) : EuclideanSpace ℝ (Fin 2) :=
  pt (x 0 / (1 - x 2)) (x 1 / (1 - x 2) - lift)

theorem norm_sq_three (x : EuclideanSpace ℝ (Fin (1 + 2))) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

theorem one_sub_toSphere (w : EuclideanSpace ℝ (Fin 2)) : 1 - toSphere w 2 = 2 / den w := by
  have := (den_pos w).ne'
  rw [toSphere_two]
  field_simp
  ring

theorem fromSphere_toSphere (w : EuclideanSpace ℝ (Fin 2)) : fromSphere (toSphere w) = w := by
  have := (den_pos w).ne'
  refine PantsTrace.ext2 ?_ ?_
  · rw [fromSphere, one_sub_toSphere, pt_zero, toSphere_zero]
    field_simp
  · rw [fromSphere, one_sub_toSphere, pt_one, toSphere_one]
    field_simp
    ring

theorem norm_toSphere (w : EuclideanSpace ℝ (Fin 2)) : ‖toSphere w‖ = 1 := by
  have := (den_pos w).ne'
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_three, toSphere_zero, toSphere_one, toSphere_two]
  field_simp
  unfold den
  ring

theorem toSphere_fromSphere {x : EuclideanSpace ℝ (Fin (1 + 2))} (hx : ‖x‖ = 1) (h : x 2 ≠ 1) :
    toSphere (fromSphere x) = x := by
  have h1 : 1 - x 2 ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by rw [← norm_sq_three, hx, one_pow]
  have hd : den (fromSphere x) = 2 / (1 - x 2) := by
    rw [den, fromSphere, pt_zero, pt_one, eq_div_iff h1]
    field_simp
    linear_combination h2
  ext i
  fin_cases i
  · show toSphere (fromSphere x) 0 = x 0
    rw [toSphere_zero, hd, fromSphere, pt_zero]
    field_simp
  · show toSphere (fromSphere x) 1 = x 1
    rw [toSphere_one, hd, fromSphere, pt_one]
    field_simp
    ring
  · show toSphere (fromSphere x) 2 = x 2
    rw [toSphere_two, hd]
    field_simp
    ring

/-- The square root of `3434`. -/
def root : ℝ := √3434

theorem root_sq : root ^ 2 = 3434 := Real.sq_sqrt (by norm_num)

theorem root_pos : 0 < root := Real.sqrt_pos.2 (by norm_num)

/-- The directions of the centres of the holes of the sphere: first the hole at the source. -/
def holeDir : Fin 1 ⊕ Fin 2 → EuclideanSpace ℝ (Fin (1 + 2)) :=
  Sum.elim (fun _ => WithLp.toLp 2 ![0, -5 * lift, 58])
    ![WithLp.toLp 2 ![30, 25 * lift, 28], WithLp.toLp 2 ![-30, 25 * lift, 28]]

/-- The centres of the holes. -/
def hole (β : Fin 1 ⊕ Fin 2) : EuclideanSpace ℝ (Fin (1 + 2)) := root⁻¹ • holeDir β

/-- The common radius of the holes. -/
def radius : ℝ := √(2 - 106 / root)

theorem radius_sq : radius ^ 2 = 2 - 106 / root := by
  refine Real.sq_sqrt (sub_nonneg.2 ((div_le_iff₀ root_pos).2 ?_))
  nlinarith [root_sq, root_pos]

theorem radius_pos : 0 < radius := by
  refine Real.sqrt_pos.2 (sub_pos.2 ((div_lt_iff₀ root_pos).2 ?_))
  nlinarith [root_sq, root_pos]

theorem radius_lt : radius < 1 / 2 := by
  have h : 7 / 4 < 106 / root := by
    rw [lt_div_iff₀ root_pos]
    nlinarith [root_sq, root_pos]
  nlinarith [radius_sq, radius_pos]

theorem inner_three (x y : EuclideanSpace ℝ (Fin (1 + 2))) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

theorem norm_holeDir_sq (β : Fin 1 ⊕ Fin 2) : ‖holeDir β‖ ^ 2 = root ^ 2 := by
  have h := lift_sq
  rw [norm_sq_three, root_sq]
  rcases β with β | β
  · show (0 : ℝ) ^ 2 + (-5 * lift) ^ 2 + 58 ^ 2 = 3434
    linear_combination 25 * h
  · fin_cases β
    · show (30 : ℝ) ^ 2 + (25 * lift) ^ 2 + 28 ^ 2 = 3434
      linear_combination 625 * h
    · show (-30 : ℝ) ^ 2 + (25 * lift) ^ 2 + 28 ^ 2 = 3434
      linear_combination 625 * h

theorem norm_hole (β : Fin 1 ⊕ Fin 2) : ‖hole β‖ = 1 := by
  have h := (pow_left_inj₀ (norm_nonneg _) root_pos.le two_ne_zero).1 (norm_holeDir_sq β)
  rw [hole, norm_smul, h, norm_inv, Real.norm_of_nonneg root_pos.le, inv_mul_cancel₀ root_pos.ne']

/-- The distance of a point of the sphere from the centre of a hole. -/
theorem norm_sub_hole_sq {x : EuclideanSpace ℝ (Fin (1 + 2))} (hx : ‖x‖ = 1) (β : Fin 1 ⊕ Fin 2) :
    ‖x - hole β‖ ^ 2 = radius ^ 2 + 2 / root * (53 - inner ℝ x (holeDir β)) := by
  rw [norm_sub_sq_real, norm_hole, hx, hole, inner_smul_right, radius_sq]
  ring

/-- The functions that are positive off the holes of the plane and vanish on their rims. -/
def gap : Fin 1 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  Sum.elim (fun _ w => (R ^ 2 - (w 0 ^ 2 + w 1 ^ 2)) / 5)
    ![fun w => (w 0 - a) ^ 2 + w 1 ^ 2 - 1, fun w => (w 0 + a) ^ 2 + w 1 ^ 2 - 1]

theorem inner_toSphere (β : Fin 1 ⊕ Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    53 - inner ℝ (toSphere w) (holeDir β) = 25 / den w * gap β w := by
  have h1 := (den_pos w).ne'
  have h2 : den w = w 0 ^ 2 + (w 1 + lift) ^ 2 + 1 := rfl
  have h3 := lift_sq
  rw [inner_three, toSphere_zero, toSphere_one, toSphere_two]
  rcases β with β | β
  · show 53 - (2 * w 0 / den w * 0 + 2 * (w 1 + lift) / den w * (-5 * lift) +
      (den w - 2) / den w * 58) = 25 / den w * ((R ^ 2 - (w 0 ^ 2 + w 1 ^ 2)) / 5)
    rw [R]
    field_simp
    linear_combination (-25) * h2 + 25 * h3
  · fin_cases β
    · show 53 - (2 * w 0 / den w * 30 + 2 * (w 1 + lift) / den w * (25 * lift) +
        (den w - 2) / den w * 28) = 25 / den w * ((w 0 - a) ^ 2 + w 1 ^ 2 - 1)
      rw [a]
      field_simp
      linear_combination 625 * h2 - 625 * h3
    · show 53 - (2 * w 0 / den w * -30 + 2 * (w 1 + lift) / den w * (25 * lift) +
        (den w - 2) / den w * 28) = 25 / den w * ((w 0 + a) ^ 2 + w 1 ^ 2 - 1)
      rw [a]
      field_simp
      linear_combination 625 * h2 - 625 * h3

theorem norm_toSphere_sub_hole_sq (β : Fin 1 ⊕ Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖toSphere w - hole β‖ ^ 2 = radius ^ 2 + 50 / (root * den w) * gap β w := by
  have := (den_pos w).ne'
  have := root_pos.ne'
  rw [norm_sub_hole_sq (norm_toSphere w), inner_toSphere]
  field_simp
  ring

theorem radius_le_iff (β : Fin 1 ⊕ Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    radius ≤ ‖toSphere w - hole β‖ ↔ 0 ≤ gap β w := by
  have h : 0 < 50 / (root * den w) := div_pos (by norm_num) (mul_pos root_pos (den_pos w))
  rw [← pow_le_pow_iff_left₀ radius_pos.le (norm_nonneg _) two_ne_zero, norm_toSphere_sub_hole_sq,
    le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left h]

theorem norm_eq_radius_iff (β : Fin 1 ⊕ Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖toSphere w - hole β‖ = radius ↔ gap β w = 0 := by
  have h : 50 / (root * den w) ≠ 0 := (div_pos (by norm_num) (mul_pos root_pos (den_pos w))).ne'
  rw [← pow_left_inj₀ (norm_nonneg _) radius_pos.le two_ne_zero, norm_toSphere_sub_hole_sq,
    add_eq_left, mul_eq_zero, or_iff_right h]

theorem mem_pantsSet_iff_gap (w : EuclideanSpace ℝ (Fin 2)) : w ∈ pantsSet ↔ ∀ β, 0 ≤ gap β w := by
  rw [mem_pantsSet_iff, Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two]
  refine and_congr ?_ (and_congr sub_nonneg.symm sub_nonneg.symm)
  show _ ↔ 0 ≤ (R ^ 2 - (w 0 ^ 2 + w 1 ^ 2)) / 5
  constructor <;> intro h <;> linarith

/-- The pole of the projection is inside the hole at the source and on no rim. -/
theorem apply_two_ne_one {x : EuclideanSpace ℝ (Fin (1 + 2))} (hx : ‖x‖ = 1)
    (h : radius ≤ ‖x - hole (.inl 0)‖ ∨ ∃ β, ‖x - hole β‖ = radius) : x 2 ≠ 1 := fun h2 => by
  have h3 : x 0 ^ 2 + x 1 ^ 2 = 0 := by
    have := norm_sq_three x
    rw [hx, h2] at this
    linarith
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hi : ∀ β, inner ℝ x (holeDir β) = holeDir β 2 := fun β => by
    rw [inner_three, h0, h1, h2]
    ring
  have hr := div_pos two_pos root_pos
  have key : ∀ β, ‖x - hole β‖ ^ 2 = radius ^ 2 + 2 / root * (53 - holeDir β 2) := fun β => by
    rw [norm_sub_hole_sq hx, hi]
  have hl : holeDir (.inl 0) 2 = 58 := rfl
  rcases h with h | ⟨β, h⟩
  · have := pow_le_pow_left₀ radius_pos.le h 2
    rw [key, hl] at this
    linarith
  · have := key β
    rw [h, left_eq_add, mul_eq_zero, or_iff_right hr.ne', sub_eq_zero] at this
    rcases β with β | β
    · rw [Subsingleton.elim β 0, hl] at this
      norm_num at this
    · have h28 : holeDir (.inr β) 2 = 28 := by fin_cases β <;> rfl
      rw [h28] at this
      norm_num at this

/-- The points of the sphere without the holes come from the pair of pants. -/
theorem exists_toSphere {x : EuclideanSpace ℝ (Fin (1 + 2))} (hx : ‖x‖ = 1)
    (h : ∀ β, radius ≤ ‖x - hole β‖) : ∃ w : Pants, toSphere w = x := by
  have e := toSphere_fromSphere hx (apply_two_ne_one hx (.inl (h _)))
  refine ⟨⟨fromSphere x, (mem_pantsSet_iff_gap _).2 fun β => (radius_le_iff β _).1 ?_⟩, e⟩
  rw [e]
  exact h β

/-- No rim of the target touches the rim of the source. -/
theorem gap_inr_ne_zero {w : EuclideanSpace ℝ (Fin 2)} (h : gap (.inl 0) w = 0) (α : Fin 2) :
    gap (.inr α) w ≠ 0 := by
  have h : (R ^ 2 - (w 0 ^ 2 + w 1 ^ 2)) / 5 = 0 := h
  rw [R] at h
  fin_cases α
  · show (w 0 - a) ^ 2 + w 1 ^ 2 - 1 ≠ 0
    rw [a]
    exact fun h' => by nlinarith [sq_nonneg (w 1)]
  · show (w 0 + a) ^ 2 + w 1 ^ 2 - 1 ≠ 0
    rw [a]
    exact fun h' => by nlinarith [sq_nonneg (w 1)]

theorem mem_range_inclIn_iff (p : Pants) : p ∈ range inclIn ↔ gap (.inl 0) p = 0 := by
  have hin : ∀ q, gap (.inl 0) (inclIn q) = 0 := fun q => by
    show (R ^ 2 - ((inclIn q).1 0 ^ 2 + (inclIn q).1 1 ^ 2)) / 5 = 0
    rw [← norm_sq_coords, norm_inclIn, sub_self, zero_div]
  refine ⟨fun ⟨q, hq⟩ => hq ▸ hin q, fun h => ?_⟩
  have hb : p ∈ range inclIn ∪ range inclOut := by
    rw [range_union_ends, mem_preimage, mem_boundarySet_iff_coords]
    have h : (R ^ 2 - (p.1 0 ^ 2 + p.1 1 ^ 2)) / 5 = 0 := h
    exact Or.inl (by linarith)
  refine hb.resolve_right ?_
  rintro ⟨q, rfl⟩
  rcases inclOut_hole q with hq | hq
  · refine gap_inr_ne_zero h 0 ?_
    show ((inclOut q).1 0 - a) ^ 2 + (inclOut q).1 1 ^ 2 - 1 = 0
    rw [← dist_cP_sq, hq, one_pow, sub_self]
  · refine gap_inr_ne_zero h 1 ?_
    show ((inclOut q).1 0 + a) ^ 2 + (inclOut q).1 1 ^ 2 - 1 = 0
    rw [← dist_cM_sq, hq, one_pow, sub_self]

theorem mem_range_inclOut_iff (p : Pants) :
    p ∈ range inclOut ↔ ∃ α, gap (.inr α) p = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rcases inclOut_hole q with hq | hq
    · refine ⟨0, ?_⟩
      show ((inclOut q).1 0 - a) ^ 2 + (inclOut q).1 1 ^ 2 - 1 = 0
      rw [← dist_cP_sq, hq, one_pow, sub_self]
    · refine ⟨1, ?_⟩
      show ((inclOut q).1 0 + a) ^ 2 + (inclOut q).1 1 ^ 2 - 1 = 0
      rw [← dist_cM_sq, hq, one_pow, sub_self]
  · rintro ⟨α, h⟩
    have hb : p ∈ range inclIn ∪ range inclOut := by
      rw [range_union_ends, mem_preimage, mem_boundarySet_iff_coords]
      fin_cases α
      · exact Or.inr (Or.inl (sub_eq_zero.1 h))
      · exact Or.inr (Or.inr (sub_eq_zero.1 h))
    exact hb.resolve_left fun h' => gap_inr_ne_zero ((mem_range_inclIn_iff p).1 h') α h

theorem contDiff_toSphere : ContDiff ℝ ∞ toSphere := by
  have h0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 0 := contDiff_coord2 0
  have h1 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 1 := contDiff_coord2 1
  have hd : ContDiff ℝ ∞ den := by unfold den; fun_prop
  have hn : ∀ w, den w ≠ 0 := fun w => (den_pos w).ne'
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.mul h0).div hd hn
  · exact (contDiff_const.mul (h1.add contDiff_const)).div hd hn
  · exact (hd.sub contDiff_const).div hd hn

/-- The differentials of the map to the sphere are injective, as it has a smooth left inverse. -/
theorem injective_fderiv_toSphere (w : EuclideanSpace ℝ (Fin 2)) :
    Injective (fderiv ℝ toSphere w) := by
  have h2 : 1 - toSphere w 2 ≠ 0 := by
    rw [one_sub_toSphere]
    exact (div_pos two_pos (den_pos w)).ne'
  have hc (i : Fin (1 + 2)) : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin (1 + 2)) => x i)
      (toSphere w) := (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hq (i : Fin (1 + 2)) : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin (1 + 2)) => x i / (1 - x 2)) (toSphere w) :=
    (hc i).fun_mul (((hc 2).const_sub 1).fun_inv h2)
  have hf : DifferentiableAt ℝ fromSphere (toSphere w) :=
    ((hq 0).smul_const eX).add (((hq 1).sub_const lift).smul_const eY)
  have h := hf.hasFDerivAt.comp w (contDiff_toSphere.differentiable (by simp) w).hasFDerivAt
  rw [show fromSphere ∘ toSphere = id from funext fromSphere_toSphere] at h
  exact LeftInverse.injective (g := fderiv ℝ fromSphere (toSphere w)) fun v =>
    DFunLike.congr_fun (h.unique (hasFDerivAt_id w)) v

theorem isSmoothEmbedding_toSphere : letI := pantsCharted
    IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 2))) ∞
      fun p : Pants => toSphere p := by
  let _ := pantsCharted
  have := pants_isManifold
  have := compactSpace_pants
  have hb := (pantsBoundary pants_chartSpec).2.2
  have hv := contMDiff_val hb
  refine isSmoothEmbedding_collar_of_injective_mfderiv (by simp)
    (contDiff_toSphere.contMDiff.comp hv) (fun p q h => Subtype.ext ?_) fun p => ?_
  · rw [← fromSphere_toSphere p, ← fromSphere_toSphere q]
    exact congrArg fromSphere h
  · have h := mfderiv_comp p (contDiff_toSphere.contMDiff.mdifferentiableAt (by simp) (x := p.1))
      (hv.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact h ▸ (injective_fderiv_toSphere p).comp (hb.2 p)

theorem inner_holeDir_le {β γ : Fin 1 ⊕ Fin 2} (h : β ≠ γ) :
    inner ℝ (holeDir β) (holeDir γ) ≤ 1634 := by
  have h3 := lift_sq
  have h1 : ∀ α : Fin 2, inner ℝ (holeDir (.inl 0)) (holeDir (.inr α)) = 1274 := fun α => by
    rw [inner_three]
    fin_cases α
    · show (0 : ℝ) * 30 + -5 * lift * (25 * lift) + 58 * 28 = 1274
      linear_combination (-125) * h3
    · show (0 : ℝ) * -30 + -5 * lift * (25 * lift) + 58 * 28 = 1274
      linear_combination (-125) * h3
  have h2 : inner ℝ (holeDir (.inr 0)) (holeDir (.inr 1)) = 1634 := by
    rw [inner_three]
    show (30 : ℝ) * -30 + 25 * lift * (25 * lift) + 28 * 28 = 1634
    linear_combination 625 * h3
  rcases β with β | β <;> rcases γ with γ | γ
  · exact absurd (congrArg _ (Subsingleton.elim β γ)) h
  · rw [Subsingleton.elim β 0, h1]
    norm_num
  · rw [Subsingleton.elim γ 0, real_inner_comm, h1]
    norm_num
  · fin_cases β <;> fin_cases γ
    · exact absurd rfl h
    · exact h2.le
    · exact (real_inner_comm _ _).trans_le h2.le
    · exact absurd rfl h

/-- The holes do not touch. -/
theorem two_mul_radius_lt {β γ : Fin 1 ⊕ Fin 2} (h : β ≠ γ) : 2 * radius < ‖hole β - hole γ‖ := by
  have h1 : ‖hole β - hole γ‖ ^ 2 = 2 - 2 / root ^ 2 * inner ℝ (holeDir β) (holeDir γ) := by
    have := root_pos.ne'
    rw [norm_sub_hole_sq (norm_hole β), hole, real_inner_smul_left, radius_sq]
    field_simp
    ring
  have h2 : 7 / 4 < 106 / root := by
    rw [lt_div_iff₀ root_pos]
    nlinarith [root_sq, root_pos]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [h1, mul_pow, radius_sq, root_sq]
  linarith [inner_holeDir_le h]

/-- The points of the rims come from the pair of pants. -/
theorem exists_toSphere_of_rim {x : EuclideanSpace ℝ (Fin (1 + 2))} (hx : ‖x‖ = 1)
    {β : Fin 1 ⊕ Fin 2} (h : ‖x - hole β‖ = radius) :
    ∃ w : Pants, toSphere w = x ∧ gap β w = 0 := by
  obtain ⟨w, rfl⟩ := exists_toSphere hx fun γ => by
    obtain rfl | hne := eq_or_ne β γ
    · exact h.ge
    · have := norm_sub_le_norm_sub_add_norm_sub (hole β) x (hole γ)
      rw [norm_sub_rev (hole β) x, h] at this
      linarith [two_mul_radius_lt hne]
  exact ⟨w, rfl, (norm_eq_radius_iff β _).1 h⟩

/-- **The pair of pants is elementary**: a sphere with one round hole at the source and two at the
target. -/
theorem isElementary_pants : pants.IsElementary 1 2 := by
  have h0 : ∀ i : Fin 1, EuclideanSpace.single (0 : Fin (1 + 2)) (3 * ((i : ℕ) : ℝ)) = 0 :=
    fun i => by simp
  have h1 : ∀ p : Pants, ‖toSphere p‖ = 1 := fun p => norm_toSphere p
  refine ⟨fun p : Pants => toSphere p, hole, radius, isSmoothEmbedding_toSphere, radius_pos,
    radius_lt, fun β => ?_, fun β γ h => two_mul_radius_lt h, ?_, ?_, ?_⟩
  · rw [h0, sub_zero, norm_hole]
  · ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨⟨0, by rw [h0, sub_zero]; exact h1 p⟩, fun β =>
        (radius_le_iff β _).2 ((mem_pantsSet_iff_gap _).1 p.2 β)⟩
    · rintro ⟨⟨i, hi⟩, h⟩
      rw [h0, sub_zero] at hi
      exact exists_toSphere hi h
  · ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨0, (norm_eq_radius_iff _ _).2 ((mem_range_inclIn_iff _).1 ⟨q, rfl⟩),
        by rw [h0, sub_zero]; exact h1 _⟩
    · rintro ⟨α, h, hx⟩
      rw [h0, sub_zero] at hx
      obtain ⟨w, rfl, hw⟩ := exists_toSphere_of_rim hx h
      obtain ⟨q, rfl⟩ := (mem_range_inclIn_iff w).2 (Subsingleton.elim α 0 ▸ hw)
      exact ⟨q, rfl⟩
  · ext x
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨α, h⟩ := (mem_range_inclOut_iff _).1 ⟨q, rfl⟩
      exact ⟨α, (norm_eq_radius_iff _ _).2 h, by rw [h0, sub_zero]; exact h1 _⟩
    · rintro ⟨α, h, hx⟩
      rw [h0, sub_zero] at hx
      obtain ⟨w, rfl, hw⟩ := exists_toSphere_of_rim hx h
      obtain ⟨q, rfl⟩ := (mem_range_inclOut_iff w).2 ⟨α, hw⟩
      exact ⟨q, rfl⟩

end ClosedOrientedManifold.PairOfPants
