/-
Twisting the boundary of the exterior of the trivial plat along its tubes.
-/
import Canon.Lemmas.Braid.PlatExterior.FrontierLoops

/-!
# Twists along the tubes

For integers `T a` the boundary of the exterior of the trivial plat has a self-homeomorphism which
fixes the bottom, the top and the walls and turns the tube about the place `a` by `T a` full turns
from the bottom to the top, counterclockwise for a positive number.  It fixes the loops of the
bottom and multiplies the seam of a tube by the power `T a` of its bottom meridian.

## Main definitions

* `Braid.PlatExterior.frontierTwist`: the homeomorphism.

## Main results

* `Braid.PlatExterior.mapOfEq_frontierTwist_bottomLoop`,
  `Braid.PlatExterior.mapOfEq_frontierTwist_seamLoop`: its action on the loops.
-/

noncomputable section

open Set Topology unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)
open FramedCover (between between_mul between_self between_trans)

namespace Braid

namespace PlatExterior

open Straighten

variable {m : ℕ}

/-! ### The homeomorphism -/

/-- The point of the plane to which the twist moves a point of the boundary: the vector from the
centre of its tube turned by the power `T a` of the coordinate of the tube. -/
def twistPoint (T : Fin m → ℤ) (x : ↥(frontier (solid m))) : ℂ :=
  x.1.1 + ∑ a : Fin m, (x.1.1 - (a.val : ℂ)) * (((tubeCoord a x ^ T a : Circle) : ℂ) - 1)

/-- Off a tube its coordinate is `1`. -/
theorem tubeCoord_eq_one_of_lt (a : Fin m) {x : ↥(frontier (solid m))}
    (h : 1 / 8 < ‖x.1.1 - (a.val : ℂ)‖) : tubeCoord a x = 1 := by
  rw [tubeCoord_apply, if_neg (not_le.2 h)]

/-- A point of the boundary is off all tubes or on one of them. -/
theorem forall_tubeCoord_eq_one_or (x : ↥(frontier (solid m))) :
    (∀ a, tubeCoord a x = 1) ∨ ∃ a : Fin m, ‖x.1.1 - (a.val : ℂ)‖ = 1 / 8 ∧
      x.1.1 ∈ frontier (slice m) ∧ ∀ j, j ≠ a → tubeCoord j x = 1 := by
  by_contra h
  rw [not_or, not_forall] at h
  obtain ⟨⟨a, ha⟩, h⟩ := h
  have hd : ‖x.1.1 - (a.val : ℂ)‖ ≤ 1 / 8 :=
    not_lt.1 fun hd => ha (tubeCoord_eq_one_of_lt a hd)
  rw [tubeCoord_apply, if_pos hd] at ha
  rcases (mem_frontier_solid_iff.1 x.2).2.2 with hq | hq | hq
  · refine h ⟨a, norm_sub_eq_of_mem_frontier a hq (by linarith), hq, fun j hj => ?_⟩
    refine tubeCoord_eq_one_of_lt j ?_
    have h1 := one_le_norm_natCast_sub (Fin.val_ne_of_ne hj)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (j.val : ℂ) x.1.1 (a.val : ℂ)
    rw [norm_sub_rev (j.val : ℂ) x.1.1] at h2
    linarith
  · exact ha (by norm_num [hq])
  · exact ha (by norm_num [hq, Circle.exp_two_pi])

/-- Where all coordinates of tubes are `1` the twist does not move the point. -/
theorem twistPoint_of_forall (T : Fin m → ℤ) {x : ↥(frontier (solid m))}
    (h : ∀ a, tubeCoord a x = 1) : twistPoint T x = x.1.1 := by
  simp [twistPoint, h]

/-- On a tube the twist turns the vector from the centre. -/
theorem twistPoint_of_tube (T : Fin m → ℤ) {x : ↥(frontier (solid m))} {a : Fin m}
    (h : ∀ j, j ≠ a → tubeCoord j x = 1) :
    twistPoint T x =
      (a.val : ℂ) + (x.1.1 - (a.val : ℂ)) * ((tubeCoord a x ^ T a : Circle) : ℂ) := by
  rw [twistPoint, Finset.sum_eq_single a (fun j _ hj => by simp [h j hj])
    fun h => absurd (Finset.mem_univ a) h]
  ring

/-- The twist keeps the boundary. -/
theorem twistPoint_mem (T : Fin m → ℤ) (x : ↥(frontier (solid m))) :
    (twistPoint T x, x.1.2) ∈ frontier (solid m) := by
  rcases forall_tubeCoord_eq_one_or x with h | ⟨a, hd, -, h⟩
  · rw [twistPoint_of_forall T h]
    exact x.2
  · have e : ‖twistPoint T x - (a.val : ℂ)‖ = 1 / 8 := by
      rw [twistPoint_of_tube T h, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, hd]
    have hs := mem_slice_of_norm_sub_eq a e
    exact mem_frontier_solid_iff.2 ⟨hs, (mem_frontier_solid_iff.1 x.2).2.1,
      Or.inl (mem_frontier_slice_iff.2 ⟨hs, Or.inr (Or.inr (Or.inr (Or.inr ⟨a, e⟩)))⟩)⟩

/-- The twist as a map. -/
def twistMap (T : Fin m → ℤ) : C(↥(frontier (solid m)), ↥(frontier (solid m))) :=
  ⟨fun x => ⟨(twistPoint T x, x.1.2), twistPoint_mem T x⟩, by
    have h : ∀ a : Fin m, Continuous fun x : ↥(frontier (solid m)) =>
        ((tubeCoord a x ^ T a : Circle) : ℂ) := fun a =>
      continuous_subtype_val.comp
        (f := fun x => (tubeCoord a x ^ T a : Circle))
        ((continuous_zpow (G := Circle) (T a)).comp (tubeCoord a).continuous)
    unfold twistPoint
    fun_prop⟩

/-- The twist moves the point in its plane and keeps the height. -/
theorem coe_twistMap (T : Fin m → ℤ) (x : ↥(frontier (solid m))) :
    (twistMap T x : ℂ × ℝ) = (twistPoint T x, x.1.2) :=
  rfl

/-- The twist keeps the coordinates of the tubes. -/
theorem tubeCoord_twistMap (T : Fin m → ℤ) (a : Fin m) (x : ↥(frontier (solid m))) :
    tubeCoord a (twistMap T x) = tubeCoord a x := by
  rcases forall_tubeCoord_eq_one_or x with h | ⟨b, hd, -, h⟩
  · rw [show twistMap T x = x from
      Subtype.ext (Prod.ext (twistPoint_of_forall T h) rfl)]
  rcases eq_or_ne a b with rfl | hab
  · rw [tubeCoord_apply, tubeCoord_apply, coe_twistMap, if_pos hd.le, if_pos]
    rw [twistPoint_of_tube T h, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, hd]
  · rw [h a hab]
    refine tubeCoord_eq_one_of_lt a ?_
    have e : ‖twistPoint T x - (b.val : ℂ)‖ = 1 / 8 := by
      rw [twistPoint_of_tube T h, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, hd]
    have h1 := one_le_norm_natCast_sub (Fin.val_ne_of_ne hab)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (a.val : ℂ) (twistPoint T x) (b.val : ℂ)
    rw [norm_sub_rev (a.val : ℂ) (twistPoint T x)] at h2
    show 1 / 8 < ‖twistPoint T x - (a.val : ℂ)‖
    linarith

/-- The twists add. -/
theorem twistMap_add (S T : Fin m → ℤ) (x : ↥(frontier (solid m))) :
    twistMap S (twistMap T x) = twistMap (S + T) x := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  show twistPoint S (twistMap T x) = twistPoint (S + T) x
  rcases forall_tubeCoord_eq_one_or x with h | ⟨a, -, -, h⟩
  · rw [twistPoint_of_forall S fun a => by rw [tubeCoord_twistMap, h a],
      twistPoint_of_forall (S + T) h]
    exact twistPoint_of_forall T h
  · rw [twistPoint_of_tube S fun j hj => by rw [tubeCoord_twistMap, h j hj],
      twistPoint_of_tube (S + T) h, tubeCoord_twistMap, coe_twistMap, twistPoint_of_tube T h,
      Pi.add_apply, zpow_add, Circle.coe_mul]
    ring

/-- The twist by zero turns is the identity. -/
theorem twistMap_zero (x : ↥(frontier (solid m))) : twistMap 0 x = x :=
  Subtype.ext (Prod.ext (by simp [coe_twistMap, twistPoint]) rfl)

/-- The twist of the boundary by `T a` full turns along the tube of each place `a`,
counterclockwise from the bottom to the top for a positive number. -/
def frontierTwist (T : Fin m → ℤ) : ↥(frontier (solid m)) ≃ₜ ↥(frontier (solid m)) where
  toFun := twistMap T
  invFun := twistMap (-T)
  left_inv x := by rw [twistMap_add, neg_add_cancel, twistMap_zero]
  right_inv x := by rw [twistMap_add, add_neg_cancel, twistMap_zero]
  continuous_toFun := (twistMap T).continuous
  continuous_invFun := (twistMap (-T)).continuous

/-- The twist fixes every point off the tubes. -/
theorem twistMap_eq_self_of_far (T : Fin m → ℤ) {x : ↥(frontier (solid m))}
    (h : ∀ a : Fin m, 1 / 8 < ‖x.1.1 - (a.val : ℂ)‖) : twistMap T x = x :=
  Subtype.ext (Prod.ext (twistPoint_of_forall T fun a => tubeCoord_eq_one_of_lt a (h a)) rfl)

/-- The twist fixes the bottom. -/
theorem twistMap_bottomFace (T : Fin m → ℤ) (q : ↥(slice m)) :
    twistMap T (bottomFace m q) = bottomFace m q :=
  Subtype.ext (Prod.ext (twistPoint_of_forall T fun a => tubeCoord_bottomFace a q) rfl)

/-- The twist fixes the top. -/
theorem twistMap_topFace (T : Fin m → ℤ) (q : ↥(slice m)) :
    twistMap T (topFace m q) = topFace m q :=
  Subtype.ext (Prod.ext (twistPoint_of_forall T fun a => tubeCoord_topFace a q) rfl)

/-! ### The action on the loops -/

/-- The circle map onto the circle about a place, starting at its lowest point. -/
def circleMap (a : Fin m) : C(Circle, ↥(slice m)) :=
  ⟨fun u => ⟨(a.val : ℂ) - ((1 / 8 : ℝ) : ℂ) * Complex.I * (u : ℂ), mem_slice_of_norm_sub_eq a (by
    rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_one, mul_one])⟩,
    by fun_prop⟩

/-- The circle about a hole starts at its lowest point. -/
theorem circleMap_exp_zero (a : Fin m) : circleMap a (Circle.exp 0) = lowPointSlice a :=
  Subtype.ext (by simp [circleMap, lowPointSlice, lowPoint])

/-- The circle about a hole lies on the frontier of the slice. -/
theorem circleMap_mem_frontier (a : Fin m) (u : Circle) :
    (circleMap a u : ℂ) ∈ frontier (slice m) :=
  mem_frontier_slice_iff.2 ⟨(circleMap a u).2, Or.inr (Or.inr (Or.inr (Or.inr ⟨a, by
    show ‖(a.val : ℂ) - ((1 / 8 : ℝ) : ℂ) * Complex.I * (u : ℂ) - (a.val : ℂ)‖ = 1 / 8
    rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_one, mul_one]⟩)))⟩

/-- The loop running `k` times around the circle about a place. -/
def spinLoop (a : Fin m) (k : ℤ) : Path (lowPointSlice a) (lowPointSlice a) :=
  ((Circle.loop 0 k).map (circleMap a).continuous).cast (circleMap_exp_zero a).symm
    (circleMap_exp_zero a).symm

/-- One turn along the circle is the loop of the circle. -/
theorem spinLoop_one (a : Fin m) : spinLoop a 1 = circleLoop a := by
  refine Path.ext (funext fun t => Subtype.ext ?_)
  show (a.val : ℂ) - ((1 / 8 : ℝ) : ℂ) * Complex.I *
    (Circle.exp (0 + ((1 : ℤ) : ℝ) * (t : ℝ) * (2 * Real.pi)) : ℂ) = slotCircle a.val (1 / 8) t
  rw [slotCircle_apply, Circle.coe_exp]
  congr 2
  push_cast
  ring_nf

/-- Running `k` times around is the power of running once around. -/
theorem mk_spinLoop (a : Fin m) (k : ℤ) :
    FundamentalGroup.fromPath (mk (spinLoop a k)) =
      FundamentalGroup.fromPath (mk (circleLoop a)) ^ k := by
  have h : ∀ j : ℤ, FundamentalGroup.fromPath (mk (spinLoop a j)) =
      FundamentalGroup.mapOfEq (circleMap a) (circleMap_exp_zero a)
        (FundamentalGroup.fromPath (mk (Circle.loop 0 j))) := fun j => by
    rw [FundamentalGroup.mapOfEq_apply]
    rfl
  rw [← spinLoop_one, h, h, ← map_zpow]
  refine congrArg _ ((Circle.fundamentalGroupEquiv (Circle.exp 0)).injective ?_)
  rw [map_zpow, Circle.fundamentalGroupEquiv_loop, Circle.fundamentalGroupEquiv_loop,
    ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- The twisted vertical path over the lowest point of a circle runs around the circle at the
bottom and then straight up. -/
theorem map_twistMap_vertical (T : Fin m → ℤ) (a : Fin m) :
    (mk ((vertical (lowPointSlice_mem a)).map (twistMap T).continuous)).cast
        (twistMap_bottomFace T _).symm (twistMap_topFace T _).symm =
      (mk ((spinLoop a (T a)).map (bottomFace m).continuous)).trans
        (mk (vertical (lowPointSlice_mem a))) := by
  let G : C(I × I, ↥(frontier (solid m))) :=
    ⟨fun z => ⟨((circleMap a (Circle.exp ((T a : ℝ) *
        ((z.1 : ℝ) + (z.2 : ℝ) - (z.1 : ℝ) * (z.2 : ℝ)) * (2 * Real.pi))) : ℂ),
        -2 + 4 * (z.2 : ℝ)), mem_frontier_solid_iff.2 ⟨(circleMap a _).2,
          ⟨by linarith [z.2.2.1], by linarith [z.2.2.2]⟩, Or.inl (circleMap_mem_frontier a _)⟩⟩,
      by fun_prop⟩
  let V : Path (bottomFace m (lowPointSlice a)) (topFace m (lowPointSlice a)) :=
    ((vertical (lowPointSlice_mem a)).map (twistMap T).continuous).cast
      (twistMap_bottomFace T _).symm (twistMap_topFace T _).symm
  have hexp : ∀ k : ℤ, Circle.exp ((k : ℝ) * (2 * Real.pi)) = 1 := fun k =>
    Circle.exp_int_mul_two_pi k
  have e : (((spinLoop a (T a)).map (bottomFace m).continuous).trans
      (vertical (lowPointSlice_mem a))).Homotopic (V.trans (Path.refl _)) := by
    refine Path.Homotopic.of_square G _ _ _ _ (fun s => ?_) (fun s => ?_) (fun s => ?_)
      fun s => ?_
    · refine Subtype.ext (Prod.ext ?_ (by simp [G]))
      show (circleMap a (Circle.exp (0 + ((T a : ℤ) : ℝ) * (s : ℝ) * (2 * Real.pi))) : ℂ) = _
      simp [G]
    · refine Subtype.ext (Prod.ext ?_ (by simp [G, vertical]))
      have h := congrArg Subtype.val (circleMap_exp_zero a)
      rw [Circle.exp_zero] at h
      show (lowPointSlice a : ℂ) = _
      simp [G, hexp, h]
    · refine Subtype.ext (Prod.ext ?_ (by simp [G, V, vertical, coe_twistMap]))
      have hd : ‖(vertical (lowPointSlice_mem a) s).1.1 - (a.val : ℂ)‖ = 1 / 8 :=
        norm_lowPoint_sub _
      have hj : ∀ j, j ≠ a → tubeCoord j (vertical (lowPointSlice_mem a) s) = 1 := fun j hj => by
        refine tubeCoord_eq_one_of_lt j ?_
        have h1 := one_le_norm_natCast_sub (Fin.val_ne_of_ne hj)
        have h2 := norm_sub_le_norm_sub_add_norm_sub (j.val : ℂ)
          (vertical (lowPointSlice_mem a) s).1.1 (a.val : ℂ)
        rw [norm_sub_rev (j.val : ℂ) (vertical (lowPointSlice_mem a) s).1.1, hd] at h2
        linarith
      show twistPoint T (vertical (lowPointSlice_mem a) s) = _
      rw [twistPoint_of_tube T hj, tubeCoord_apply, if_pos hd.le, ← Circle.exp_zsmul]
      show (a.val : ℂ) + (lowPoint a.val - (a.val : ℂ)) *
          (Circle.exp (T a • ((-2 + 4 * (s : ℝ) + 2) / 4 * (2 * Real.pi))) : ℂ) =
        (a.val : ℂ) - ((1 / 8 : ℝ) : ℂ) * Complex.I *
          (Circle.exp ((T a : ℝ) * ((0 : ℝ) + (s : ℝ) - (0 : ℝ) * (s : ℝ)) * (2 * Real.pi)) : ℂ)
      rw [lowPoint, zsmul_eq_mul, show (T a : ℝ) * ((-2 + 4 * (s : ℝ) + 2) / 4 * (2 * Real.pi)) =
        (T a : ℝ) * ((0 : ℝ) + (s : ℝ) - (0 : ℝ) * (s : ℝ)) * (2 * Real.pi) by ring]
      ring
    · refine Subtype.ext (Prod.ext ?_ (by norm_num [G]))
      have h := congrArg Subtype.val (circleMap_exp_zero a)
      rw [Circle.exp_zero] at h
      show (lowPointSlice a : ℂ) = _
      simp [G, hexp, h]
  rw [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.2 e, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]

/-- A map fixing the points of a class of paths fixes the class. -/
theorem quotient_map_eq_self {X : Type*} [TopologicalSpace X] (f : C(X, X)) {W : Type*}
    [TopologicalSpace W] (j : C(W, X)) (h : ∀ w, f (j w) = j w) {u v : W} (P : Quotient u v) :
    ((P.map j).map f).cast (h u).symm (h v).symm = P.map j := by
  induction P using Path.Homotopic.Quotient.ind with | mk P => ?_
  exact congrArg mk (Path.ext (funext fun t => h (P t)))

/-- The image of a composite, with the end points put back. -/
theorem quotient_map_trans_cast {X : Type*} [TopologicalSpace X] (f : C(X, X)) {a b c : X}
    (ha : f a = a) (hb : f b = b) (hc : f c = c) (P : Quotient a b) (Q : Quotient b c) :
    ((P.trans Q).map f).cast ha.symm hc.symm =
      ((P.map f).cast ha.symm hb.symm).trans ((Q.map f).cast hb.symm hc.symm) := by
  induction P using Path.Homotopic.Quotient.ind with | mk P => ?_
  induction Q using Path.Homotopic.Quotient.ind with | mk Q => ?_
  show mk (((P.trans Q).map f.continuous).cast ha.symm hc.symm) =
    mk (((P.map f.continuous).cast ha.symm hb.symm).trans
      ((Q.map f.continuous).cast hb.symm hc.symm))
  rw [Path.map_trans, Path.cast_trans]

/-- For a map fixing both ends the image of a reversed path is the reverse of the image. -/
theorem quotient_map_symm_cast {X : Type*} [TopologicalSpace X] (f : C(X, X)) {a b : X}
    (ha : f a = a) (hb : f b = b) (P : Quotient a b) :
    (P.symm.map f).cast hb.symm ha.symm = ((P.map f).cast ha.symm hb.symm).symm := by
  induction P using Path.Homotopic.Quotient.ind with | mk P => ?_
  exact congrArg mk (Path.ext rfl)

/-- The twist fixes the path along the wall. -/
theorem map_twistMap_whisker (hm : 1 ≤ m) (T : Fin m → ℤ) :
    ((mk (whisker hm)).map (twistMap T)).cast (twistMap_bottomFace T _).symm
      (twistMap_topFace T _).symm = mk (whisker hm) := by
  refine congrArg mk (Path.ext (funext fun t => ?_))
  refine twistMap_eq_self_of_far T fun a => lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
  have h := (whisker_re_im hm t).2.2
  rw [Complex.sub_im, Complex.natCast_im, sub_zero, lt_abs]
  exact Or.inr (by linarith)

/-- The twist fixes the loops of the bottom. -/
theorem mapOfEq_frontierTwist_bottomLoop (hm : 1 ≤ m) (T : Fin m → ℤ)
    (g : FundamentalGroup ↥(slice m) (sliceBase hm)) :
    FundamentalGroup.mapOfEq (frontierTwist T : C(_, _))
      (show frontierTwist T (bottomFace m (sliceBase hm)) = _ from twistMap_bottomFace T _)
      (bottomLoop hm g) = bottomLoop hm g := by
  rw [FundamentalGroup.mapOfEq_apply]
  exact quotient_map_eq_self (twistMap T) (bottomFace m) (twistMap_bottomFace T) g

/-- The image of a loop between two classes of paths. -/
theorem mapOfEq_between_cast {X : Type*} [TopologicalSpace X] (f : C(X, X)) {x₀ a : X}
    (h₀ : f x₀ = x₀) (ha : f a = a) (A B : Quotient x₀ a) :
    FundamentalGroup.mapOfEq f h₀ (between A B) =
      between ((A.map f).cast h₀.symm ha.symm) ((B.map f).cast h₀.symm ha.symm) := by
  rw [FundamentalGroup.mapOfEq_apply]
  show ((A.trans B.symm).map f).cast _ _ = _
  rw [quotient_map_trans_cast f h₀ ha h₀, quotient_map_symm_cast f h₀ ha]
  rfl

/-- The twist multiplies the seam of a tube by a power of its bottom meridian. -/
theorem mapOfEq_frontierTwist_seamLoop (hm : 1 ≤ m) (T : Fin m → ℤ) (a : Fin m) :
    FundamentalGroup.mapOfEq (frontierTwist T : C(_, _))
      (show frontierTwist T (bottomFace m (sliceBase hm)) = _ from twistMap_bottomFace T _)
      (seamLoop hm a) = seamLoop hm a * bottomLoop hm (sliceMeridian hm a) ^ T a := by
  set c : Quotient (sliceBase hm) (lowPointSlice a) := mk (approach a) with hc
  set g : FundamentalGroup ↥(slice m) (sliceBase hm) :=
    between (c.trans (mk (spinLoop a (T a)))) c with hgdef
  have hg : g = sliceMeridian hm a ^ T a := by
    rw [sliceMeridian, FundamentalGroup.mk_trans_trans_symm, ← map_zpow, ← mk_spinLoop,
      ← FundamentalGroup.mk_trans_trans_symm]
    rfl
  have hup : ((upClass c (lowPointSlice_mem a)).map (twistMap T)).cast
      (twistMap_bottomFace T _).symm (twistMap_topFace T _).symm =
        (FundamentalGroup.toPath (bottomLoop hm g)).trans (upClass c (lowPointSlice_mem a)) := by
    show _ = (((c.trans (mk (spinLoop a (T a)))).trans c.symm).map (bottomFace m)).trans _
    rw [upClass, quotient_map_trans_cast (twistMap T) (twistMap_bottomFace T _)
        (twistMap_topFace T (lowPointSlice a)) (twistMap_topFace T _),
      quotient_map_trans_cast (twistMap T) (twistMap_bottomFace T _)
        (twistMap_bottomFace T (lowPointSlice a)) (twistMap_topFace T _),
      quotient_map_symm_cast (twistMap T) (twistMap_topFace T _) (twistMap_topFace T _),
      quotient_map_eq_self (twistMap T) (bottomFace m) (twistMap_bottomFace T),
      quotient_map_eq_self (twistMap T) (topFace m) (twistMap_topFace T)]
    erw [map_twistMap_vertical T a]
    simp only [quotient_map_trans, quotient_map_symm, Path.Homotopic.Quotient.mk_map,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans]
  show FundamentalGroup.mapOfEq (twistMap T) (twistMap_bottomFace T _)
    (between (upClass c (lowPointSlice_mem a)) (mk (whisker hm))) = _
  refine (mapOfEq_between_cast (twistMap T) (twistMap_bottomFace T _)
    (twistMap_topFace T _) _ _).trans ?_
  rw [hup, map_twistMap_whisker, FramedCover.between_toPath_trans, hg, map_zpow]
  rfl

end PlatExterior

end Braid
