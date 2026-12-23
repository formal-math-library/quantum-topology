/-
The classes of the longitude and meridian of the unknotted bottom tangles.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Loops
import Canon.Lemmas.FiniteTypeFoundations.Topology.LoopWinding
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.Trivial
import Mathlib.Analysis.Convex.Contractible

/-!
# The longitude and meridian of an unknotted bottom tangle

In the exterior of the unknotted bottom component with framing `n` the longitude is `n` times the
meridian, whose class has infinite order.

## Main results

* `FiniteTypeFoundations.twistedBottomTangle_longitude_class`: the longitude is `n` meridians.
* `FiniteTypeFoundations.twistedBottomTangle_smul_meridian_class`: the meridian has infinite order.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable (n : ℤ)

/-- The point of the boundary torus of the unknotted component with parameters `t` and `u`. -/
def torusPoint (t : I) (u : Circle) : (twistedBottomTangle n).exterior :=
  ⟨(twistedBottomTangle n).tube theArc (TubeDomain.of t u (by rw [Circle.norm_coe]; norm_num)),
    (twistedBottomTangle n).tube_mem_exterior theArc _ (Circle.norm_coe _).ge⟩

theorem continuous_torusPoint : Continuous fun p : I × Circle => torusPoint n p.1 p.2 := by
  refine (((twistedBottomTangle n).tube theArc).continuous.comp ?_).subtype_mk _
  exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

theorem torusPoint_zero_one :
    torusPoint n 0 1 = (twistedBottomTangle n).endFront theArc false := by
  refine Subtype.ext ?_
  simp only [torusPoint, TubeDomain.of, BottomTopTangle.endFront]
  rw [(twistedBottomTangle n).tube_zero, ← BottomTopTangle.endPoint_one]
  simp

theorem torusPoint_one_one :
    torusPoint n 1 1 = (twistedBottomTangle n).endFront theArc true := by
  refine Subtype.ext ?_
  simp only [torusPoint, TubeDomain.of, BottomTopTangle.endFront]
  rw [(twistedBottomTangle n).tube_one, ← BottomTopTangle.endPoint_one]
  simp

theorem parallel_eq_torusPoint (t : I) :
    (twistedBottomTangle n).parallel theArc t = torusPoint n t 1 := by
  refine Subtype.ext ?_
  simp [torusPoint, TubeDomain.of, BottomTopTangle.parallel]

theorem endCircle_eq_torusPoint (t : I) :
    (twistedBottomTangle n).endCircle theArc t =
      torusPoint n 1 (Circle.exp (2 * Real.pi * t)) :=
  Subtype.ext rfl

/-- The parameters on the boundary torus of a point of its unrolling. -/
def sweepParam : C(ℝ × ℝ, I × Circle) where
  toFun p := (projIcc 0 1 zero_le_one p.1,
    Circle.exp (2 * Real.pi * (p.2 - n * (projIcc 0 1 zero_le_one p.1 : ℝ))))
  continuous_toFun := (continuous_projIcc.comp continuous_fst).prodMk (by fun_prop)

/-- The boundary torus as a map. -/
def torusMap : C(I × Circle, (twistedBottomTangle n).exterior) :=
  ⟨fun p => torusPoint n p.1 p.2, continuous_torusPoint n⟩

/-- The boundary torus of the unknotted component, unrolled so that the lines of second
coordinate constant have the framing zero. -/
def sweep : C(ℝ × ℝ, (twistedBottomTangle n).exterior) :=
  (torusMap n).comp (sweepParam n)

theorem sweep_apply (x y : ℝ) : sweep n (x, y) = torusPoint n (projIcc 0 1 zero_le_one x)
    (Circle.exp (2 * Real.pi * (y - n * (projIcc 0 1 zero_le_one x : ℝ)))) :=
  rfl

/-- The parallel of framing zero of the unknotted component. -/
def flatParallel :
    Path ((twistedBottomTangle n).endFront theArc false)
      ((twistedBottomTangle n).endFront theArc true) where
  toFun t := sweep n (t, 0)
  continuous_toFun := (sweep n).continuous.comp (by fun_prop)
  source' := by simp [sweep_apply, torusPoint_zero_one]
  target' := by
    simp only [sweep_apply, Set.Icc.coe_one, projIcc_right]
    rw [show 2 * Real.pi * (0 - n * 1) = ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Circle.exp_int_mul_two_pi]
    exact torusPoint_one_one n

/-- The circle around the final end, as a map of the circle. -/
def endCircleMap : C(Circle, (twistedBottomTangle n).exterior) :=
  ⟨torusPoint n 1, Continuous.comp (g := fun p : I × Circle => torusPoint n p.1 p.2)
    (f := fun u : Circle => ((1, u) : I × Circle)) (continuous_torusPoint n)
    (continuous_const.prodMk continuous_id)⟩

theorem endCircleMap_exp_zero :
    endCircleMap n (Circle.exp 0) = (twistedBottomTangle n).endFront theArc true := by
  simp [endCircleMap, torusPoint_one_one]

/-- The circle around the final end run `k` times. -/
def endCircleTimes (k : ℤ) :
    Path ((twistedBottomTangle n).endFront theArc true)
      ((twistedBottomTangle n).endFront theArc true) :=
  ((Circle.loop 0 k).map (endCircleMap n).continuous).cast (endCircleMap_exp_zero n).symm
    (endCircleMap_exp_zero n).symm

theorem endCircleTimes_apply (k : ℤ) (t : I) :
    endCircleTimes n k t = torusPoint n 1 (Circle.exp (0 + k * t * (2 * Real.pi))) :=
  rfl

theorem endCircleTimes_one :
    endCircleTimes n 1 = (twistedBottomTangle n).endCircle theArc := by
  refine Path.ext (funext fun t => ?_)
  rw [endCircleTimes_apply, endCircle_eq_torusPoint]
  congr 2
  push_cast
  ring

theorem loopClassInt_endCircleTimes (k : ℤ) :
    loopClassInt (endCircleTimes n k) =
      k • loopClassInt ((twistedBottomTangle n).endCircle theArc) := by
  have e : ∀ j, loopClassInt (endCircleTimes n j) =
      firstHomologyMap (endCircleMap n) (loopClassInt (Circle.loop 0 j)) := by
    intro j
    rw [firstHomologyMap_loopClassInt]
    have key : ∀ {z} (hz : endCircleMap n (Circle.exp 0) = z),
        loopClassInt (((Circle.loop 0 j).map (endCircleMap n).continuous).cast hz.symm hz.symm) =
          loopClassInt ((Circle.loop 0 j).map (endCircleMap n).continuous) := by
      rintro z rfl
      rfl
    exact key (endCircleMap_exp_zero n)
  rw [← endCircleTimes_one, e, e, loopClassInt_circleLoop, map_zsmul]

/-- The parallel runs along the flat one and `n` times around the end. -/
theorem parallel_homotopic :
    Path.Homotopic ((twistedBottomTangle n).parallel theArc)
      ((flatParallel n).trans (endCircleTimes n n)) := by
  let q : I → ℝ × ℝ := fun t =>
    if (t : ℝ) ≤ 1 / 2 then (2 * (t : ℝ), 0) else (1, (n : ℝ) * (2 * (t : ℝ) - 1))
  have hq : Continuous q := continuous_if_le continuous_subtype_val continuous_const
    (by fun_prop) (by fun_prop) fun t ht => by rw [ht]; norm_num
  have h0 : ∀ t : I, sweep n ((t : ℝ), n * (t : ℝ)) = (twistedBottomTangle n).parallel theArc t :=
    fun t => by
      rw [parallel_eq_torusPoint]
      simp [sweep_apply, projIcc_of_mem _ t.2]
  have h1 : ∀ t, sweep n (q t) = ((flatParallel n).trans (endCircleTimes n n)) t := by
    intro t
    rw [Path.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [q, if_pos ht, dif_pos ht]
      rfl
    · simp only [q, if_neg ht, dif_neg ht]
      rw [endCircleTimes_apply]
      simp only [sweep_apply, projIcc_right]
      congr 1
      rw [show 2 * Real.pi * (n * (2 * (t : ℝ) - 1) - n * 1) =
        (0 + n * (2 * (t : ℝ) - 1) * (2 * Real.pi)) + ((-n : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Circle.exp_add _ (((-n : ℤ) : ℝ) * (2 * Real.pi)),
        Circle.exp_int_mul_two_pi, mul_one]
  refine ⟨⟨⟨⟨fun p => sweep n ((1 - (p.1 : ℝ)) • ((p.2 : ℝ), n * (p.2 : ℝ)) + (p.1 : ℝ) • q p.2),
    (sweep n).continuous.comp (by fun_prop)⟩, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · show sweep n _ = _
    simp [h0]
  · show sweep n _ = _
    simp [h1]
  · rcases ht with rfl | rfl
    · show sweep n _ = (twistedBottomTangle n).parallel theArc 0
      rw [← h0 0]
      congr 1
      simp [q]
    · show sweep n _ = (twistedBottomTangle n).parallel theArc 1
      rw [← h0 1]
      congr 1
      ext <;> simp [q, if_neg (show ¬ ((1 : ℝ) ≤ 2⁻¹) by norm_num)] <;> ring

/-- The slab of the cube in front of the feet. -/
def frontSlab : Set Space :=
  standardCube ∩ {q | q 1 ≤ -(1 / 12)}

theorem convex_frontSlab : Convex ℝ frontSlab :=
  convex_standardCube.inter (((convex_Iic (-(1 / 12) : ℝ))).linear_preimage
    (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 1))

/-- A point of the slab in front of the feet lies in the exterior. -/
theorem frontSlab_mem_exterior (q : frontSlab) :
    (⟨q.1, q.2.1⟩ : ↥standardCube) ∈ (twistedBottomTangle n).exterior := by
  intro hmem
  obtain ⟨a, hmem⟩ := mem_iUnion.1 hmem
  obtain ⟨⟨t, w⟩, hw, h⟩ := hmem
  obtain rfl := eq_theArc a
  have hw' : ‖(Circle.exp (2 * Real.pi * n * t) : ℂ) * w‖ < 1 := by
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact hw
  have hre := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw')
  have hq : (q : Space) 1 ≤ -(1 / 12) := q.2.2
  have h2 : (q : Space) 1 = -(((Circle.exp (2 * Real.pi * n * t) : ℂ) * w).re / 12) :=
    (congrArg (fun x : ↥standardCube => (x : Space) 1) h).symm
  linarith [hre.1, hre.2]

/-- The slab in front of the feet in the exterior. -/
def frontSlabInclusion : C(frontSlab, (twistedBottomTangle n).exterior) where
  toFun q := ⟨(⟨q.1, q.2.1⟩ : ↥standardCube), frontSlab_mem_exterior n q⟩
  continuous_toFun := (continuous_subtype_val.subtype_mk fun q => q.2.1).subtype_mk _

/-- The longitude of the framing zero. -/
def flatLongitude :
    Path ((twistedBottomTangle n).basePoint theArc) ((twistedBottomTangle n).basePoint theArc) :=
  (((twistedBottomTangle n).approach theArc false).trans (flatParallel n)).trans
    ((twistedBottomTangle n).approach theArc true).symm

theorem loopClassInt_flatLongitude : loopClassInt (flatLongitude n) = 0 := by
  have : ContractibleSpace frontSlab := convex_frontSlab.contractibleSpace
    ⟨!₂[0, -1, 0], ⟨by simp, by simp, by simp⟩, by norm_num⟩
  let val : (twistedBottomTangle n).exterior → Space := fun x => (x.1 : ↥standardCube).1
  have hval : Continuous val := continuous_subtype_val.comp continuous_subtype_val
  have happ : ∀ e t, val ((twistedBottomTangle n).approach theArc e t) ∈ frontSlab := by
    intro e t
    refine ⟨(((twistedBottomTangle n).approach theArc e t).1 : ↥standardCube).2, ?_⟩
    change (facePoint false _ _ : Space) 1 ≤ _
    rw [facePoint_apply_one _ _ ⟨by linarith [t.2.1], by linarith [t.2.2]⟩]
    linarith [t.2.2]
  have hflat : ∀ t, val (flatParallel n t) ∈ frontSlab := by
    intro t
    refine ⟨((flatParallel n t).1 : ↥standardCube).2, ?_⟩
    change -(((Circle.exp (2 * Real.pi * n * (projIcc 0 1 zero_le_one (t : ℝ) : ℝ)) : ℂ) *
      Circle.exp (2 * Real.pi * (0 - n * (projIcc 0 1 zero_le_one (t : ℝ) : ℝ)))).re / 12) ≤ _
    rw [← Circle.coe_mul, ← Circle.exp_add]
    ring_nf
    simp
  have hmem : ∀ s, val (flatLongitude n s) ∈ frontSlab := by
    intro s
    simp only [flatLongitude, Path.trans_apply, Path.symm_apply]
    split_ifs <;> first | exact happ _ _ | exact hflat _
  let δ : Path (⟨val (flatLongitude n 0), hmem 0⟩ : frontSlab)
      ⟨val (flatLongitude n 0), hmem 0⟩ :=
    { toFun := fun s => ⟨val (flatLongitude n s), hmem s⟩
      continuous_toFun := (hval.comp (flatLongitude n).continuous).subtype_mk _
      source' := rfl
      target' := Subtype.ext (congrArg val ((flatLongitude n).target.trans (flatLongitude n).source.symm)) }
  exact loopClassInt_eq_zero_of_simplyConnected (frontSlabInclusion n) _
    (Subtype.ext (Subtype.ext (by
      change val (flatLongitude n 0) = val ((twistedBottomTangle n).basePoint theArc)
      rw [Path.source]))) δ fun t => Subtype.ext (Subtype.ext rfl)

/-- In the exterior of the unknotted component with framing `n` the longitude is `n` meridians. -/
theorem twistedBottomTangle_longitude_class :
    loopClassInt ((twistedBottomTangle n).longitude theArc) =
      n • loopClassInt ((twistedBottomTangle n).meridian theArc) := by
  change loopClassInt ((((twistedBottomTangle n).approach theArc false).trans
      ((twistedBottomTangle n).parallel theArc)).trans
        ((twistedBottomTangle n).approach theArc true).symm) =
    n • loopClassInt ((((twistedBottomTangle n).approach theArc true).trans
      ((twistedBottomTangle n).endCircle theArc)).trans
        ((twistedBottomTangle n).approach theArc true).symm)
  rw [loopClassInt_conj, ← loopClassInt_endCircleTimes, ← loopClassInt_conj
    ((twistedBottomTangle n).approach theArc true) (endCircleTimes n n)]
  conv_rhs => rw [← zero_add (loopClassInt _), ← loopClassInt_flatLongitude n]
  refine loopClassInt_eq_add ?_
  simp only [flatLongitude, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.eq.2 (parallel_homotopic n)]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk
      ((twistedBottomTangle n).approach theArc true))),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The disc coordinate about the circle which carries the unknotted component. -/
def arcCoord (q : Space) : ℂ :=
  ((-(12 * q 1) : ℝ) : ℂ) + ((12 * (√(q 0 ^ 2 + (q 2 + 1) ^ 2) - 1 / 4) : ℝ) : ℂ) * Complex.I

theorem arcCoord_ne_zero (x : (twistedBottomTangle n).exterior) :
    arcCoord (x.1 : ↥standardCube).1 ≠ 0 := by
  obtain ⟨⟨q, hq⟩, hx⟩ := x
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp [arcCoord] at hre him
  have hR : √(q 0 ^ 2 + (q 2 + 1) ^ 2) = 1 / 4 := by linarith
  have hsum : q 0 ^ 2 + (q 2 + 1) ^ 2 = 1 / 16 := by
    have := Real.sq_sqrt (show 0 ≤ q 0 ^ 2 + (q 2 + 1) ^ 2 by positivity)
    rw [hR] at this
    linarith
  have hz : 0 ≤ q 2 + 1 := by linarith [(abs_le.1 hq.2.2).1]
  have hc1 : -1 ≤ 4 * q 0 := by nlinarith [sq_nonneg (q 2 + 1)]
  have hc2 : 4 * q 0 ≤ 1 := by nlinarith [sq_nonneg (q 2 + 1)]
  let t : I := ⟨Real.arccos (4 * q 0) / Real.pi, by
    exact ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩⟩
  refine hx (mem_iUnion.2 ⟨theArc, TubeDomain.of t 0, ?_, ?_⟩)
  · simp [TubeDomain.of]
  refine Subtype.ext ?_
  change bottomArcPoint (twistDisc n (TubeDomain.of t 0)) = q
  have ht : Real.pi * (t : ℝ) = Real.arccos (4 * q 0) := by
    change Real.pi * (Real.arccos (4 * q 0) / Real.pi) = _
    field_simp
  have hsin : Real.sin (Real.pi * (t : ℝ)) = 4 * (q 2 + 1) := by
    rw [ht, Real.sin_arccos, show 1 - (4 * q 0) ^ 2 = (4 * (q 2 + 1)) ^ 2 by linarith,
      Real.sqrt_sq (by linarith)]
  have hcos : Real.cos (Real.pi * (t : ℝ)) = 4 * q 0 := by
    rw [ht, Real.cos_arccos hc1 hc2]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [bottomArcPoint, twistDisc, TubeDomain.of, hsin, hcos] <;> linarith

/-- The exterior seen from the unknotted component: the direction of the disc coordinate. -/
def aroundArc : C((twistedBottomTangle n).exterior, Circle) where
  toFun x := ⟨arcCoord (x.1 : ↥standardCube).1 / (‖arcCoord (x.1 : ↥standardCube).1‖ : ℂ), by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (arcCoord_ne_zero n x))]⟩
  continuous_toFun := by
    have hval : Continuous fun x : (twistedBottomTangle n).exterior =>
        (x.1 : ↥standardCube).1 := continuous_subtype_val.comp continuous_subtype_val
    have hc : Continuous fun x : (twistedBottomTangle n).exterior =>
        arcCoord (x.1 : ↥standardCube).1 :=
      Continuous.comp (g := arcCoord) (by unfold arcCoord; fun_prop) hval
    exact (hc.div (Complex.continuous_ofReal.comp hc.norm) fun x => by
      simpa using arcCoord_ne_zero n x).subtype_mk _

/-- Around the final end the direction of the disc coordinate is the coordinate itself. -/
theorem aroundArc_torusPoint_one (u : Circle) : aroundArc n (torusPoint n 1 u) = u := by
  refine Subtype.ext ?_
  have hc : arcCoord (bottomArcPoint (twistDisc n
      (TubeDomain.of 1 u (by rw [Circle.norm_coe]; norm_num)))) = u := by
    rw [show TubeDomain.of 1 (u : ℂ) (by rw [Circle.norm_coe]; norm_num) =
      ((1 : I), ⟨(u : ℂ), by simp [Circle.norm_coe]⟩) from rfl, twistDisc_one]
    have him := abs_le.1 ((Complex.abs_im_le_norm (u : ℂ)).trans (Circle.norm_coe u).le)
    have hR : √((-(1 / 4 + (u : ℂ).im / 12)) ^ 2 + (-1 + 1 : ℝ) ^ 2) =
        1 / 4 + (u : ℂ).im / 12 := by
      rw [neg_sq, neg_add_cancel, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
    apply Complex.ext <;> simp [arcCoord, bottomArcPoint] at hR ⊢
    · ring
    · rw [hR]; ring
  change arcCoord (bottomArcPoint (twistDisc n
      (TubeDomain.of 1 u (by rw [Circle.norm_coe]; norm_num)))) /
    (‖arcCoord (bottomArcPoint (twistDisc n
      (TubeDomain.of 1 u (by rw [Circle.norm_coe]; norm_num))))‖ : ℂ) = u
  rw [hc, Circle.norm_coe]
  simp

/-- The meridian of the unknotted component has infinite order. -/
theorem twistedBottomTangle_smul_meridian_class {j : ℤ}
    (hj : j • loopClassInt ((twistedBottomTangle n).meridian theArc) = 0) : j = 0 := by
  have hm : loopClassInt ((twistedBottomTangle n).meridian theArc) =
      loopClassInt ((twistedBottomTangle n).endCircle theArc) :=
    loopClassInt_conj _ _
  rw [hm] at hj
  have h := mul_eq_zero_of_smul_loopClassInt_eq_zero (aroundArc n)
    ((twistedBottomTangle n).endCircle theArc) (a := 0) (k := 1)
    (by rw [← torusPoint_one_one, aroundArc_torusPoint_one, Circle.exp_zero])
    (fun t => by
      rw [endCircle_eq_torusPoint, aroundArc_torusPoint_one]
      change _ = Circle.exp (0 + ((1 : ℤ) : ℝ) * t * (2 * Real.pi))
      congr 1
      push_cast
      ring) hj
  simpa using h

end FiniteTypeFoundations
