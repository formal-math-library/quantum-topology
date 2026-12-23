/-
The two sides of a polygonal path across a strictly convex disc of the plane.
-/
import Canon.LinkPoly.FoamEvaluation.Diagram
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Convex.Strict

/-!
# Sides of polygonal paths across a disc

A polygonal path in a strictly convex compact set from one boundary point to another has a
parity at the points off it: the sum of the angles of its segments, less the difference of the
angles of its ends measured from their outer normals, is a whole number of turns.  The parity is
constant along segments that miss the path and changes along one that crosses it once.  At the
other boundary points it depends on the two ends of the path alone.

## Main definitions

* `FloerLinks.OnePigment.rimSide`: the parity at a boundary point, from the ends.
* `FloerLinks.OnePigment.pathSide`: the parity at a point off a path.

## Main results

* `FloerLinks.OnePigment.pathSide_iff_of_free`: along a segment off the path.
* `FloerLinks.OnePigment.pathSide_iff_not_of_cross`: across the path.
* `FloerLinks.OnePigment.pathSide_iff_rimSide`: at the boundary.
-/

noncomputable section

open Set Filter Topology GlFoam Complex
open scoped Real

namespace FloerLinks.OnePigment

variable {U : Set (ℝ × ℝ)}

/-- The point of the plane as a complex number. -/
def planePoint : (ℝ × ℝ) →L[ℝ] ℂ :=
  equivRealProdCLM.symm.toContinuousLinearMap

@[simp]
theorem planePoint_re (x : ℝ × ℝ) : (planePoint x).re = x.1 := by
  simp [planePoint, equivRealProdCLM_symm_apply]

@[simp]
theorem planePoint_im (x : ℝ × ℝ) : (planePoint x).im = x.2 := by
  simp [planePoint, equivRealProdCLM_symm_apply]

theorem planePoint_injective : Function.Injective planePoint :=
  equivRealProdCLM.symm.injective

open Classical in
/-- A number by which the vectors to a boundary point from the other points of the set get a
positive real part. -/
def outerNormal (U : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℂ :=
  if h : ∃ c : ℂ, ∀ a ∈ U, a ≠ p → 0 < (c * (planePoint p - planePoint a)).re then h.choose else 1

/-- The outer normal at a boundary point of a strictly convex compact set. -/
theorem re_outerNormal_pos (hU : StrictConvex ℝ U) (hne : (interior U).Nonempty) {p : ℝ × ℝ}
    (hp : p ∈ frontier U) (hpU : p ∈ U) {a : ℝ × ℝ} (ha : a ∈ U) (hap : a ≠ p) :
    0 < (outerNormal U p * (planePoint p - planePoint a)).re := by
  have key : ∃ c : ℂ, ∀ a ∈ U, a ≠ p → 0 < (c * (planePoint p - planePoint a)).re := by
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hU.convex.interior isOpen_interior hp.2
    have hle : ∀ a ∈ U, f a ≤ f p := fun a ha => by
      have : a ∈ closure (interior U) := by
        rw [hU.convex.closure_interior_eq_closure_of_nonempty_interior hne]
        exact subset_closure ha
      exact closure_minimal (fun b hb => (hf b hb).le) (isClosed_le f.continuous continuous_const)
        this
    refine ⟨⟨f (1, 0), -f (0, 1)⟩, fun a ha hap => ?_⟩
    have hlt : f a < f p := by
      refine lt_of_le_of_ne (hle a ha) fun he => ?_
      have hmid := hU ha hpU hap (a := (1 / 2 : ℝ)) (b := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num)
      have := hf _ hmid
      simp only [map_add, map_smul, he, smul_eq_mul] at this
      linarith
    have e : ∀ x : ℝ × ℝ, f x = x.1 * f (1, 0) + x.2 * f (0, 1) := fun x => by
      conv_lhs => rw [show x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) by simp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [e a, e p] at hlt
    simp only [mul_re, sub_re, sub_im, planePoint_re, planePoint_im]
    linarith
  rw [outerNormal, dif_pos key]
  exact key.choose_spec a ha hap

/-- Two angles that are equal and less than a full turn apart are one number. -/
theorem eq_of_coe_angle_eq {x y : ℝ} (h : (x : Real.Angle) = y) (hlt : |x - y| < 2 * π) :
    x = y := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [hk, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hlt
  have : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  rw [← Int.cast_abs] at this
  have h1 : |k| < 1 := by exact_mod_cast this
  rw [Int.abs_lt_one_iff.1 h1, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  exact hk

/-- The angle at a point from one end of a segment to the other. -/
def segmentAngle (a b z : ℝ × ℝ) : ℝ :=
  arg ((planePoint b - planePoint z) / (planePoint a - planePoint z))

/-- The angle of the vector to a point, from the outer normal there. -/
def normalAngle (U : Set (ℝ × ℝ)) (p z : ℝ × ℝ) : ℝ :=
  arg (outerNormal U p * (planePoint p - planePoint z))

/-- The correction of the angle between two boundary points. -/
def rimCorrection (U : Set (ℝ × ℝ)) (s t z : ℝ × ℝ) : ℝ :=
  normalAngle U s z - normalAngle U t z + (arg (outerNormal U t) - arg (outerNormal U s))

/-- The number of turns of the path about the point. -/
def pathTurns (U : Set (ℝ × ℝ)) (v : ℕ → ℝ × ℝ) (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  ((∑ k ∈ Finset.range n, segmentAngle (v k) (v (k + 1)) z) +
    rimCorrection U (v 0) (v n) z) / (2 * π)

/-- The parity of the number of turns of the path about the point. -/
def pathSide (U : Set (ℝ × ℝ)) (v : ℕ → ℝ × ℝ) (n : ℕ) (z : ℝ × ℝ) : Prop :=
  Even ⌊pathTurns U v n z⌋

/-- The parity at a boundary point of a path with the ends `s` and `t`. -/
def rimSide (U : Set (ℝ × ℝ)) (s t p : ℝ × ℝ) : Prop :=
  Even ⌊(arg (outerNormal U p * (planePoint p - planePoint t)) -
    arg (outerNormal U p * (planePoint p - planePoint s)) + rimCorrection U s t p) / (2 * π)⌋

/-- The path, as a set. -/
def pathSet (v : ℕ → ℝ × ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ k ∈ Finset.range n, segment ℝ (v k) (v (k + 1))

theorem segment_subset_pathSet (v : ℕ → ℝ × ℝ) {n k : ℕ} (hk : k < n) :
    segment ℝ (v k) (v (k + 1)) ⊆ pathSet v n :=
  subset_biUnion_of_mem (u := fun j => segment ℝ (v j) (v (j + 1))) (Finset.mem_range.2 hk)

/-- Off a segment the angle between its ends does not jump. -/
theorem div_mem_slitPlane {a b z : ℝ × ℝ} (h : z ∉ segment ℝ a b) :
    (planePoint b - planePoint z) / (planePoint a - planePoint z) ∈ slitPlane := by
  have ha : planePoint a - planePoint z ≠ 0 := sub_ne_zero.2 fun e =>
    h (planePoint_injective e ▸ left_mem_segment ℝ a b)
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  set r := ((planePoint b - planePoint z) / (planePoint a - planePoint z)).re
  have hr : planePoint b - planePoint z = (r : ℂ) * (planePoint a - planePoint z) := by
    rw [show (r : ℂ) = (planePoint b - planePoint z) / (planePoint a - planePoint z) from
      Complex.ext rfl hc.2.symm, div_mul_cancel₀ _ ha]
  have h₁ := congrArg re hr
  have h₂ := congrArg im hr
  simp only [mul_re, mul_im, sub_re, sub_im, planePoint_re, planePoint_im, ofReal_re, ofReal_im,
    zero_mul, sub_zero, add_zero] at h₁ h₂
  have hr0 : r ≤ 0 := hc.1
  refine h ⟨-r / (1 - r), 1 / (1 - r), div_nonneg (by linarith) (by linarith),
    div_nonneg zero_le_one (by linarith), ?_, ?_⟩
  · rw [← add_div, div_eq_one_iff_eq (by linarith)]
    ring
  · have h0 : 1 - r ≠ 0 := by linarith
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith

theorem continuousAt_segmentAngle {a b z : ℝ × ℝ} (h : z ∉ segment ℝ a b) :
    ContinuousAt (segmentAngle a b) z := by
  have ha : planePoint a - planePoint z ≠ 0 := sub_ne_zero.2 fun e =>
    h (planePoint_injective e ▸ left_mem_segment ℝ a b)
  exact ContinuousAt.comp (g := arg)
    (f := fun z => (planePoint b - planePoint z) / (planePoint a - planePoint z))
    (continuousAt_arg (div_mem_slitPlane h))
    ((continuousAt_const.sub planePoint.continuous.continuousAt).div
      (continuousAt_const.sub planePoint.continuous.continuousAt) ha)

theorem continuousAt_normalAngle (hU : StrictConvex ℝ U) (hne : (interior U).Nonempty)
    {p z : ℝ × ℝ} (hp : p ∈ frontier U) (hpU : p ∈ U) (hz : z ∈ U) (hzp : z ≠ p) :
    ContinuousAt (normalAngle U p) z :=
  ContinuousAt.comp (g := arg) (f := fun z => outerNormal U p * (planePoint p - planePoint z))
    (continuousAt_arg (mem_slitPlane_iff.2 (.inl (re_outerNormal_pos hU hne hp hpU hz hzp))))
    (continuousAt_const.mul (continuousAt_const.sub planePoint.continuous.continuousAt))

/-- An angle from the outer normal, as an angle of the vectors. -/
theorem coe_normalAngle (hU : StrictConvex ℝ U) (hne : (interior U).Nonempty)
    {p z : ℝ × ℝ} (hp : p ∈ frontier U) (hpU : p ∈ U) (hz : z ∈ U) (hzp : z ≠ p) :
    (normalAngle U p z : Real.Angle) =
      arg (outerNormal U p) + arg (planePoint p - planePoint z) := by
  have h := re_outerNormal_pos hU hne hp hpU hz hzp
  refine arg_mul_coe_angle (fun e => ?_) (fun e => ?_) <;> simp [e] at h

/-- The angles along a path add up to that between its ends. -/
theorem coe_sum_segmentAngle (v : ℕ → ℝ × ℝ) {z : ℝ × ℝ} :
    ∀ n, (∀ k ≤ n, v k ≠ z) →
      ((∑ k ∈ Finset.range n, segmentAngle (v k) (v (k + 1)) z : ℝ) : Real.Angle) =
        arg (planePoint (v n) - planePoint z) - arg (planePoint (v 0) - planePoint z)
  | 0, _ => by simp
  | n + 1, h => by
    rw [Finset.sum_range_succ, Real.Angle.coe_add,
      coe_sum_segmentAngle v n fun k hk => h k (hk.trans n.le_succ), segmentAngle,
      arg_div_coe_angle (sub_ne_zero.2 fun e => h (n + 1) le_rfl (planePoint_injective e))
        (sub_ne_zero.2 fun e => h n n.le_succ (planePoint_injective e))]
    abel

theorem vertex_mem_pathSet (v : ℕ → ℝ × ℝ) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    v k ∈ pathSet v n := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact segment_subset_pathSet v (Nat.lt_succ_self j) (right_mem_segment ℝ _ _)
  · exact segment_subset_pathSet v hlt (left_mem_segment ℝ _ _)

/-- The ends and the interior of a disc for a path across it. -/
structure IsAcross (U : Set (ℝ × ℝ)) (v : ℕ → ℝ × ℝ) (n : ℕ) : Prop where
  /-- The set is strictly convex. -/
  strict : StrictConvex ℝ U
  /-- It has interior points. -/
  interior_nonempty : (interior U).Nonempty
  /-- The path has a segment. -/
  pos : 0 < n
  /-- The path stays in the set. -/
  mem : ∀ k ≤ n, v k ∈ U
  /-- It starts on the boundary. -/
  start : v 0 ∈ frontier U
  /-- It stops on the boundary. -/
  stop : v n ∈ frontier U

variable {v : ℕ → ℝ × ℝ} {n : ℕ}

namespace IsAcross

variable (h : IsAcross U v n)
include h

/-- Off the path the number of turns is whole. -/
theorem exists_pathTurns_eq {z : ℝ × ℝ} (hz : z ∈ U) (hzv : z ∉ pathSet v n) :
    ∃ j : ℤ, pathTurns U v n z = j := by
  have hne : ∀ k ≤ n, v k ≠ z := fun k hk e => hzv (e ▸ vertex_mem_pathSet v h.pos hk)
  have e : ((((∑ k ∈ Finset.range n, segmentAngle (v k) (v (k + 1)) z) +
      rimCorrection U (v 0) (v n) z) : ℝ) : Real.Angle) = (0 : ℝ) := by
    rw [rimCorrection]
    simp only [Real.Angle.coe_add, Real.Angle.coe_sub, Real.Angle.coe_zero,
      coe_sum_segmentAngle v n hne,
      coe_normalAngle h.strict h.interior_nonempty h.start (h.mem 0 (Nat.zero_le _)) hz
        (hne 0 (Nat.zero_le _)).symm,
      coe_normalAngle h.strict h.interior_nonempty h.stop (h.mem n le_rfl) hz (hne n le_rfl).symm]
    abel
  obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 e
  refine ⟨j, ?_⟩
  rw [sub_zero] at hj
  rw [pathTurns, hj, mul_div_cancel_left₀]
  positivity

theorem continuousAt_rimCorrection {z : ℝ × ℝ} (hz : z ∈ U) (h₀ : z ≠ v 0) (h₁ : z ≠ v n) :
    ContinuousAt (rimCorrection U (v 0) (v n)) z :=
  ((continuousAt_normalAngle h.strict h.interior_nonempty h.start (h.mem 0 (Nat.zero_le _)) hz
    h₀).sub (continuousAt_normalAngle h.strict h.interior_nonempty h.stop (h.mem n le_rfl) hz
      h₁)).add continuousAt_const

theorem continuousAt_pathTurns {z : ℝ × ℝ} (hz : z ∈ U) (hzv : z ∉ pathSet v n) :
    ContinuousAt (pathTurns U v n) z := by
  refine (ContinuousAt.add ?_ (h.continuousAt_rimCorrection hz ?_ ?_)).div_const _
  · exact tendsto_finsetSum _ fun k hk => continuousAt_segmentAngle fun hm =>
      hzv (segment_subset_pathSet v (Finset.mem_range.1 hk) hm)
  · exact fun e => hzv (e ▸ vertex_mem_pathSet v h.pos (Nat.zero_le _))
  · exact fun e => hzv (e ▸ vertex_mem_pathSet v h.pos le_rfl)

/-- Along a segment off the path the turns do not change. -/
theorem pathTurns_eq_of_free {a b : ℝ × ℝ} (ha : a ∈ U) (hb : b ∈ U)
    (hfree : Disjoint (segment ℝ a b) (pathSet v n)) :
    pathTurns U v n a = pathTurns U v n b := by
  have hcont : ContinuousOn (pathTurns U v n) (segment ℝ a b) := fun z hz =>
    (h.continuousAt_pathTurns (h.strict.convex.segment_subset ha hb hz)
      (Set.disjoint_left.1 hfree hz)).continuousWithinAt
  by_contra hne
  wlog hlt : pathTurns U v n a < pathTurns U v n b generalizing a b
  · exact this hb ha (segment_symm ℝ b a ▸ hfree) (segment_symm ℝ b a ▸ hcont) (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨i, hi⟩ := h.exists_pathTurns_eq ha (Set.disjoint_left.1 hfree (left_mem_segment ℝ a b))
  obtain ⟨j, hj⟩ := h.exists_pathTurns_eq hb (Set.disjoint_left.1 hfree (right_mem_segment ℝ a b))
  have hij : (i : ℝ) + 1 ≤ j := by
    rw [hi, hj] at hlt
    exact_mod_cast (Int.cast_lt.1 hlt : i < j)
  obtain ⟨z, hz, hzv⟩ := (convex_segment a b).isPreconnected.intermediate_value
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b) hcont
    (show (i : ℝ) + 1 / 2 ∈ Icc (pathTurns U v n a) (pathTurns U v n b) by
      rw [hi, hj]; constructor <;> linarith)
  obtain ⟨l, hl⟩ := h.exists_pathTurns_eq (h.strict.convex.segment_subset ha hb hz)
    (Set.disjoint_left.1 hfree hz)
  rw [hl] at hzv
  have h₁ : i < l := by
    have : (i : ℝ) < l := by linarith
    exact_mod_cast this
  have h₂ : l < i + 1 := by
    have : (l : ℝ) < i + 1 := by linarith
    exact_mod_cast this
  omega

/-- **Along a segment off the path the side stays.** -/
theorem pathSide_iff_of_free {a b : ℝ × ℝ} (ha : a ∈ U) (hb : b ∈ U)
    (hfree : Disjoint (segment ℝ a b) (pathSet v n)) :
    pathSide U v n a ↔ pathSide U v n b := by
  rw [pathSide, pathSide, h.pathTurns_eq_of_free ha hb hfree]

/-- **At a boundary point the side is that of the ends.** -/
theorem pathSide_iff_rimSide {p : ℝ × ℝ} (hp : p ∈ frontier U) (hpU : p ∈ U)
    (hpv : p ∉ pathSet v n) : pathSide U v n p ↔ rimSide U (v 0) (v n) p := by
  set κ := outerNormal U p
  have hne : ∀ k ≤ n, v k ≠ p := fun k hk e => hpv (e ▸ vertex_mem_pathSet v h.pos hk)
  have hpos : ∀ k ≤ n, 0 < (κ * (planePoint p - planePoint (v k))).re := fun k hk =>
    re_outerNormal_pos h.strict h.interior_nonempty hp hpU (h.mem k hk) (hne k hk)
  have key : ∀ m ≤ n, ∑ k ∈ Finset.range m, segmentAngle (v k) (v (k + 1)) p =
      arg (κ * (planePoint p - planePoint (v m))) -
        arg (κ * (planePoint p - planePoint (v 0))) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      suffices segmentAngle (v m) (v (m + 1)) p = arg (κ * (planePoint p - planePoint (v (m + 1))))
          - arg (κ * (planePoint p - planePoint (v m))) by rw [this]; ring
      have h₁ := hpos (m + 1) hm
      have h₀ := hpos m (Nat.le_of_succ_le hm)
      have b₁ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl h₁))
      have b₀ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl h₀))
      have hk : κ ≠ 0 := fun e => by simp [e] at h₁
      have e : (planePoint (v (m + 1)) - planePoint p) / (planePoint (v m) - planePoint p) =
          (κ * (planePoint p - planePoint (v (m + 1)))) /
            (κ * (planePoint p - planePoint (v m))) := by
        rw [mul_div_mul_left _ _ hk, ← neg_sub (planePoint (v (m + 1))),
          ← neg_sub (planePoint (v m)), neg_div_neg_eq]
      refine eq_of_coe_angle_eq ?_ ?_
      · rw [segmentAngle, e, arg_div_coe_angle (fun e => by simp [e] at h₁)
          (fun e => by simp [e] at h₀), Real.Angle.coe_sub]
      · have := arg_mem_Ioc ((planePoint (v (m + 1)) - planePoint p) /
          (planePoint (v m) - planePoint p))
        rw [segmentAngle, abs_lt]
        constructor <;> linarith [this.1, this.2]
  rw [pathSide, rimSide, pathTurns, key n le_rfl]

/-- **Across the path the side changes**, if it is crossed once. -/
theorem pathSide_iff_not_of_cross {a b x : ℝ × ℝ} {k : ℕ} (ha : a ∈ U) (hb : b ∈ U) (hk : k < n)
    (hxab : x ∈ openSegment ℝ a b) (hx : x ∈ openSegment ℝ (v k) (v (k + 1)))
    (hdet : det2 (v (k + 1) - v k) (b - a) ≠ 0)
    (hother : ∀ j < n, j ≠ k → x ∉ segment ℝ (v j) (v (j + 1)))
    (hone : segment ℝ a b ∩ pathSet v n ⊆ {x}) :
    pathSide U v n a ↔ ¬ pathSide U v n b := by
  classical
  rw [openSegment_eq_image'] at hxab hx
  obtain ⟨θ, ⟨hθ₀, hθ₁⟩, rfl⟩ := hxab
  obtain ⟨ρ, ⟨hρ₀, hρ₁⟩, hρ⟩ := hx
  dsimp only at hρ hother hone
  set d := b - a with hd
  set e := v (k + 1) - v k with he
  have hd0 : d ≠ 0 := fun e' => hdet (by simp [e', det2])
  set w : ℝ → ℝ × ℝ := fun τ => a + (θ + τ) • d with hw
  have hw0 : w 0 = a + θ • d := by simp [w]
  have hwc : Continuous w := by fun_prop
  have hwU : ∀ τ ∈ Icc (-θ) (1 - θ), w τ ∈ segment ℝ a b := fun τ hτ => by
    rw [segment_eq_image']
    exact ⟨θ + τ, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, rfl⟩
  have hoff : ∀ τ ∈ Icc (-θ) (1 - θ), τ ≠ 0 → w τ ∉ pathSet v n := fun τ hτ h0 hm => h0 <| by
    have := hone ⟨hwU τ hτ, hm⟩
    simpa [w, hd0, add_smul] using this
  -- the two halves
  have half : ∀ τ ∈ Icc (-θ) (1 - θ), (0 < τ → pathTurns U v n (w τ) = pathTurns U v n b) ∧
      (τ < 0 → pathTurns U v n (w τ) = pathTurns U v n a) := by
    intro τ hτ
    have hin := h.strict.convex.segment_subset ha hb (hwU τ hτ)
    constructor <;> intro hlt
    · refine h.pathTurns_eq_of_free hin hb (Set.disjoint_left.2 fun z hz => ?_)
      rw [show b = w (1 - θ) by simp [w, d], segment_eq_image'] at hz
      obtain ⟨r, ⟨hr₀, hr₁⟩, rfl⟩ := hz
      dsimp only
      rw [show w τ + r • (w (1 - θ) - w τ) = w (τ + r * (1 - θ - τ)) by
        simp only [w]; module]
      exact hoff _ ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩ (by nlinarith [hτ.2])
    · refine h.pathTurns_eq_of_free hin ha (Set.disjoint_left.2 fun z hz => ?_)
      rw [show a = w (-θ) by simp [w], segment_eq_image'] at hz
      obtain ⟨r, ⟨hr₀, hr₁⟩, rfl⟩ := hz
      dsimp only
      rw [show w τ + r • (w (-θ) - w τ) = w (τ + r * (-θ - τ)) by
        simp only [w]; module]
      exact hoff _ ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩ (by nlinarith [hτ.1])
  have hxU : w 0 ∈ U :=
    h.strict.convex.segment_subset ha hb (hwU 0 ⟨by linarith, by linarith⟩)
  have hne_end : ∀ {j}, j ≤ n → w 0 ≠ v j := fun {j} hj e' => by
    rw [hw0, ← hρ] at e'
    have hopen : v k + ρ • e ≠ v k ∧ v k + ρ • e ≠ v (k + 1) := by
      have he0 : e ≠ 0 := fun e'' => hdet (by simp [e'', det2])
      constructor <;> intro e''
      · simp [he0, hρ₀.ne'] at e''
      · have e3 : ρ • e = (1 : ℝ) • e := by
          rw [one_smul, he, eq_sub_iff_add_eq', e'']
        exact hρ₁.ne (smul_left_injective ℝ he0 e3)
    by_cases hjk : j = k ∨ j = k + 1
    · rcases hjk with rfl | rfl
      exacts [hopen.1 e', hopen.2 e']
    push Not at hjk
    rcases eq_or_lt_of_le hj with rfl | hlt
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := h.pos; omega⟩
      exact hother i (by omega) (by omega) (by rw [← hρ, e']; exact right_mem_segment ℝ _ _)
    · exact hother j hlt hjk.1 (by rw [← hρ, e']; exact left_mem_segment ℝ _ _)
  -- the other angles do not jump
  set R : ℝ → ℝ := fun τ => (∑ j ∈ (Finset.range n).erase k,
      segmentAngle (v j) (v (j + 1)) (w τ)) + rimCorrection U (v 0) (v n) (w τ) with hR
  have hRc : ContinuousAt R 0 := by
    refine ContinuousAt.add (tendsto_finsetSum _ fun j hj => ?_)
      ((h.continuousAt_rimCorrection hxU (hne_end (Nat.zero_le _)) (hne_end le_rfl)).comp
        hwc.continuousAt)
    obtain ⟨hjk, hj⟩ := Finset.mem_erase.1 hj
    refine (continuousAt_segmentAngle ?_).comp hwc.continuousAt
    rw [hw0]
    exact hother j (Finset.mem_range.1 hj) hjk
  have hsplit : ∀ τ, pathTurns U v n (w τ) =
      (segmentAngle (v k) (v (k + 1)) (w τ) + R τ) / (2 * π) := fun τ => by
    rw [pathTurns, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hk), hR, add_assoc]
  -- the angle of the crossed segment jumps by a turn
  set Q : ℝ → ℂ := fun τ => (planePoint (v (k + 1)) - planePoint (w τ)) /
    (planePoint (v k) - planePoint (w τ)) with hQ
  have hAne : planePoint (v k) - planePoint (w 0) ≠ 0 :=
    sub_ne_zero.2 fun e' => hne_end hk.le (planePoint_injective e').symm
  have hQc : ContinuousAt Q 0 := by
    refine ContinuousAt.div ?_ ?_ hAne <;>
      exact continuousAt_const.sub (planePoint.continuous.comp hwc).continuousAt
  have hq : (Q 0) = (((ρ - 1) / ρ : ℝ) : ℂ) := by
    simp only [Q]
    rw [div_eq_iff hAne, hw0, ← hρ, he, map_add, map_smul, map_sub, Complex.real_smul]
    push_cast
    have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ₀.ne'
    field_simp
    ring
  have hqre : (Q 0).re < 0 ∧ (Q 0).im = 0 := by
    rw [hq, ofReal_re, ofReal_im]
    exact ⟨div_neg_of_neg_of_pos (by linarith) hρ₀, rfl⟩
  have him : ∀ τ, (Q τ).im = τ * det2 e d /
      normSq (planePoint (v k) - planePoint (w τ)) := fun τ => by
    simp only [Q, div_im, sub_re, sub_im, planePoint_re, planePoint_im, ← sub_div]
    congr 1
    have h₁ := congrArg Prod.fst hρ
    have h₂ := congrArg Prod.snd hρ
    simp only [he, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] at h₁ h₂
    simp only [w, det2, he, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    linear_combination ((v (k + 1)).2 - (v k).2) * h₁ - ((v (k + 1)).1 - (v k).1) * h₂
  have hnorm : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < normSq (planePoint (v k) - planePoint (w τ)) :=
    (((continuous_normSq.comp (continuous_const.sub (planePoint.continuous.comp hwc)))).tendsto
      0).eventually (lt_mem_nhds (normSq_pos.2 hAne))
  have lim : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      Tendsto (fun τ => segmentAngle (v k) (v (k + 1)) (w (ε * τ)))
      (𝓝[>] 0) (𝓝 (if 0 < ε * det2 e d then π else -π)) := by
    intro ε hε
    have hτ : Tendsto (fun τ : ℝ => ε * τ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_mul ε)
    have hQt := hQc.tendsto.comp hτ
    have hn := hτ.eventually hnorm
    split_ifs with hpos
    · refine (tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hqre.1 hqre.2).comp
        (tendsto_nhdsWithin_iff.2 ⟨hQt, ?_⟩)
      filter_upwards [hn, self_mem_nhdsWithin] with τ hτn hτp
      show 0 ≤ (Q (ε * τ)).im
      rw [him, show ε * τ * det2 e d = τ * (ε * det2 e d) by ring]
      exact (div_pos (mul_pos hτp hpos) hτn).le
    · refine (tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hqre.1 hqre.2).comp
        (tendsto_nhdsWithin_iff.2 ⟨hQt, ?_⟩)
      filter_upwards [hn, self_mem_nhdsWithin] with τ hτn hτp
      show (Q (ε * τ)).im < 0
      rw [him, show ε * τ * det2 e d = τ * (ε * det2 e d) by ring]
      refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hτp ?_) hτn
      refine lt_of_le_of_ne (not_lt.1 hpos) (mul_ne_zero ?_ hdet)
      rcases hε with rfl | rfl <;> norm_num
  have hRt : ∀ ε : ℝ, Tendsto (fun τ => R (ε * τ)) (𝓝[>] 0) (𝓝 (R 0)) := fun ε =>
    hRc.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_mul ε))
  have hdiff : Tendsto (fun τ => pathTurns U v n (w (1 * τ)) - pathTurns U v n (w (-1 * τ)))
      (𝓝[>] 0) (𝓝 (if 0 < det2 e d then 1 else -1)) := by
    have := ((((lim 1 (.inl rfl)).add (hRt 1)).div_const (2 * π)).sub
      (((lim (-1) (.inr rfl)).add (hRt (-1))).div_const (2 * π)))
    simp only [← hsplit] at this
    convert this using 2
    · rcases lt_or_gt_of_ne hdet with hlt | hgt
      · simp only [hlt.not_gt, one_mul, neg_one_mul, neg_pos, hlt, if_true, if_false]
        field_simp
        ring
      · simp only [hgt.not_gt, one_mul, neg_one_mul, neg_pos, hgt, if_true, if_false]
        field_simp
        ring
  have hconst : (fun τ => pathTurns U v n (w (1 * τ)) - pathTurns U v n (w (-1 * τ))) =ᶠ[𝓝[>] 0]
      fun _ => pathTurns U v n b - pathTurns U v n a := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_min hθ₀ (sub_pos.2 hθ₁)))] with τ hτ hτ'
    rw [one_mul, neg_one_mul, (half τ ⟨by linarith [mem_Ioi.1 hτ], (mem_Iic.1 hτ').trans
      (min_le_right _ _)⟩).1 hτ, (half (-τ) ⟨neg_le_neg ((mem_Iic.1 hτ').trans (min_le_left _ _)),
      by linarith [mem_Ioi.1 hτ]⟩).2 (neg_lt_zero.2 hτ)]
  have hval : pathTurns U v n b - pathTurns U v n a = if 0 < det2 e d then 1 else -1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm) hdiff
  obtain ⟨i, hi⟩ := h.exists_pathTurns_eq ha fun hm => by
    have := hone ⟨left_mem_segment ℝ a b, hm⟩
    simp [hd0, hθ₀.ne'] at this
  obtain ⟨j, hj⟩ := h.exists_pathTurns_eq hb fun hm => by
    have := hone ⟨right_mem_segment ℝ a b, hm⟩
    rw [mem_singleton_iff, ← sub_eq_iff_eq_add'] at this
    exact hθ₁.ne (smul_left_injective ℝ hd0 (show θ • d = (1 : ℝ) • d by rw [one_smul, ← this]))
  rw [pathSide, pathSide, hi, hj, Int.floor_intCast, Int.floor_intCast]
  rw [hi, hj] at hval
  have : j = i + 1 ∨ j = i - 1 := by
    split_ifs at hval
    · left
      have : (j : ℝ) = i + 1 := by linarith
      exact_mod_cast this
    · right
      have : (j : ℝ) = i - 1 := by linarith
      exact_mod_cast this
  rcases this with rfl | rfl <;> simp [parity_simps]

end IsAcross

end FloerLinks.OnePigment

end
