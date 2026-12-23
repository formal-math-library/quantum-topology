/-
The transfer linking number of a loop of the swept surface with itself.
-/
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Basis
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Shape
import Canon.Lemmas.Analysis.GaussLinking.TorusSlope
import Canon.Lemmas.GordonLitherland.CrosscapSelf

/-!
# A core loop against itself

The unit normal of the swept surface along a core loop is its outer normal in the plane of the
loop, turned about the loop as often as the band is.  A short push along it is deformed, off the
loop, into a push along the radii, and then together with the loop into a slope curve of a torus
round a circle.

## Main results

* `Knot.SliceRibbon.Lisca.Chessboard.transfer_coreLoop_self`: the transfer linking number of a
  loop with itself is the number of half turns of its band.
-/

open scoped ContDiff Topology
open Set Filter Real
open Canon.PlatModel (twistTurn)

noncomputable section

namespace Knot.SliceRibbon.Lisca.Chessboard

open Knot.GordonLitherland

variable {n : ℕ} {c : Fin n → ℤ}

/-! ### Coordinates of a side -/

theorem inner_sidePoint (h : Bool) (q q' : ℝ × ℝ) (u u' : ℝ) :
    inner ℝ (sidePoint h q u) (sidePoint h q' u') = q.1 * q'.1 + q.2 * q'.2 + u * u' := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  cases h <;> simp [sidePoint, bandCoord] <;> ring

theorem sidePoint_add_smul (h : Bool) (q q' : ℝ × ℝ) (u u' r : ℝ) :
    sidePoint h q u + r • sidePoint h q' u' = sidePoint h (q + r • q') (u + r * u') := by
  ext j
  cases h <;> fin_cases j <;> simp [sidePoint, bandCoord]
  all_goals ring

/-- The first coordinate of a point in the coordinates of a side. -/
def sideFst (h : Bool) (p : E3) : ℝ := if h then -p 1 else p 0

/-- The second coordinate of a point in the coordinates of a side. -/
def sideSnd (h : Bool) (p : E3) : ℝ := if h then p 0 else p 1

@[simp] theorem sideFst_sidePoint (h : Bool) (q : ℝ × ℝ) (u : ℝ) :
    sideFst h (sidePoint h q u) = q.1 := by
  cases h <;> simp [sideFst, sidePoint, bandCoord]

@[simp] theorem sideSnd_sidePoint (h : Bool) (q : ℝ × ℝ) (u : ℝ) :
    sideSnd h (sidePoint h q u) = q.2 := by
  cases h <;> simp [sideSnd, sidePoint, bandCoord]

theorem differentiable_sideFst (h : Bool) : Differentiable ℝ (sideFst h) := by
  unfold sideFst
  cases h <;> simp <;> fun_prop

theorem differentiable_sideSnd (h : Bool) : Differentiable ℝ (sideSnd h) := by
  unfold sideSnd
  cases h <;> simp <;> fun_prop

theorem hasDerivAt_loopPoint (n i : ℕ) (t : ℝ) :
    HasDerivAt (loopPoint n i)
      (sidePoint (bandSide n i) (deriv loopX t, 0) (sin t / 2)) t := by
  have e : loopPoint n i = fun s => loopX s • sidePoint (bandSide n i) (1, 0) 0 +
      ((i : ℝ) + loopPlace s) • sidePoint (bandSide n i) (0, 0) 1 := by
    funext s
    ext j
    cases hb : bandSide n i <;> fin_cases j <;> simp [loopPoint, sidePoint, bandCoord, hb]
  rw [e]
  refine (((hasDerivAt_loopX t).smul_const _).add
    (((hasDerivAt_loopPlace t).const_add (i : ℝ)).smul_const _)).congr_deriv ?_
  ext j
  cases hb : bandSide n i <;> fin_cases j <;> simp [sidePoint, bandCoord]

theorem levelGrad_sidePoint (n : ℕ) (h : Bool) (X u : ℝ) :
    levelGrad n (sidePoint h (X, 0) u) = sidePoint h (levelFactor h (pattern n u) * X, 0)
      (deriv (pattern n) u / 2 * (2 - X ^ 2)) := by
  ext j
  cases h <;> fin_cases j <;> simp [levelGrad, sidePoint, bandCoord, levelFactor]
  all_goals exact Or.inl (by ring)

/-! ### The normal of the surface along a loop -/

/-- A function vanishing on a set near a point has no slope along the tangent vectors. -/
theorem slope_eq_zero_of_tangent {S U : Set E3} {f : E3 → ℝ} {p w : E3} {d : ℝ}
    (hf : DifferentiableAt ℝ f p) (hU : U ∈ 𝓝 p) (hp : p ∈ S) (h : ∀ q ∈ S ∩ U, f q = 0)
    (hw : w ∈ tangentConeAt ℝ S p) (hd : HasDerivAt (fun r : ℝ => f (p + r • w)) d 0) : d = 0 := by
  have hl : HasDerivAt (fun r : ℝ => p + r • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  rw [← (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique hd]
  exact fderiv_eq_zero_of_tangent hf hU (h p ⟨hp, mem_of_mem_nhds hU⟩) h hw

/-- In the middle between two saddles the surface consists of two strips. -/
theorem surface_strips {i : ℕ} (hi : i < n) {q : E3} (hq : q ∈ surface n c)
    (hu : q 2 ∈ Ioo ((i : ℝ) + 1 / 4) (i + 3 / 4)) :
    sideFst (bandSide n i) q = -1 ∨ ∃ b : ℝ, b ^ 2 ≤ 1 ∧
      sideFst (bandSide n i) q = 1 - sin (bandTurn c i (q 2)) * b ∧
      sideSnd (bandSide n i) q = cos (bandTurn c i (q 2)) * b := by
  obtain ⟨q₀, h0, e⟩ := (mem_surface_iff_of_slab ⟨by linarith [hu.1], hu.2⟩).1.1 hq
  obtain ⟨⟨a, b⟩, he⟩ := exists_sidePoint (bandSide n i) q₀
  have h2 : q₀ 2 = q 2 := by rw [← e, bandMap_apply_two]
  rw [h2] at he
  obtain ⟨hl, hr⟩ := level_rim_sidePoint hi (a, b) (u := q 2)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [← he, h0.1, slabValue, step_of_ge (by linarith [hu.1]), step_of_ge (by linarith [hu.2]),
    one_mul, eq_comm, mul_eq_zero, or_iff_right (sideValue_ne_zero _), levelAt] at hl
  rw [← he] at hr
  have hr' := h0.2
  rw [hr] at hr'
  simp only at hl hr'
  have hb : b ^ 2 ≤ 1 := by linarith
  rw [← e, he, bandMap_sidePoint, sidePoint_apply_two]
  rcases sq_eq_one_iff.1 (show a ^ 2 = 1 by linarith) with rfl | rfl
  · exact Or.inr ⟨b, hb, by simp [twistTurn_right _ hb]⟩
  · exact Or.inl (by simp [twistTurn_left])

/-- The angle of the normal about a loop. -/
def normalAngle (c : Fin n → ℤ) (i : ℕ) (t : ℝ) : ℝ := turns c i * π * loopPhase t

theorem contDiff_normalAngle (i : ℕ) : ContDiff ℝ ∞ (normalAngle c i) :=
  contDiff_const.mul contDiff_loopPhase

theorem normalAngle_add_two_pi (i : ℕ) (t : ℝ) :
    normalAngle c i (t + 2 * π) = normalAngle c i t + turns c i * π := by
  rw [normalAngle, normalAngle, loopPhase_add_two_pi]
  ring

/-- The speed of a loop. -/
def loopSpeed (t : ℝ) : ℝ := √((sin t / 2) ^ 2 + deriv loopX t ^ 2)

theorem loopSpeed_pos (t : ℝ) : 0 < loopSpeed t := sqrt_pos.2 (velocity_ne_zero t)

theorem contDiff_deriv_loopX : ContDiff ℝ ∞ (deriv loopX) :=
  (contDiff_infty_iff_deriv.1 contDiff_loopX).2

theorem contDiff_loopSpeed : ContDiff ℝ ∞ loopSpeed := by
  have h := contDiff_deriv_loopX
  exact ContDiff.sqrt (by fun_prop) fun t => (velocity_ne_zero t).ne'

theorem periodic_deriv_loopX : Function.Periodic (deriv loopX) (2 * π) := fun t => by
  rw [← deriv_comp_add_const, funext periodic_loopX]

theorem periodic_loopSpeed : Function.Periodic loopSpeed (2 * π) := fun t => by
  simp [loopSpeed, periodic_deriv_loopX t]

/-- The first coordinate of the field that moves from the normal to the radii. -/
def fieldFst (s t : ℝ) : ℝ := (1 - s) * (sin t / 2 / loopSpeed t) + s * loopX t

/-- The height of the field that moves from the normal to the radii. -/
def fieldHeight (s t : ℝ) : ℝ := (1 - s) * (-deriv loopX t / loopSpeed t) + s * (-cos t / 2)

/-- The field that moves from the outer normal in the plane of a loop to the radii. -/
def planeField (n i : ℕ) (s t : ℝ) : E3 :=
  sidePoint (bandSide n i) (fieldFst s t, 0) (fieldHeight s t)

/-- The same field turned about the loop with the surface, by `δ` more. -/
def turnedField (n : ℕ) (c : Fin n → ℤ) (i : ℕ) (δ s t : ℝ) : E3 :=
  sidePoint (bandSide n i)
    (cos (normalAngle c i t + δ) * fieldFst s t, sin (normalAngle c i t + δ) * (1 - s / 2))
    (cos (normalAngle c i t + δ) * fieldHeight s t)

theorem contDiff_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s t : E → ℝ}
    (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun x => fieldFst (s x) (t x)) ∧
      ContDiff ℝ ∞ fun x => fieldHeight (s x) (t x) := by
  have hN := contDiff_loopSpeed.comp ht
  have hN0 : ∀ x, loopSpeed (t x) ≠ 0 := fun x => (loopSpeed_pos _).ne'
  refine ⟨((contDiff_const.sub hs).mul (((contDiff_sin.comp ht).div_const 2).div hN hN0)).add
    (hs.mul (contDiff_loopX.comp ht)), ((contDiff_const.sub hs).mul
      ((contDiff_deriv_loopX.comp ht).neg.div hN hN0)).add
    (hs.mul ((contDiff_cos.comp ht).neg.div_const 2))⟩

theorem contDiff_turnedField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : ℕ) (δ : ℝ)
    {s t : E → ℝ} (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun x => turnedField n c i δ (s x) (t x) := by
  obtain ⟨hA, hB⟩ := contDiff_field hs ht
  have hφ := ((contDiff_normalAngle (c := c) i).comp ht).add (contDiff_const (c := δ))
  exact contDiff_sidePoint _ ((contDiff_cos.comp hφ).mul hA)
    ((contDiff_sin.comp hφ).mul (contDiff_const.sub (hs.div_const 2)))
    ((contDiff_cos.comp hφ).mul hB)

theorem fieldFst_periodic (s : ℝ) : Function.Periodic (fieldFst s) (2 * π) := fun t => by
  simp [fieldFst, periodic_loopX t, periodic_loopSpeed t]

theorem fieldHeight_periodic (s : ℝ) : Function.Periodic (fieldHeight s) (2 * π) := fun t => by
  simp [fieldHeight, periodic_deriv_loopX t, periodic_loopSpeed t]

theorem turnedField_double_periodic (i : ℕ) (δ s : ℝ) :
    Function.Periodic (fun t => turnedField n c i δ s (2 * t)) (2 * π) := fun t => by
  have e : 2 * (t + 2 * π) = 2 * t + 2 * π + 2 * π := by ring
  have hφ : normalAngle c i (2 * t + 2 * π + 2 * π) + δ =
      normalAngle c i (2 * t) + δ + turns c i * (2 * π) := by
    rw [normalAngle_add_two_pi, normalAngle_add_two_pi]
    ring
  simp only [turnedField, e, hφ, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  rw [fieldFst_periodic, fieldFst_periodic, fieldHeight_periodic, fieldHeight_periodic]

theorem turnedField_zero_inner (i : ℕ) (t : ℝ) (q : ℝ × ℝ) (u : ℝ) :
    inner ℝ (turnedField n c i 0 0 t) (sidePoint (bandSide n i) q u) =
      cos (normalAngle c i t) * ((sin t / 2 * q.1 - deriv loopX t * u) / loopSpeed t) +
        sin (normalAngle c i t) * q.2 := by
  rw [turnedField, inner_sidePoint]
  simp only [fieldFst, fieldHeight, add_zero, sub_zero, one_mul, zero_mul, zero_div, mul_one]
  ring

theorem norm_turnedField_zero (i : ℕ) (t : ℝ) : ‖turnedField n c i 0 0 t‖ = 1 := by
  have h : inner ℝ (turnedField n c i 0 0 t) (turnedField n c i 0 0 t) = (1 : ℝ) := by
    conv_lhs => arg 3; rw [turnedField]
    rw [turnedField_zero_inner]
    simp only [fieldFst, fieldHeight, add_zero, sub_zero, one_mul, zero_mul, zero_div, mul_one]
    have hN := (loopSpeed_pos t).ne'
    have hsq : (sin t / 2) ^ 2 + deriv loopX t ^ 2 = loopSpeed t ^ 2 :=
      (sq_sqrt (velocity_ne_zero t).le).symm
    field_simp
    linear_combination cos (normalAngle c i t) ^ 2 * 4 * hsq +
      4 * loopSpeed t ^ 2 * sin_sq_add_cos_sq (normalAngle c i t)
  rw [real_inner_self_eq_norm_sq, sq_eq_one_iff] at h
  exact h.resolve_right (by linarith [norm_nonneg (turnedField n c i 0 0 t)])

theorem deriv_loopX_middle {t : ℝ} (h : loopPlace t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    deriv loopX t = 0 := by
  have he : (fun s => loopX s ^ 2) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [(hasDerivAt_loopPlace t).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds h.1 h.2)] with s hs
    exact loopX_sq_middle (Ioo_subset_Icc_self hs)
  have h1 := ((hasDerivAt_loopX t).pow 2).unique
    ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq he)
  rcases sq_eq_one_iff.1 (loopX_sq_middle (Ioo_subset_Icc_self h)) with e | e <;>
    simpa [e] using h1

theorem loopPoint_line (i : ℕ) (t r : ℝ) (q : ℝ × ℝ) (u : ℝ) :
    loopPoint n i t + r • sidePoint (bandSide n i) q u =
      sidePoint (bandSide n i) (loopX t + r * q.1, r * q.2) (i + loopPlace t + r * u) := by
  rw [loopPoint, sidePoint_add_smul]
  congr 1
  ext <;> simp

/-- The turned normal is normal to the surface. -/
theorem turnedField_normal {i : ℕ} (hi : i < n) (t : ℝ) {w : E3}
    (hw : w ∈ tangentConeAt ℝ (surface n c) (loopPoint n i t)) :
    inner ℝ (turnedField n c i 0 0 t) w = 0 := by
  obtain ⟨⟨wa, wb⟩, hwe⟩ := exists_sidePoint (bandSide n i) w
  rw [hwe, turnedField_zero_inner]
  set h := bandSide n i with hh
  set wu := w 2
  have hp := (loopPoint_mem_surface (c := c) hi t).1
  simp only
  by_cases hmid : loopPlace t ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  · have hu : loopPoint n i t 2 ∈ Ioo ((i : ℝ) + 1 / 4) (i + 3 / 4) := by
      simp only [loopPoint, sidePoint_apply_two]
      exact ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
    have hsin : sin t ≠ 0 := fun e => by
      rcases loopPlace_of_sin e with e' | e' <;> rw [e'] at hmid <;> linarith [hmid.1, hmid.2]
    have hsq := sq_eq_one_iff.1 (loopX_sq_middle (Ioo_subset_Icc_self hmid))
    have hX' := deriv_loopX_middle hmid
    have hopen : IsOpen {q : E3 | q 2 ∈ Ioo ((i : ℝ) + 1 / 4) (i + 3 / 4)} :=
      isOpen_Ioo.preimage (by fun_prop)
    rw [hX', zero_mul, sub_zero]
    rcases lt_or_gt_of_ne hsin with hs | hs
    · have hx : loopX t = -1 := hsq.resolve_left fun e => by linarith [loopX_nonpos hs.le]
      have hwa : wa = 0 := by
        refine slope_eq_zero_of_tangent (f := fun q => sideFst h q + 1)
          ((differentiable_sideFst h).add_const 1 _)
          ((hopen.inter (isOpen_lt (differentiable_sideFst h).continuous
            (continuous_const (y := (0 : ℝ))))).mem_nhds ⟨hu, by simp [loopPoint, h, hx]⟩)
          hp (fun q hq => ?_) hw ?_
        · rcases surface_strips hi hq.1 hq.2.1 with e | ⟨b, hb, e, -⟩
          · simp [h, e]
          · have hneg : sideFst h q < 0 := hq.2.2
            rw [hh, e] at hneg
            nlinarith [sin_sq_add_cos_sq (bandTurn c i (q 2))]
        · simp only [hwe, loopPoint_line, h, sideFst_sidePoint, hx]
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const wa).const_add (-1 : ℝ)).add_const 1
      obtain ⟨m, hm⟩ := loopPhase_int (t := t) (Or.inr hs.le)
      rw [hwa, normalAngle, hm, show (turns c i : ℝ) * π * m = ((turns c i * m : ℤ) : ℝ) * π by
        push_cast; ring, sin_int_mul_pi]
      simp
    · have hx : loopX t = 1 := hsq.resolve_right fun e => by linarith [loopX_nonneg hs.le]
      have hN : loopSpeed t = sin t / 2 := by
        rw [loopSpeed, hX', sq (0 : ℝ), mul_zero, add_zero, sqrt_sq (by linarith)]
      have hd : cos (bandTurn c i (i + loopPlace t)) * wa +
          sin (bandTurn c i (i + loopPlace t)) * wb = 0 := by
        have hθ : Differentiable ℝ fun q : E3 => bandTurn c i (q 2) :=
          ((contDiff_bandTurn i).differentiable (by simp)).comp (by fun_prop)
        refine slope_eq_zero_of_tangent (f := fun q => cos (bandTurn c i (q 2)) *
            (sideFst h q - 1) + sin (bandTurn c i (q 2)) * sideSnd h q)
          (((hθ.cos.mul ((differentiable_sideFst h).sub_const 1)).add
            (hθ.sin.mul (differentiable_sideSnd h))) _)
          ((hopen.inter (isOpen_lt (continuous_const (y := (0 : ℝ)))
            (differentiable_sideFst h).continuous)).mem_nhds ⟨hu, by simp [loopPoint, h, hx]⟩)
          hp (fun q hq => ?_) hw ?_
        · rcases surface_strips hi hq.1 hq.2.1 with e | ⟨b, -, e, e'⟩
          · have hpos : 0 < sideFst h q := hq.2.2
            rw [hh, e] at hpos
            linarith
          · simp only [h, e, e']
            ring
        · simp only [hwe, loopPoint_line, h, sideFst_sidePoint, sideSnd_sidePoint,
            sidePoint_apply_two, hx, add_sub_cancel_left]
          have ha : HasDerivAt (fun r : ℝ => bandTurn c i ((i : ℝ) + loopPlace t + r * wu))
              (deriv (bandTurn c i) ((i : ℝ) + loopPlace t) * wu) 0 := by
            have h1 : HasDerivAt (fun r : ℝ => (i : ℝ) + loopPlace t + r * wu) wu 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).mul_const wu).const_add ((i : ℝ) + loopPlace t)
            exact ((contDiff_bandTurn i).differentiable (by simp) _).hasDerivAt.comp_of_eq 0 h1
              (by simp)
          refine ((ha.cos.mul ((hasDerivAt_id (0 : ℝ)).mul_const wa)).add
            (ha.sin.mul ((hasDerivAt_id (0 : ℝ)).mul_const wb))).congr_deriv ?_
          simp
      obtain ⟨m, hm⟩ := loopPhase_ascending hs
      have hθ : normalAngle c i t =
          ((turns c i * m : ℤ) : ℝ) * π + bandTurn c i (i + loopPlace t) := by
        rw [normalAngle, hm, bandTurn, add_sub_cancel_left]
        push_cast
        ring
      rw [hθ, hN, cos_add, sin_add, sin_int_mul_pi, mul_div_cancel_left₀ _ (by linarith)]
      linear_combination cos (((turns c i * m : ℤ) : ℝ) * π) * hd
  · obtain ⟨m, hm⟩ := loopPhase_int (t := t) (Or.inl hmid)
    rw [normalAngle, hm, show (turns c i : ℝ) * π * m = ((turns c i * m : ℤ) : ℝ) * π by
      push_cast; ring, sin_int_mul_pi, zero_mul, add_zero]
    have hg := levelGrad_normal hp (fun j _ hj => ?_) hw
    · set A := levelFactor h (pattern n (i + loopPlace t)) * loopX t
      set B := deriv (pattern n) (i + loopPlace t) / 2 * (2 - loopX t ^ 2)
      have hgrad : levelGrad n (loopPoint n i t) = sidePoint h (A, 0) B :=
        levelGrad_sidePoint n h (loopX t) _
      rw [hgrad, hwe, inner_sidePoint] at hg
      simp only [zero_mul, add_zero] at hg
      have hT : A * deriv loopX t + B * (sin t / 2) = 0 := by
        have h1 := ((contDiff_level n).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_loopPoint n i t)
        have h2 := h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun s => (loopPoint_mem_standard hi s).1))
        rw [← inner_levelGrad, hgrad, inner_sidePoint] at h2
        simpa using h2
      have hne : A ≠ 0 ∨ B ≠ 0 := by
        by_contra hc
        simp only [not_or, not_not] at hc
        obtain ⟨v, hv⟩ := exists_fderiv_level_ne_zero (loopPoint_mem_standard hi t).1
        obtain ⟨⟨a, b⟩, hve⟩ := exists_sidePoint h v
        rw [← inner_levelGrad, hgrad, hve, inner_sidePoint] at hv
        simp [hc.1, hc.2] at hv
      have key : sin t / 2 * wa - deriv loopX t * wu = 0 := by
        rcases hne with hA | hB
        · refine (mul_eq_zero.1 (?_ : A * _ = 0)).resolve_left hA
          linear_combination sin t / 2 * hg - wu * hT
        · refine (mul_eq_zero.1 (?_ : B * _ = 0)).resolve_left hB
          linear_combination wa * hT - deriv loopX t * hg
      rw [key, zero_div, mul_zero]
    · simp only [loopPoint, sidePoint_apply_two] at hj
      have h0 := loopPlace_mem t
      rcases Nat.lt_trichotomy j i with h' | rfl | h'
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
        linarith [hj.2, h0.1]
      · exact hmid ⟨by linarith [hj.1], by linarith [hj.2]⟩
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h'
        linarith [hj.1, h0.2]

theorem isNormalAlong_turnedField {i : ℕ} (hi : i < n) :
    IsTransferLinkingNumber.IsNormalAlong (surface n c) (loopPoint n i)
      (turnedField n c i 0 0) :=
  ⟨contDiff_turnedField i 0 contDiff_const contDiff_id,
    fun t => ⟨norm_turnedField_zero i t, fun _ hw => turnedField_normal hi t hw⟩⟩

/-! ### From the normal to the radii -/

/-- Short pushes of a loop in its plane miss it. -/
theorem eventually_loopPoint_ne_push (n i : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t u,
      loopPoint n i u ≠ loopPoint n i t + (ε * σ) • planeField n i s t := by
  have hVc : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => planeField n i z.1 z.2.2 :=
    contDiff_sidePoint _ (contDiff_field contDiff_fst (contDiff_snd.comp contDiff_snd)).1
      contDiff_const (contDiff_field contDiff_fst (contDiff_snd.comp contDiff_snd)).2
  let ν : ℝ → E3 := fun t => sidePoint (bandSide n i) (sin t / 2, 0) (-deriv loopX t)
  have hperp : ∀ t, inner ℝ (ν t) (deriv (loopPoint n i) t) = (0 : ℝ) := fun t => by
    rw [(hasDerivAt_loopPoint n i t).deriv, inner_sidePoint]
    ring
  have hd : ∀ t, deriv (loopPoint n i) t ≠ 0 := fun t e => by
    rw [(hasDerivAt_loopPoint n i t).deriv] at e
    have := congrArg (fun v => inner ℝ v v) e
    simp only [inner_sidePoint, inner_zero_left] at this
    nlinarith [velocity_ne_zero t]
  have hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t, (0 : ℝ) < inner ℝ (ν t) (planeField n i s t) := by
    intro s hs t
    simp only [ν, planeField, inner_sidePoint, fieldFst, fieldHeight]
    have hN := loopSpeed_pos t
    have h1 : sin t / 2 * (sin t / 2 / loopSpeed t) +
        -deriv loopX t * (-deriv loopX t / loopSpeed t) = loopSpeed t := by
      have hsq : (sin t / 2) ^ 2 + deriv loopX t ^ 2 = loopSpeed t ^ 2 :=
        (sq_sqrt (velocity_ne_zero t).le).symm
      field_simp
      linear_combination 4 * hsq
    have h2 := radial_pos t
    have e : sin t / 2 * ((1 - s) * (sin t / 2 / loopSpeed t) + s * loopX t) + 0 * 0 +
        -deriv loopX t * ((1 - s) * (-deriv loopX t / loopSpeed t) + s * (-cos t / 2)) =
        (1 - s) * loopSpeed t + s * (loopX t * (sin t / 2) + cos t / 2 * deriv loopX t) := by
      linear_combination (1 - s) * h1
    rw [e]
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · have := mul_nonneg (sub_nonneg.2 hs.2) hN.le
      have := mul_pos h h2
      linarith
  have hinj : ∀ s t, loopPoint n i s = loopPoint n i t → ∃ k : ℤ, s - t = k * (2 * π) :=
    fun s t => loopPoint_eq_iff.1
  filter_upwards [eventually_forall_ne_self_add_smul (contDiff_loopPoint n i)
      (periodic_loopPoint n i) hinj hd hperp (V := fun z => planeField n i z.1 z.2.2)
      hVc.continuous hpos (2 * π),
    eventually_forall_ne_self_add_smul (contDiff_loopPoint n i) (periodic_loopPoint n i) hinj hd
      (ν := fun t => -ν t) (fun t => by rw [inner_neg_left, hperp, neg_zero])
      (V := fun z => -planeField n i z.1 z.2.2) hVc.neg.continuous
      (fun s hs t => by simpa using hpos s hs t) (2 * π)] with ε h1 h2
  intro σ hσ s hs t u
  have hper : Function.Periodic (planeField n i s) (2 * π) := fun t => by
    simp only [planeField, fieldFst_periodic s t, fieldHeight_periodic s t]
  obtain ⟨t', ht', e1, e2⟩ := exists_mem_Icc_eq (periodic_loopPoint n i) hper t
  rw [← e1, ← e2]
  rcases hσ with rfl | rfl
  · rw [mul_one]
    exact h1 s hs t' ht' u
  · rw [mul_neg_one, neg_smul, ← smul_neg]
    exact h2 s hs t' ht' u

/-! ### The value -/

/-- The linear map that carries the standard torus to the model of a loop. -/
def torusMap (h : Bool) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        !₂[if h then x 0 / 8 else x 1 / 8, if h then -x 1 / 8 else x 0 / 8, -x 2 / 8]
      map_add' := fun x y => by ext i; cases h <;> fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; cases h <;> fin_cases i <;> simp <;> ring }

theorem torusMap_apply (h : Bool) (x : E3) : torusMap h x =
    !₂[if h then x 0 / 8 else x 1 / 8, if h then -x 1 / 8 else x 0 / 8, -x 2 / 8] := rfl

theorem det_torusMap (h : Bool) : 0 < (torusMap h).det := by
  show 0 < LinearMap.det (torusMap h : E3 →ₗ[ℝ] E3)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  cases h <;> simp [LinearMap.toMatrix_apply, torusMap_apply] <;> norm_num

/-- A point of a triple of coordinates. -/
def ofTriple (v : ℝ × ℝ × ℝ) : E3 := !₂[v.1, v.2.1, v.2.2]

theorem coords3_ofTriple (v : ℝ × ℝ × ℝ) : coords3 (ofTriple v) = v := by
  simp [coords3_apply, ofTriple]

theorem contDiff_ofTriple : ContDiff ℝ ∞ ofTriple := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [ofTriple] <;> fun_prop

theorem linkingIntegral_model (h : Bool) (k : ℤ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    linkingIntegral (fun s => sidePoint h (sin s / 2, 0) (-(cos s / 2)))
      (fun t => sidePoint h (sin (2 * t) / 2 * (1 + ε * cos (k * t)), ε / 2 * sin (k * t))
        (-(cos (2 * t) / 2 * (1 + ε * cos (k * t))))) = 4 * π * k := by
  set C : ℝ → E3 := fun u => ofTriple (GaussLinking.torusPoint 0 0 u)
  set S : ℝ → E3 := fun t =>
    ofTriple (GaussLinking.torusPoint (4 * ε) ((k : ℝ) * t) (((2 : ℤ) : ℝ) * t))
  have hC : ContDiff ℝ ∞ C := contDiff_ofTriple.comp GaussLinking.contDiff_torusPoint_core
  have hS : ContDiff ℝ ∞ S :=
    contDiff_ofTriple.comp (GaussLinking.contDiff_torusPoint_slope_curve _ _ _)
  have hne : ∀ s t, S s ≠ C t := fun s t e => by
    have := congrArg coords3 e
    simp only [C, S, coords3_ofTriple] at this
    exact GaussLinking.torusPoint_ne le_rfl (by linarith) (by linarith) _ _ _ _ this
  have hLI : linkingIntegral C S = 4 * π * k := by
    rw [← linkingIntegral_symm (hS.of_le ENat.LEInfty.out) (hC.of_le ENat.LEInfty.out) hne]
    unfold linkingIntegral
    simp only [C, S, coords3_ofTriple]
    exact GaussLinking.gaussLinking_torusPoint_slope_core k 2 (by linarith) (by linarith)
  rw [← hLI, ← linkingIntegral_comp_linearMap_of_det_pos (det_torusMap h)
    (hC.of_le ENat.LEInfty.out) (hS.of_le ENat.LEInfty.out)
    (fun u => congrArg ofTriple (GaussLinking.torusPoint_core_periodic u))
    (fun t => congrArg ofTriple (GaussLinking.torusPoint_slope_periodic _ _ _ t))
    fun s t e => hne t s e.symm]
  congr 1 <;> funext s <;> ext j <;> cases h <;> fin_cases j <;>
    simp [torusMap_apply, C, S, ofTriple, GaussLinking.torusPoint, sidePoint, bandCoord] <;> ring

/-- A short push along the turned normal links the loop as often as the band makes half turns. -/
theorem curveLinkingNumber_turnedPush (n : ℕ) (c : Fin n → ℤ) (i : ℕ) (δ : ℝ) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1) (hpush : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ t u, loopPoint n i u ≠ loopPoint n i t + (ε * σ) • planeField n i s t) :
    curveLinkingNumber (loopPoint n i)
      (fun t => loopPoint n i (2 * t) + ε • turnedField n c i δ 0 (2 * t)) = turns c i := by
  set h := bandSide n i
  set k := turns c i
  have hst : ∀ u : ℝ, smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hτ : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * p.2 := contDiff_const.mul contDiff_snd
  have hper2 : ∀ {α : Type} {f : ℝ → α}, Function.Periodic f (2 * π) →
      ∀ t, f (2 * (t + 2 * π)) = f (2 * t) := fun {α f} hf t => by
    rw [mul_add, two_mul (2 * π), ← add_assoc, hf, hf]
  -- to the radii
  have key₁ := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ => loopPoint n i)
    (g₂ := fun u t =>
      loopPoint n i (2 * t) + ε • turnedField n c i δ (smoothTransition u) (2 * t))
    (((contDiff_loopPoint n i).comp contDiff_snd).of_le ENat.LEInfty.out)
    ((((contDiff_loopPoint n i).comp hτ).add
      ((contDiff_turnedField i δ hs hτ).const_smul ε)).of_le ENat.LEInfty.out)
    (fun _ => periodic_loopPoint n i)
    (fun u t => by
      simp only [hper2 (periodic_loopPoint n i) t, turnedField_double_periodic i δ _ t])
    (fun u v t e => by
      have e2 : ε * (sin (normalAngle c i (2 * t) + δ) * (1 - smoothTransition u / 2)) = 0 := by
        have := congrArg (sideSnd h) e
        rw [turnedField, loopPoint_line] at this
        simpa [loopPoint, h] using this.symm
      have hsin : sin (normalAngle c i (2 * t) + δ) = 0 := by
        rcases mul_eq_zero.1 e2 with e3 | e3
        · exact absurd e3 h0.ne'
        · exact (mul_eq_zero.1 e3).resolve_right (by linarith [(hst u).2])
      have hcos := sq_eq_one_iff.1 (show cos (normalAngle c i (2 * t) + δ) ^ 2 = 1 by
        rw [cos_sq', hsin]; ring)
      refine hpush _ hcos _ (hst u) (2 * t) v (e.trans ?_)
      rw [turnedField, planeField, loopPoint_line, loopPoint_line, hsin]
      congr 1
      · simp [mul_assoc]
      · ring) 0 1
  simp only [smoothTransition.zero, smoothTransition.one] at key₁
  -- to a circle and a slope curve
  set ψ : ℝ × ℝ → ℝ := fun p => (1 - smoothTransition p.1) * (normalAngle c i (2 * p.2) + δ) +
    smoothTransition p.1 * (k * p.2) with hψ
  have hψc : ContDiff ℝ ∞ ψ :=
    ((contDiff_const.sub hs).mul
      (((contDiff_normalAngle i).comp hτ).add contDiff_const)).add
      (hs.mul (contDiff_const.mul contDiff_snd))
  have hψp : ∀ u t, ψ (u, t + 2 * π) = ψ (u, t) + k * (2 * π) := fun u t => by
    simp only [hψ, mul_add, two_mul (2 * π), ← add_assoc, normalAngle_add_two_pi]
    ring
  have hX : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p => roundedX (smoothTransition p.1) (f p) := fun {f} hf =>
    ((contDiff_const.sub hs).mul (contDiff_loopX.comp hf)).add
      (hs.mul ((contDiff_sin.comp hf).div_const 2))
  have hH : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p =>
      (1 - smoothTransition p.1) * ((i : ℝ) + 1 / 2) - f p := fun {f} hf =>
    ((contDiff_const.sub hs).mul contDiff_const).sub hf
  have hl : ContDiff ℝ ∞ fun p => 1 + ε * cos (ψ p) :=
    contDiff_const.add (contDiff_const.mul (contDiff_cos.comp hψc))
  have key₂ := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u v => sidePoint h (roundedX (smoothTransition u) v, 0)
      ((1 - smoothTransition u) * ((i : ℝ) + 1 / 2) - cos v / 2))
    (g₂ := fun u t => sidePoint h
      (roundedX (smoothTransition u) (2 * t) * (1 + ε * cos (ψ (u, t))), ε / 2 * sin (ψ (u, t)))
      ((1 - smoothTransition u) * ((i : ℝ) + 1 / 2) -
        cos (2 * t) / 2 * (1 + ε * cos (ψ (u, t)))))
    ((contDiff_sidePoint h (hX contDiff_snd) contDiff_const
      (hH ((contDiff_cos.comp contDiff_snd).div_const 2))).of_le ENat.LEInfty.out)
    ((contDiff_sidePoint h ((hX hτ).mul hl)
      (contDiff_const.mul (contDiff_sin.comp hψc))
      (hH (((contDiff_cos.comp hτ).div_const 2).mul hl))).of_le ENat.LEInfty.out)
    (fun u v => by simp [roundedX, periodic_loopX v])
    (fun u t => by
      simp only [hψp, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, roundedX,
        hper2 periodic_loopX t, hper2 sin_periodic t, hper2 cos_periodic t])
    (fun u v t e => by
      obtain ⟨eq, eu⟩ := sidePoint_inj e
      simp only [Prod.mk.injEq] at eq
      obtain ⟨ea, eb⟩ := eq
      have hsin : sin (ψ (u, t)) = 0 :=
        (mul_eq_zero.1 eb.symm).resolve_left (by positivity)
      have hcos := sq_eq_one_iff.1 (show cos (ψ (u, t)) ^ 2 = 1 by rw [cos_sq', hsin]; ring)
      have hc1 := neg_one_le_cos (ψ (u, t))
      have hl1 := eq_one_of_ray (hst u) (s := v) (t := 2 * t)
        (l := 1 + ε * cos (ψ (u, t))) (by nlinarith) (by linarith) (by linarith)
      rcases hcos with e' | e' <;> rw [e'] at hl1 <;> linarith) 0 1
  simp only [smoothTransition.zero, smoothTransition.one, hψ, roundedX, sub_zero, one_mul,
    zero_mul, add_zero, sub_self, zero_add, zero_sub] at key₂
  have e₁ : (fun v => sidePoint h (loopX v, 0) ((i : ℝ) + 1 / 2 - cos v / 2)) = loopPoint n i := by
    funext v
    rw [loopPoint, loopPlace]
    congr 1
    ring
  have e₂ : (fun t => sidePoint h (loopX (2 * t) * (1 + ε * cos (normalAngle c i (2 * t) + δ)),
      ε / 2 * sin (normalAngle c i (2 * t) + δ))
      ((i : ℝ) + 1 / 2 - cos (2 * t) / 2 * (1 + ε * cos (normalAngle c i (2 * t) + δ)))) =
      fun t => loopPoint n i (2 * t) + ε • turnedField n c i δ 1 (2 * t) := by
    funext t
    rw [turnedField, loopPoint_line]
    simp only [fieldFst, fieldHeight, sub_self, zero_mul, zero_add, one_mul, loopPlace]
    congr 1
    · ext <;> simp <;> ring
    · ring
  rw [e₁, e₂] at key₂
  rw [curveLinkingNumber, key₁, key₂, linkingIntegral_model h k h0 h1]
  have : 4 * π * (k : ℝ) / (4 * π) = (k : ℝ) := by field_simp
  rw [this, round_intCast]

theorem isTransferLinkingNumber_coreLoop_self {i : ℕ} (hi : i < n) :
    IsTransferLinkingNumber (surface n c) (loopPoint n i) (loopPoint n i) (turns c i) := by
  refine ⟨turnedField n c i 0 0, isNormalAlong_turnedField hi, ?_⟩
  filter_upwards [eventually_loopPoint_ne_push n i,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hpush hε
  have h1 := curveLinkingNumber_turnedPush n c i 0 hε.1 hε.2 hpush
  have h2 := curveLinkingNumber_turnedPush n c i π hε.1 hε.2 hpush
  have e : (fun t => loopPoint n i (2 * t) + ε • turnedField n c i π 0 (2 * t)) =
      fun t => loopPoint n i (2 * t) - ε • turnedField n c i 0 0 (2 * t) := by
    funext t
    simp only [turnedField, cos_add_pi, sin_add_pi, add_zero, loopPoint_line, sub_eq_add_neg,
      ← neg_smul]
    congr 1
    · ext <;> simp
    · ring
  rw [e] at h2
  rw [h1, h2]
  ring

/-- **A loop against itself.** -/
theorem transfer_coreLoop_self {i : ℕ} (hi : i < n) {m : ℤ}
    (hm : IsTransferLinkingNumber (surface n c) (loopPoint n i) (loopPoint n i) m) :
    m = turns c i :=
  IsTransferLinkingNumber.unique (fun _ hp => isSurfaceAt_surface hp)
    (fun _ hp => isSurfaceWithEdgeAt_surface hp) (fun t => (loopPoint_mem_surface hi t).1)
    (isTransferLinkingNumber_coreLoop_self hi) hm

end Knot.SliceRibbon.Lisca.Chessboard
