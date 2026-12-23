/-
Lemmas only: the crossing relation for two strands in a cube.
-/
import Canon.Lemmas.BareCurves.StrandMoves
import Canon.Lemmas.Tangle.FramingClass

/-!
# The crossing relation for two strands in a cube

Two strands along the first axis of a cube are moved to a standard form. Their pictures in a smaller
cube are the two crossings and the oriented smoothing, if they turn round each other by half a turn
more, half a turn less, and not at all.

## Main definitions

* `BareCurves.crossingCube`: the smaller cube.
* `BareCurves.crossPath`, `BareCurves.smoothPath`: the strands of the standard pictures, seen along
  the first axis.

## Main results

* `BareCurves.IsSkeinValue.sub_eq_of_twoStrands`: **the crossing relation** for two strands.

This file contains definitions for lemmas only.
-/

open Function Homfly Set Skein Topology
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {part : R3 → ι} {a : ι → Rˣ} {z : R} {Φ : ClosedLink F → V} {φ : R3 → R3}

/-! ### A smaller cube -/

section SmallCube

variable {A : R3 →L[ℝ] R3} {P P' Q : Set (R3 × R3 × R3)} {T T' : FramedCurves}

/-- The picture in a smaller cube. -/
theorem showsPicture_comp (hφ : Differentiable ℝ φ) (hi : InjOn φ standardBall) (hA : Injective A)
    (hb : A '' standardBall ⊆ standardBall) (hT : ShowsPicture φ P T)
    (hPQ : P ∩ Prod.fst ⁻¹' (A '' standardBall) =
      pushPoints A '' Q ∩ Prod.fst ⁻¹' (A '' standardBall)) :
    ShowsPicture (fun p => φ (A p)) Q T := by
  have hpush : ∀ q, pushPoints (fun p => φ (A p)) q = pushPoints φ (pushPoints A q) := fun q =>
    pushPoints_comp (hφ _) A.differentiableAt
  refine Subset.antisymm ?_ ?_
  · rintro q ⟨hq, x, hx, hxq⟩
    have h : q ∈ T.points ∩ Prod.fst ⁻¹' (φ '' standardBall) := ⟨hq, A x, hb ⟨x, hx, rfl⟩, hxq⟩
    rw [show T.points ∩ _ = _ from hT] at h
    obtain ⟨p, ⟨hp, hpb⟩, rfl⟩ := h
    have e : A x = p.1 := hi (hb ⟨x, hx, rfl⟩) hpb hxq
    have h' : p ∈ P ∩ Prod.fst ⁻¹' (A '' standardBall) := ⟨hp, x, hx, e⟩
    rw [hPQ] at h'
    obtain ⟨⟨q', hq', rfl⟩, -⟩ := h'
    obtain rfl : x = q'.1 := hA e
    exact ⟨q', ⟨hq', hx⟩, hpush q'⟩
  · rintro _ ⟨q, ⟨hq, hqb⟩, rfl⟩
    have h' : pushPoints A q ∈ pushPoints A '' Q ∩ Prod.fst ⁻¹' (A '' standardBall) :=
      ⟨⟨q, hq, rfl⟩, q.1, hqb, rfl⟩
    rw [← hPQ] at h'
    have h : pushPoints φ (pushPoints A q) ∈ T.points ∩ Prod.fst ⁻¹' (φ '' standardBall) := by
      rw [show T.points ∩ _ = _ from hT]
      exact ⟨_, ⟨h'.1, hb h'.2⟩, rfl⟩
    refine ⟨?_, q.1, hqb, rfl⟩
    rw [← hpush] at h
    exact h.1

/-- Off the smaller cube the points of one link belong to the other. -/
theorem sdiff_subset_of_showsPicture (hT : ShowsPicture φ P T) (hT' : ShowsPicture φ P' T')
    (ha : AgreeOff φ T T')
    (hP : ∀ q ∈ P, q.1 ∈ standardBall → q.1 ∉ A '' standardBall → q ∈ P') :
    T.points \ Prod.fst ⁻¹' ((fun p => φ (A p)) '' standardBall) ⊆ T'.points := by
  rintro q ⟨hq, hqA⟩
  by_cases h : q.1 ∈ φ '' standardBall
  · have h' : q ∈ T.points ∩ Prod.fst ⁻¹' (φ '' standardBall) := ⟨hq, h⟩
    rw [show T.points ∩ _ = _ from hT] at h'
    obtain ⟨p, ⟨hp, hpb⟩, rfl⟩ := h'
    have h2 := hP p hp hpb fun ⟨x, hx, e⟩ => hqA ⟨x, hx, congrArg φ e⟩
    have h3 : pushPoints φ p ∈ T'.points ∩ Prod.fst ⁻¹' (φ '' standardBall) := by
      rw [show T'.points ∩ _ = _ from hT']
      exact ⟨p, ⟨h2, hpb⟩, rfl⟩
    exact h3.1
  · have h' : q ∈ T.points \ Prod.fst ⁻¹' (φ '' standardBall) := ⟨hq, h⟩
    rw [show T.points \ _ = _ from ha] at h'
    exact h'.1

/-- Links that agree off the cube, and off the smaller cube in it. -/
theorem agreeOff_comp (hT : ShowsPicture φ P T) (hT' : ShowsPicture φ P' T') (ha : AgreeOff φ T T')
    (hP : ∀ q ∈ P, q.1 ∈ standardBall → q.1 ∉ A '' standardBall → q ∈ P')
    (hP' : ∀ q ∈ P', q.1 ∈ standardBall → q.1 ∉ A '' standardBall → q ∈ P) :
    AgreeOff (fun p => φ (A p)) T T' :=
  Subset.antisymm (fun _ hq => ⟨sdiff_subset_of_showsPicture hT hT' ha hP hq, hq.2⟩)
    fun _ hq => ⟨sdiff_subset_of_showsPicture hT' hT ha.symm hP' hq, hq.2⟩

end SmallCube

/-- The linear map of the cube into itself that puts the strands of the standard crossing along the
first axis. -/
def crossingCube : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[(p 0 + p 1) / 6, (p 1 - p 0) / 12, p 2 / 12]
      map_add' := fun p q => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun a p => by ext k; fin_cases k <;> simp <;> ring }

theorem crossingCube_apply (p : R3) :
    crossingCube p = !₂[(p 0 + p 1) / 6, (p 1 - p 0) / 12, p 2 / 12] :=
  rfl

/-- The map of the smaller cube is injective. -/
theorem injective_crossingCube : Injective crossingCube := fun p q h => by
  have e0 := congrArg (fun p : R3 => p 0) h
  have e1 := congrArg (fun p : R3 => p 1) h
  have e2 := congrArg (fun p : R3 => p 2) h
  simp [crossingCube_apply] at e0 e1 e2
  ext k
  fin_cases k
  · show p 0 = q 0
    linarith
  · show p 1 = q 1
    linarith
  · exact e2

/-- The smaller cube lies near the middle. -/
theorem abs_le_one_of_mem_crossingCube {p : R3} (h : p ∈ crossingCube '' standardBall) :
    |p 0| ≤ 1 := by
  obtain ⟨q, hq, rfl⟩ := h
  have h0 := abs_le.1 (hq 0)
  have h1 := abs_le.1 (hq 1)
  rw [crossingCube_apply, abs_le]
  constructor <;> simp <;> linarith

/-- Points of the smaller cube. -/
theorem mem_crossingCube {θ : ℝ} {w : ℂ} (h : |θ| + 2 * |w.re| ≤ 1) (h' : |w.im| ≤ 1 / 4) :
    across θ w ∈ crossingCube '' standardBall := by
  refine ⟨!₂[3 * θ - 6 * w.re, 3 * θ + 6 * w.re, 12 * w.im], fun k => ?_, ?_⟩
  · have h1 := abs_le.1 h'
    have h2 := le_abs_self θ
    have h3 := neg_abs_le θ
    have h4 := le_abs_self w.re
    have h5 := neg_abs_le w.re
    rw [abs_le]
    fin_cases k <;> simp <;> constructor <;> linarith
  · ext k
    fin_cases k <;> simp [crossingCube_apply, across] <;> ring

/-- The smaller cube lies in the cube. -/
theorem image_crossingCube_subset : crossingCube '' standardBall ⊆ standardBall := by
  rintro _ ⟨q, hq, rfl⟩ k
  have h0 := abs_le.1 (hq 0)
  have h1 := abs_le.1 (hq 1)
  have h2 := abs_le.1 (hq 2)
  rw [crossingCube_apply, abs_le]
  fin_cases k <;> simp <;> constructor <;> linarith

/-- The smaller cube is an oriented cube. -/
theorem isChartIn_comp_crossingCube {U : Set R3} (hφ : IsChartIn U φ) :
    IsChartIn U fun p => φ (crossingCube p) := by
  refine ⟨hφ.1.comp_euclidean ⟨crossingCube.contDiff.contMDiff, fun x => ?_,
    injective_crossingCube.injOn⟩ image_crossingCube_subset, ?_⟩
  · rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, crossingCube.fderiv,
      Module.Basis.det_apply]
    simp [Matrix.det_fin_three, Module.Basis.toMatrix_apply, crossingCube_apply]
    norm_num
  · rw [show (fun p => φ (crossingCube p)) = φ ∘ crossingCube from rfl, image_comp]
    exact (image_mono image_crossingCube_subset).trans hφ.2

/-- The strand along the first axis at the point `w θ` across it. -/
def strand (w : ℝ → ℂ) : Set (R3 × R3 × R3) :=
  framedPointsOn (fun θ => across θ (w θ)) (fun _ => vertical) univ

/-- The image of a strand in the coordinates along the first axis. -/
theorem image_crossingCube_framedPointsOn {c : ℝ → R3} {w : ℝ → ℂ} (hc : Differentiable ℝ c)
    (h : ∀ t, crossingCube (c t) = across (6⁻¹ * t) (w (6⁻¹ * t))) :
    pushPoints crossingCube '' framedPointsOn c (fun _ => vertical) univ = strand w := by
  rw [AnnulusLoop.image_pushPoints_framedPointsOn hc fun t _ => crossingCube.differentiableAt,
    show crossingCube ∘ c = _ from funext h, strand,
    ← AnnulusLoop.framedPointsOn_comp_mul (fun θ => across θ (w θ)) (fun _ => vertical)
      (show (0 : ℝ) < 6⁻¹ by norm_num)]
  have hv : crossingCube vertical = (12⁻¹ : ℝ) • vertical := by
    ext k
    fin_cases k <;> simp [crossingCube_apply, vertical]
  simp only [crossingCube.fderiv, hv]
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨t, ht, a, e * 12⁻¹, b, ha, by positivity, by rw [smul_smul]⟩
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨t, ht, a, e * 12, b, ha, by positivity, by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (by norm_num), mul_one]⟩

/-- Two strands are one and the other. -/
theorem twoStrands_eq (s : Fin 2 → ℝ → ℂ) : twoStrands s = strand (s 0) ∪ strand (s 1) := by
  ext q
  simp [twoStrands, strand, across, Fin.exists_fin_two]

/-- The upper strand of the standard positive crossing, seen along the first axis. -/
def crossPath (θ : ℝ) : ℂ :=
  ⟨-θ / 2, hill (6 * θ) / 12⟩

/-- A strand of the standard smoothing, seen along the first axis. -/
def smoothPath (θ : ℝ) : ℂ :=
  ⟨smoothAbs (6 * θ) / 12, 0⟩

theorem differentiable_overArc : Differentiable ℝ Knot.overArc := by
  refine differentiable_euclidean.2 fun k => ?_
  have h := contDiff_hill.differentiable (by simp)
  fin_cases k
  exacts [differentiable_id, differentiable_const _, h]

theorem differentiable_underArc : Differentiable ℝ Knot.underArc := by
  refine differentiable_euclidean.2 fun k => ?_
  have h := contDiff_hill.differentiable (by simp)
  fin_cases k
  exacts [differentiable_const _, differentiable_id, h.neg]

theorem differentiable_smoothingArc (σ : ℝ) : Differentiable ℝ (Homfly.smoothingArc σ) := by
  refine differentiable_euclidean.2 fun k => ?_
  have h := contDiff_smoothAbs.differentiable (by simp)
  fin_cases k
  exacts [(differentiable_id.sub (h.const_mul σ)).div_const 2,
    (differentiable_id.add (h.const_mul σ)).div_const 2, differentiable_const _]

/-- The positive crossing in the smaller cube. -/
theorem image_positiveCrossing : pushPoints crossingCube '' positiveCrossing =
    twoStrands (strandPair 0 crossPath) := by
  rw [positiveCrossing, image_union, twoStrands_eq]
  refine congrArg₂ _ (image_crossingCube_framedPointsOn differentiable_overArc fun t => ?_)
    (image_crossingCube_framedPointsOn differentiable_underArc fun t => ?_) <;> ext k <;>
    fin_cases k <;>
    simp [crossingCube_apply, across, strandPair, crossPath, Knot.overArc, Knot.underArc] <;> ring

/-- The negative crossing in the smaller cube. -/
theorem image_negativeCrossing : pushPoints crossingCube '' negativeCrossing =
    twoStrands (strandPair 0 fun θ => starRingEnd ℂ (crossPath θ)) := by
  rw [negativeCrossing, image_union, twoStrands_eq]
  refine congrArg₂ _ (image_crossingCube_framedPointsOn
      (Knot.mirrorMap.differentiable.comp differentiable_overArc) fun t => ?_)
    (image_crossingCube_framedPointsOn
      (Knot.mirrorMap.differentiable.comp differentiable_underArc) fun t => ?_) <;> ext k <;>
    fin_cases k <;>
    simp [crossingCube_apply, across, strandPair, crossPath, Knot.mirrorMap_apply, Knot.overArc,
      Knot.underArc] <;> ring

/-- The smoothing in the smaller cube. -/
theorem image_orientedSmoothing : pushPoints crossingCube '' orientedSmoothing =
    twoStrands (strandPair 0 smoothPath) := by
  rw [orientedSmoothing, image_union, twoStrands_eq]
  refine congrArg₂ _ (image_crossingCube_framedPointsOn (differentiable_smoothingArc 1)
      fun t => ?_) (image_crossingCube_framedPointsOn (differentiable_smoothingArc (-1))
      fun t => ?_) <;> ext k <;> fin_cases k <;>
    simp [crossingCube_apply, across, strandPair, smoothPath, Homfly.smoothingArc] <;> ring

/-! ### The two strands of a crossing -/

/-- The product of two numbers with given angles. -/
theorem mul_eq_norm_mul_exp {v w : ℂ} {x y : ℝ} (hv : v = ‖v‖ * Complex.exp (x * Complex.I))
    (hw : w = ‖w‖ * Complex.exp (y * Complex.I)) :
    v * w = ‖v * w‖ * Complex.exp ((x + y : ℝ) * Complex.I) := by
  conv_lhs => rw [hv, hw]
  push_cast
  rw [norm_mul, add_mul, Complex.exp_add]
  push_cast
  ring

theorem smoothPath_ne_zero (θ : ℝ) : smoothPath θ ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp [smoothPath, (smoothAbs_pos (6 * θ)).ne'] at this

/-- The factor between a strand of the smoothing and one of the crossing. -/
def crossFactor (θ : ℝ) : ℂ :=
  crossPath θ / smoothPath θ

theorem contDiff_crossPath : ContDiff ℝ ∞ crossPath := by
  have h : crossPath = fun θ => ((-θ / 2 : ℝ) : ℂ) + ((hill (6 * θ) / 12 : ℝ) : ℂ) * Complex.I :=
    funext fun θ => Complex.mk_eq_add_mul_I _ _
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_id.neg.div_const 2)).add
    ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_hill.comp (contDiff_const.mul contDiff_id)).div_const 12)).mul contDiff_const)

theorem contDiff_smoothPath : ContDiff ℝ ∞ smoothPath :=
  Complex.ofRealCLM.contDiff.comp
    ((contDiff_smoothAbs.comp (contDiff_const.mul contDiff_id)).div_const 12)

theorem contDiff_crossFactor : ContDiff ℝ ∞ crossFactor :=
  contDiff_crossPath.mul (contDiff_smoothPath.inv smoothPath_ne_zero)

/-- Before the crossing the strands are the same. -/
theorem crossFactor_of_le {θ : ℝ} (h : θ ≤ -(1 / 4)) : crossFactor θ = 1 := by
  have h1 : |6 * θ| = -(6 * θ) := abs_of_nonpos (by linarith)
  rw [crossFactor, div_eq_one_iff_eq (smoothPath_ne_zero θ), crossPath, smoothPath,
    hill_of_one_le (by rw [h1]; linarith), smoothAbs_eq_abs_of_le (by rw [h1]; linarith), h1]
  congr 1 <;> ring

/-- Behind the crossing the strands are exchanged. -/
theorem crossFactor_of_ge {θ : ℝ} (h : 1 / 4 ≤ θ) : crossFactor θ = -1 := by
  have h1 : |6 * θ| = 6 * θ := abs_of_nonneg (by linarith)
  rw [crossFactor, div_eq_iff (smoothPath_ne_zero θ), crossPath, smoothPath,
    hill_of_one_le (by rw [h1]; linarith), smoothAbs_eq_abs_of_le (by rw [h1]; linarith), h1]
  apply Complex.ext <;> simp
  ring

theorem norm_crossFactor_le (θ : ℝ) : ‖crossFactor θ‖ ≤ 1 := by
  rw [crossFactor, norm_div, div_le_one (norm_pos_iff.2 (smoothPath_ne_zero θ))]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, crossPath, smoothPath]
  have h1 := smoothAbs_mul_self (6 * θ)
  have h2 : hill (6 * θ) ≤ Real.smoothTransition (2 - 6 * θ * (6 * θ)) :=
    Real.smoothTransition.monotone (by linarith)
  have h3 := hill_nonneg (6 * θ)
  have h4 := hill_le_one (6 * θ)
  have h5 : hill (6 * θ) * hill (6 * θ) ≤ hill (6 * θ) := mul_le_of_le_one_left h3 h4
  simp only
  nlinarith

/-- The strands of the positive crossing turn by half a turn more than those of the smoothing. -/
theorem exists_angle_crossFactor : ∃ b : ℝ → ℝ, Continuous b ∧ b (-3) = 0 ∧ b 3 = Real.pi ∧
    ∀ θ, crossFactor θ ≠ 0 ∧
      crossFactor θ = ‖crossFactor θ‖ * Complex.exp (b θ * Complex.I) := by
  let q : ℝ → ℂ := fun θ => ⟨hill (6 * θ), 6 * θ⟩
  have hq : Continuous q := by
    have h : q = fun θ => ((hill (6 * θ) : ℝ) : ℂ) + ((6 * θ : ℝ) : ℂ) * Complex.I :=
      funext fun θ => Complex.mk_eq_add_mul_I _ _
    rw [h]
    have := contDiff_hill.continuous
    fun_prop
  have hs : ∀ θ, q θ ∈ Complex.slitPlane := fun θ => by
    rw [Complex.mem_slitPlane_iff]
    by_cases h : θ = 0
    · left
      simp [q, h, hill_zero]
    · right
      simpa [q] using h
  have hf : ∀ θ, crossFactor θ = Complex.I * q θ * ((smoothAbs (6 * θ))⁻¹ : ℝ) := fun θ => by
    have h := (smoothAbs_pos (6 * θ)).ne'
    rw [crossFactor, div_eq_iff (smoothPath_ne_zero θ)]
    simp only [crossPath, smoothPath, q]
    generalize smoothAbs (6 * θ) = m at h ⊢
    apply Complex.ext
    · simp
      field_simp
      ring
    · simp
      field_simp
  refine ⟨fun θ => Real.pi / 2 + (q θ).arg + 0, ?_, ?_, ?_, fun θ => ⟨?_, ?_⟩⟩
  · exact (continuous_const.add (continuous_iff_continuousAt.2 fun θ =>
      (Complex.continuousAt_arg (hs θ)).comp hq.continuousAt)).add continuous_const
  · have h : (q (-3)).arg = -(Real.pi / 2) := by
      rw [Complex.arg_eq_neg_pi_div_two_iff]
      exact ⟨hill_of_one_le (by norm_num), by norm_num [q]⟩
    simp only [h]
    ring
  · have h : (q 3).arg = Real.pi / 2 := by
      rw [Complex.arg_eq_pi_div_two_iff]
      exact ⟨hill_of_one_le (by norm_num), by norm_num [q]⟩
    simp only [h]
    ring
  · rw [hf]
    have h := (smoothAbs_pos (6 * θ)).ne'
    simpa [h] using Complex.slitPlane_ne_zero (hs θ)
  · rw [hf]
    refine mul_eq_norm_mul_exp (mul_eq_norm_mul_exp ?_ ?_) ?_
    · simp [Complex.exp_pi_div_two_mul_I]
    · exact (Complex.norm_mul_exp_arg_mul_I _).symm
    · rw [Complex.norm_of_nonneg (inv_nonneg.2 (smoothAbs_pos _).le)]
      simp

/-- The standard form of two strands near the middle of the cube. -/
theorem exists_standardPair {s : Fin 2 → ℝ → ℂ} (hs : ∀ r, ContDiff ℝ ∞ (s r))
    (hs1 : ∀ r, ∀ θ ∈ Icc (-3 : ℝ) 3, ‖s r θ‖ ≤ 1) {α : ℝ} (hα : TurnBy s α) :
    ∃ (M E : ℝ → ℂ) (ϑ : ℝ → ℝ), ContDiff ℝ ∞ M ∧ ContDiff ℝ ∞ E ∧ Continuous ϑ ∧
      ϑ 3 = ϑ (-3) + α ∧ (∀ θ ∈ Icc (-3 : ℝ) 3, ‖M θ‖ ≤ 1 ∧ ‖E θ‖ ≤ 1 ∧ E θ ≠ 0 ∧
        E θ = ‖E θ‖ * Complex.exp (ϑ θ * Complex.I)) ∧
      (∀ r θ, 2 ≤ |θ| → s r θ = strandPair M E r θ) ∧
      ∀ θ, |θ| ≤ 3 / 2 → M θ = 0 ∧ E θ = smoothPath θ := by
  obtain ⟨ϑ, hϑ, hϑα, hd0⟩ := hα.half
  let m : ℝ → ℂ := fun θ => (s 0 θ + s 1 θ) / 2
  let d : ℝ → ℂ := fun θ => (s 0 θ - s 1 θ) / 2
  have hm : ContDiff ℝ ∞ m := ((hs 0).add (hs 1)).div_const 2
  have hd : ContDiff ℝ ∞ d := ((hs 0).sub (hs 1)).div_const 2
  obtain ⟨Λ, hΛ, hdΛ⟩ : ∃ Λ : ℝ → ℂ, ContDiff ℝ ∞ Λ ∧ ∀ θ, |θ| ≤ 2 → Complex.exp (Λ θ) = d θ := by
    obtain ⟨ρ, hρ, hρ1, hρ2⟩ := TangleB.Curve.exists_contDiff_clamp (δ := 1 / 4) (by norm_num)
    let β : ℝ → ℝ := fun θ => -2 + 4 * ρ ((θ + 2) / 4)
    have hβ : ContDiff ℝ ∞ β := contDiff_const.add (contDiff_const.mul
      (hρ.comp ((contDiff_id.add contDiff_const).div_const 4)))
    have hβ3 : ∀ θ, β θ ∈ Icc (-3 : ℝ) 3 := fun θ => by
      have := hρ2 ((θ + 2) / 4)
      constructor <;> simp only [β] <;> linarith [this.1, this.2]
    obtain ⟨L, hL, -, hdL⟩ := TangleB.Curve.exists_contDiff_log (hd.comp hβ) fun t =>
      (hd0 _ (hβ3 t)).1
    refine ⟨fun θ => Complex.log (d (β 0)) + L θ, contDiff_const.add hL, fun θ hθ => ?_⟩
    have h : β θ = θ := by
      have := abs_le.1 hθ
      simp only [β]
      rw [hρ1 _ ⟨by linarith, by linarith⟩]
      ring
    rw [Complex.exp_add, Complex.exp_log (hd0 _ (hβ3 0)).1]
    exact (hdL θ).symm.trans (by simp [h])
  let κ : ℝ → ℝ := fun θ => Real.smoothTransition ((4 - θ ^ 2) / (7 / 4))
  have hκ : ContDiff ℝ ∞ κ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hκ0 : ∀ θ, 2 ≤ |θ| → κ θ = 0 := fun θ h => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs θ]) (by norm_num))
  have hκ1 : ∀ θ, |θ| ≤ 3 / 2 → κ θ = 1 := fun θ h => Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [sq_abs θ, abs_nonneg θ])
  have hκu : ∀ θ, κ θ ∈ Icc (0 : ℝ) 1 := fun θ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hpos : ∀ θ, 0 < smoothAbs (6 * θ) / 12 := fun θ => div_pos (smoothAbs_pos _) (by norm_num)
  let w : ℝ → ℂ := fun θ => κ θ • ((Real.log (smoothAbs (6 * θ) / 12) : ℂ) - Λ θ)
  have hw : ContDiff ℝ ∞ w := hκ.smul ((Complex.ofRealCLM.contDiff.comp
    (((contDiff_smoothAbs.comp (contDiff_const.mul contDiff_id)).div_const 12).log
      fun θ => (hpos θ).ne')).sub hΛ)
  have hw0 : ∀ θ, 2 ≤ |θ| → w θ = 0 := fun θ h => by simp [w, hκ0 θ h]
  refine ⟨fun θ => (1 - κ θ) • m θ, fun θ => d θ * Complex.exp (w θ), fun θ => ϑ θ + (w θ).im,
    (contDiff_const.sub hκ).smul hm, hd.mul hw.cexp,
    hϑ.add (Complex.continuous_im.comp hw.continuous), ?_, fun θ hθ => ⟨?_, ?_, ?_, ?_⟩,
    fun r θ hθ => ?_, fun θ hθ => ⟨?_, ?_⟩⟩
  · simp [hw0 3 (by norm_num), hw0 (-3) (by norm_num), hϑα]
  · have hm1 : ‖m θ‖ ≤ 1 := by
      rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
      linarith [norm_add_le (s 0 θ) (s 1 θ), hs1 0 θ hθ, hs1 1 θ hθ]
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hκu θ).2)]
    nlinarith [(hκu θ).1, (hκu θ).2, norm_nonneg (m θ)]
  · have hd1 : ‖d θ‖ ≤ 1 := by
      rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
      linarith [norm_sub_le (s 0 θ) (s 1 θ), hs1 0 θ hθ, hs1 1 θ hθ]
    by_cases h : |θ| ≤ 2
    · have h1 : Real.log (smoothAbs (6 * θ) / 12) ≤ 0 := by
        refine Real.log_nonpos (hpos θ).le ((div_le_one (by norm_num)).2 ?_)
        have h2 : |6 * θ| = 6 * |θ| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        by_cases h3 : 3 / 2 ≤ |6 * θ|
        · rw [smoothAbs_eq_abs_of_le h3]
          linarith
        · linarith [smoothAbs_le (6 * θ)]
      have h2 : (Λ θ).re ≤ 0 := by
        rw [← hdΛ θ h, Complex.norm_exp] at hd1
        exact Real.exp_le_one_iff.1 hd1
      rw [norm_mul, ← hdΛ θ h, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add,
        Real.exp_le_one_iff]
      simp only [w, Complex.real_smul, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
      nlinarith [(hκu θ).1, (hκu θ).2]
    · simpa [hw0 θ (not_le.1 h).le] using hd1
  · exact mul_ne_zero (hd0 θ hθ).1 (Complex.exp_ne_zero _)
  · refine mul_eq_norm_mul_exp (hd0 θ hθ).2 ?_
    rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  · rw [← congrFun₂ (strandPair_half s) r θ]
    fin_cases r <;> simp [strandPair, hκ0 θ hθ, hw0 θ hθ, m, d]
  · simp [hκ1 θ hθ]
  · simp only [w, hκ1 θ hθ, one_smul]
    rw [← hdΛ θ (hθ.trans (by norm_num)), ← Complex.exp_add, add_sub_cancel, ← Complex.ofReal_exp,
      Real.exp_log (hpos θ)]
    rfl

/-- Strands that agree near a point have the same framed points there. -/
theorem mem_twoStrands_of_eventuallyEq {s s' : Fin 2 → ℝ → ℂ} {q : R3 × R3 × R3}
    (hq : q ∈ twoStrands s) (h : ∀ r, ∃ r', s r =ᶠ[𝓝 (q.1 0)] s' r') : q ∈ twoStrands s' := by
  obtain ⟨r, θ, -, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
  obtain ⟨r', hr⟩ := h r
  have h1 : (fun θ => across θ (s r θ)) =ᶠ[𝓝 θ] fun θ => across θ (s' r' θ) :=
    hr.mono fun t ht => by simp only [ht]
  exact mem_iUnion.2 ⟨r', θ, mem_univ _, a, e, b, ha, he, congrArg₂
    (fun p v => ((p, a • v, e • vertical + b • v) : R3 × R3 × R3)) h1.eq_of_nhds h1.deriv_eq⟩

/-- The picture in the small cube depends on the strands near the middle. -/
theorem twoStrands_inter_eq {M E M' E' : ℝ → ℂ}
    (h : ∀ θ, |θ| ≤ 3 / 2 → M θ = M' θ ∧ E θ = E' θ) :
    twoStrands (strandPair M E) ∩ Prod.fst ⁻¹' (crossingCube '' standardBall) =
      twoStrands (strandPair M' E') ∩ Prod.fst ⁻¹' (crossingCube '' standardBall) := by
  have key : ∀ {M E M' E' : ℝ → ℂ}, (∀ θ, |θ| ≤ 3 / 2 → M θ = M' θ ∧ E θ = E' θ) →
      twoStrands (strandPair M E) ∩ Prod.fst ⁻¹' (crossingCube '' standardBall) ⊆
        twoStrands (strandPair M' E') := fun h q ⟨hq, hqK⟩ => by
    refine mem_twoStrands_of_eventuallyEq hq fun r => ⟨r, ?_⟩
    have h1 : |q.1 0| < 3 / 2 := (abs_le_one_of_mem_crossingCube hqK).trans_lt (by norm_num)
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const h1] with θ hθ
    obtain ⟨h2, h3⟩ := h θ hθ.le
    fin_cases r <;> simp [strandPair, h2, h3]
  exact Subset.antisymm (fun q hq => ⟨key h hq, hq.2⟩)
    fun q hq => ⟨key (fun θ hθ => ⟨(h θ hθ).1.symm, (h θ hθ).2.symm⟩) hq, hq.2⟩

/-- Outside the small cube the strands of the crossings and of the smoothing are the same. -/
theorem mem_twoStrands_of_notMem {M E E' : ℝ → ℂ} {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hM : ∀ θ, |θ| ≤ 3 / 2 → M θ = 0)
    (h : ∀ θ, |θ| ≤ 1 / 2 → |θ| + 2 * |(E θ).re| ≤ 1 ∧ |(E θ).im| ≤ 1 / 4)
    (h1 : ∀ θ ≤ -(1 / 4), E θ = E' θ) (h2 : ∀ θ, 1 / 4 ≤ θ → E θ = σ * E' θ) {q : R3 × R3 × R3}
    (hq : q ∈ twoStrands (strandPair M E)) (hK : q.1 ∉ crossingCube '' standardBall) :
    q ∈ twoStrands (strandPair M E') := by
  have h3 : 1 / 2 < |q.1 0| := by
    obtain ⟨r, θ, -, a, e, b, -, -, rfl⟩ := mem_iUnion.1 hq
    refine not_le.1 fun h3 => hK ?_
    obtain ⟨h4, h5⟩ := h θ h3
    have h6 := hM θ (h3.trans (by norm_num))
    refine mem_crossingCube (w := strandPair M E r θ) ?_ ?_
    · fin_cases r <;> simpa [strandPair, h6] using h4
    · fin_cases r <;> simpa [strandPair, h6] using h5
  refine mem_twoStrands_of_eventuallyEq hq fun r => ?_
  rcases lt_abs.1 h3 with h4 | h4
  · have h5 : ∀ᶠ θ in 𝓝 (q.1 0), 1 / 4 ≤ θ := eventually_ge_nhds (by linarith)
    rcases hσ with rfl | rfl
    · exact ⟨r, h5.mono fun θ hθ => by fin_cases r <;> simp [strandPair, h2 θ hθ]⟩
    · exact ⟨r.rev, h5.mono fun θ hθ => by
        fin_cases r <;> simp [strandPair, h2 θ hθ, sub_eq_add_neg]⟩
  · have h5 : ∀ᶠ θ in 𝓝 (q.1 0), θ ≤ -(1 / 4) := eventually_le_nhds (by linarith)
    exact ⟨r, h5.mono fun θ hθ => by fin_cases r <;> simp [strandPair, h1 θ hθ]⟩

/-- **The crossing relation** for two strands in a cube which turn round each other by half a turn
more, or less, than those of the smoothed link. -/
theorem IsSkeinValue.sub_eq_of_twoStrands (hΦ : IsSkeinValue part a z Φ) {φ : R3 → R3}
    (hφ : IsChartIn (thickening F) φ) {Tp Tm Tz : ClosedLink F}
    {sp sm sz : Fin 2 → ℝ → ℂ} (hsp : ∀ r, ContDiff ℝ ∞ (sp r)) (hsm : ∀ r, ContDiff ℝ ∞ (sm r))
    (hsz : ∀ r, ContDiff ℝ ∞ (sz r)) (hp1 : ∀ r, ∀ θ ∈ Icc (-3 : ℝ) 3, ‖sp r θ‖ ≤ 1)
    (hm1 : ∀ r, ∀ θ ∈ Icc (-3 : ℝ) 3, ‖sm r θ‖ ≤ 1) (hz1 : ∀ r, ∀ θ ∈ Icc (-3 : ℝ) 3, ‖sz r θ‖ ≤ 1)
    (hpm : ∀ r θ, 2 ≤ |θ| → sm r θ = sp r θ) (hpz : ∀ r, ∀ θ ≤ -2, sz r θ = sp r θ)
    (hpz' : ∀ r θ, 2 ≤ θ → sz r θ = sp (Fin.rev r) θ) {α : ℝ} (hp : TurnBy sp (α + Real.pi))
    (hm : TurnBy sm (α - Real.pi)) (hz : TurnBy sz α) (hTp : ShowsPicture φ (twoStrands sp) Tp)
    (hTm : ShowsPicture φ (twoStrands sm) Tm) (hTz : ShowsPicture φ (twoStrands sz) Tz)
    (ham : AgreeOff φ Tp Tm) (haz : AgreeOff φ Tp Tz) : Φ Tp - Φ Tm = z • Φ Tz := by
  obtain ⟨M, E, ϑ, hM, hE, hϑ, hϑα, hn, hends, hstd⟩ := exists_standardPair hsz hz1 hz
  obtain ⟨b, hb, hb0, hbπ, hbf⟩ := exists_angle_crossFactor
  let Ep : ℝ → ℂ := fun θ => E θ * crossFactor θ
  let Em : ℝ → ℂ := fun θ => E θ * starRingEnd ℂ (crossFactor θ)
  have hEp : ContDiff ℝ ∞ Ep := hE.mul contDiff_crossFactor
  have hEm : ContDiff ℝ ∞ Em := hE.mul (Complex.conjCLE.contDiff.comp contDiff_crossFactor)
  have hpe : ∀ r θ, 2 ≤ |θ| → sp r θ = strandPair M Ep r θ := fun r θ hθ => by
    rcases le_abs.1 hθ with h | h
    · have h1 := hpz' r.rev θ h
      rw [Fin.rev_rev] at h1
      rw [← h1, hends _ θ hθ]
      fin_cases r <;> simp [strandPair, Ep, crossFactor_of_ge (by linarith : 1 / 4 ≤ θ),
        sub_eq_add_neg]
    · rw [← hpz r θ (by linarith), hends _ θ hθ]
      fin_cases r <;> simp [strandPair, Ep, crossFactor_of_le (by linarith : θ ≤ -(1 / 4))]
  have hpm' : ∀ θ, 1 / 4 ≤ |θ| → Ep θ = Em θ := fun θ hθ => by
    rcases le_abs.1 hθ with h | h
    · simp [Ep, Em, crossFactor_of_ge h]
    · simp [Ep, Em, crossFactor_of_le (by linarith : θ ≤ -(1 / 4))]
  have hme : ∀ r θ, 2 ≤ |θ| → sm r θ = strandPair M Em r θ := fun r θ hθ => by
    rw [hpm r θ hθ, hpe r θ hθ]
    have := hpm' θ (by linarith)
    fin_cases r <;> simp [strandPair, this]
  have hEp1 : ∀ θ ∈ Icc (-3 : ℝ) 3, Ep θ ≠ 0 ∧
      Ep θ = ‖Ep θ‖ * Complex.exp ((ϑ θ + b θ : ℝ) * Complex.I) := fun θ hθ =>
    ⟨mul_ne_zero (hn θ hθ).2.2.1 (hbf θ).1, mul_eq_norm_mul_exp (hn θ hθ).2.2.2 (hbf θ).2⟩
  have hEm1 : ∀ θ ∈ Icc (-3 : ℝ) 3, Em θ ≠ 0 ∧
      Em θ = ‖Em θ‖ * Complex.exp ((ϑ θ + -b θ : ℝ) * Complex.I) := fun θ hθ => by
    refine ⟨mul_ne_zero (hn θ hθ).2.2.1 ((map_ne_zero _).2 (hbf θ).1),
      mul_eq_norm_mul_exp (hn θ hθ).2.2.2 ?_⟩
    have := congrArg (starRingEnd ℂ) (hbf θ).2
    simpa [← Complex.exp_conj] using this
  obtain ⟨Tz', hz2, hz3, hz4⟩ := hΦ.exists_strandPair hφ hsz hM hE hz1 (fun θ hθ => (hn θ hθ).1)
    (fun θ hθ => (hn θ hθ).2.1) hends hz hϑ hϑα (fun θ hθ => (hn θ hθ).2.2) hTz
  obtain ⟨Tp', hp2, hp3, hp4⟩ := hΦ.exists_strandPair hφ hsp hM hEp hp1 (fun θ hθ => (hn θ hθ).1)
    (fun θ hθ => (norm_mul_le _ _).trans (mul_le_one₀ (hn θ hθ).2.1 (norm_nonneg _)
      (norm_crossFactor_le θ))) hpe hp (hϑ.add hb)
    (by simp only [Pi.add_apply, hb0, hbπ, hϑα]; ring) hEp1 hTp
  obtain ⟨Tm', hm2, hm3, hm4⟩ := hΦ.exists_strandPair hφ hsm hM hEm hm1 (fun θ hθ => (hn θ hθ).1)
    (fun θ hθ => (norm_mul_le _ _).trans (mul_le_one₀ (hn θ hθ).2.1 (norm_nonneg _)
      ((RCLike.norm_conj _).trans_le (norm_crossFactor_le θ)))) hme hm (hϑ.add hb.neg)
    (by simp only [Pi.add_apply, Pi.neg_apply, hb0, hbπ, hϑα]; ring) hEm1 hTm
  have hd : Differentiable ℝ φ := hφ.1.contDiff.differentiable (by simp)
  have hi := hφ.1.2.2
  have hsub := image_crossingCube_subset
  have hinj := injective_crossingCube
  have hM0 : ∀ θ, |θ| ≤ 3 / 2 → M θ = 0 := fun θ hθ => (hstd θ hθ).1
  have hEp0 : ∀ θ, |θ| ≤ 3 / 2 → Ep θ = crossPath θ := fun θ hθ => by
    simp only [Ep, (hstd θ hθ).2, crossFactor]
    exact mul_div_cancel₀ _ (smoothPath_ne_zero θ)
  have hEm0 : ∀ θ, |θ| ≤ 3 / 2 → Em θ = starRingEnd ℂ (crossPath θ) := fun θ hθ => by
    have h : starRingEnd ℂ (smoothPath θ) = smoothPath θ := Complex.conj_ofReal _
    simp only [Em, (hstd θ hθ).2, crossFactor, map_div₀, h]
    exact mul_div_cancel₀ _ (smoothPath_ne_zero θ)
  have hin : ∀ θ, |θ| ≤ 1 / 2 → |θ| + 2 * |(crossPath θ).re| ≤ 1 ∧ |(crossPath θ).im| ≤ 1 / 4 :=
    fun θ hθ => by
    have h1 : |(crossPath θ).re| = |θ| / 2 := by
      simp [crossPath, abs_div]
    have h2 : |(crossPath θ).im| = hill (6 * θ) / 12 :=
      abs_of_nonneg (div_nonneg (hill_nonneg _) (by norm_num))
    rw [h1, h2]
    constructor <;> linarith [hill_le_one (6 * θ)]
  have hpK : ∀ θ, |θ| ≤ 1 / 2 → |θ| + 2 * |(Ep θ).re| ≤ 1 ∧ |(Ep θ).im| ≤ 1 / 4 := fun θ hθ => by
    rw [hEp0 θ (by linarith)]
    exact hin θ hθ
  have hmK : ∀ θ, |θ| ≤ 1 / 2 → |θ| + 2 * |(Em θ).re| ≤ 1 ∧ |(Em θ).im| ≤ 1 / 4 := fun θ hθ => by
    rw [hEm0 θ (by linarith)]
    simpa using hin θ hθ
  have hzK : ∀ θ, |θ| ≤ 1 / 2 → |θ| + 2 * |(E θ).re| ≤ 1 ∧ |(E θ).im| ≤ 1 / 4 := fun θ hθ => by
    rw [(hstd θ (by linarith)).2]
    have h1 : |(smoothPath θ).re| = smoothAbs (6 * θ) / 12 :=
      abs_of_pos (div_pos (smoothAbs_pos _) (by norm_num))
    have h2 : |6 * θ| = 6 * |θ| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    refine ⟨?_, by simp [smoothPath]⟩
    rw [h1]
    by_cases h3 : 3 / 2 ≤ |6 * θ|
    · rw [smoothAbs_eq_abs_of_le h3]
      linarith
    · linarith [smoothAbs_le (6 * θ)]
  have hpm1 : ∀ θ ≤ -(1 / 4), Ep θ = Em θ := fun θ hθ =>
    hpm' θ ((by linarith : 1 / 4 ≤ -θ).trans (neg_le_abs θ))
  have hpm2 : ∀ θ, 1 / 4 ≤ θ → Ep θ = Em θ := fun θ hθ => hpm' θ (hθ.trans (le_abs_self θ))
  have hpz1 : ∀ θ ≤ -(1 / 4), Ep θ = E θ := fun θ hθ => by simp [Ep, crossFactor_of_le hθ]
  have hpz2 : ∀ θ, 1 / 4 ≤ θ → Ep θ = -1 * E θ := fun θ hθ => by simp [Ep, crossFactor_of_ge hθ]
  have h := hΦ.crossing (fun p => φ (crossingCube p)) Tp' Tm' Tz' (isChartIn_comp_crossingCube hφ)
    (showsPicture_comp hd hi hinj hsub hp3 (by
      rw [image_positiveCrossing]
      exact twoStrands_inter_eq fun θ hθ => ⟨hM0 θ hθ, hEp0 θ hθ⟩))
    (showsPicture_comp hd hi hinj hsub hm3 (by
      rw [image_negativeCrossing]
      exact twoStrands_inter_eq fun θ hθ => ⟨hM0 θ hθ, hEm0 θ hθ⟩))
    (showsPicture_comp hd hi hinj hsub hz3 (by
      rw [image_orientedSmoothing]
      exact twoStrands_inter_eq hstd))
    (agreeOff_comp hp3 hm3 (hp4.symm.trans (ham.trans hm4))
      (fun q hq _ => mem_twoStrands_of_notMem (.inl rfl) hM0 hpK hpm1
        (fun θ hθ => by rw [one_mul, hpm2 θ hθ]) hq)
      fun q hq _ => mem_twoStrands_of_notMem (.inl rfl) hM0 hmK (fun θ hθ => (hpm1 θ hθ).symm)
        (fun θ hθ => by rw [one_mul, hpm2 θ hθ]) hq)
    (agreeOff_comp hp3 hz3 (hp4.symm.trans (haz.trans hz4))
      (fun q hq _ => mem_twoStrands_of_notMem (.inr rfl) hM0 hpK hpz1 hpz2 hq)
      fun q hq _ => mem_twoStrands_of_notMem (.inr rfl) hM0 hzK (fun θ hθ => (hpz1 θ hθ).symm)
        (fun θ hθ => by rw [hpz2 θ hθ]; ring) hq)
  rwa [hp2, hm2, hz2] at h

end BareCurves
