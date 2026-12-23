/-
The four-tube relation with two discs on each of two parallel planes.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.ArchHandle
import Canon.Lemmas.BarNatan.EmbeddedLocal.FourTubeWindow
import Canon.Lemmas.BarNatan.EmbeddedLocal.LinePart

/-!
# The four-tube relation with two sheets

Let a surface consist of two parallel planes in a window.  In other coordinates these are four
sheets, one in each quadrant of the plane, and the relation `4Tu` may be applied.  Two of its tubes
join the two planes, and each of the other two is a handle on one of the planes.  So twice the
surface with a tube is the sum of the two surfaces with a handle.

## Main definitions

* `RefinedNotions.EmbeddedLocal.fourSheets`: the coordinates.

## Main results

* `RefinedNotions.EmbeddedLocal.TubeTheory.cls_tubedPlanes_add_self`: the relation between tubes and
  handles, for two consecutive planes of the window of a line.
-/

open Set Function Metric Topology Manifold FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- Coordinates in which the planes `re z = 1` and `re z = 2` are the four sheets `|x y| = 1`, one
in each quadrant of the plane. -/
def fourSheets (q : ℂ × ℝ) : ℂ × ℝ :=
  (⟨(3 + Real.sin (Real.arctan q.1.re) * √(1 + q.1.im ^ 2)) / 2, q.1.im⟩, q.2)

theorem isWindow_fourSheets : IsWindow univ fourSheets := by
  have hT : ContDiff ℝ ∞ fun q : ℂ × ℝ =>
      (3 + Real.sin (Real.arctan q.2) * √(1 + q.1.im ^ 2)) / 2 :=
    (contDiff_const.add ((Real.contDiff_sin.comp (Real.contDiff_arctan.comp contDiff_snd)).mul
      ((contDiff_const.add (contDiff_im.pow 2)).sqrt fun q => by positivity))).div_const 2
  have h1 : IsWindow univ fun q : ℂ × ℝ =>
      (id q.1, (3 + Real.sin (Real.arctan q.2) * √(1 + q.1.im ^ 2)) / 2) := by
    refine isWindow_of_fderiv_pos contDiff_id injective_id (fun b => ?_) hT (fun q => ?_)
      fun _ => mem_univ _
    · rw [fderiv_id]
      exact bijective_id
    · have h2 := hasDerivAt_vertical q.1 (hT.differentiable (by simp) (q.1, q.2))
      have h3 := ((((Real.hasDerivAt_sin _).comp q.2 (Real.hasDerivAt_arctan q.2)).mul_const
        √(1 + q.1.im ^ 2)).const_add 3).div_const 2
      rw [h2.unique h3]
      have := Real.cos_arctan_pos q.2
      positivity
  have h2 : IsWindow univ swapAxes := isWindow_id.comp_of_inverse swapAxes.contDiff
    swapAxes.contDiff swapAxes_swapAxes swapAxes_swapAxes
  have h3 := ComparisonTheorems.WehrliEmbedded.isWindow_comp
    (h1.comp_of_inverse swapAxes.contDiff swapAxes.contDiff swapAxes_swapAxes swapAxes_swapAxes)
    isOpen_univ h2.contDiff.contDiffOn h2.injective.injOn (fun x _ => h2.bijective_fderiv x)
    (mapsTo_univ _ univ)
  refine (funext fun q => ?_ : _ = fourSheets) ▸ h3
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
    simp [swapAxes_apply, fourSheets, -Complex.ofReal_div, -Complex.ofReal_add]

theorem isWindow_comp_fourSheets {Ω : Set (ℂ × ℝ)} {f : ℂ × ℝ → ℂ × ℝ} (hf : IsWindow Ω f) :
    IsWindow Ω (f ∘ fourSheets) :=
  ComparisonTheorems.WehrliEmbedded.isWindow_comp isWindow_fourSheets isOpen_univ hf.contDiff.contDiffOn
    hf.injective.injOn (fun x _ => hf.bijective_fderiv x) fun q _ => hf.range_subset ⟨q, rfl⟩

theorem fourSheets_re (q : ℂ × ℝ) :
    (2 * (fourSheets q).1.re - 3) ^ 2 * (1 + q.1.re ^ 2) = q.1.re ^ 2 * (1 + q.1.im ^ 2) := by
  have h1 : (0 : ℝ) < 1 + q.1.re ^ 2 := by positivity
  have h2 : Real.sin (Real.arctan q.1.re) ^ 2 * (1 + q.1.re ^ 2) = q.1.re ^ 2 := by
    rw [Real.sin_arctan, div_pow, Real.sq_sqrt h1.le, div_mul_cancel₀ _ h1.ne']
  have h3 : √(1 + q.1.im ^ 2) ^ 2 = 1 + q.1.im ^ 2 := Real.sq_sqrt (by positivity)
  have h4 : 2 * (fourSheets q).1.re - 3 = Real.sin (Real.arctan q.1.re) * √(1 + q.1.im ^ 2) := by
    simp only [fourSheets]
    ring
  rw [h4, mul_pow, h3, mul_right_comm, h2]

theorem mem_planes_two_iff_sq {q : ℂ × ℝ} : q ∈ planes 2 ↔ (2 * q.1.re - 3) ^ 2 = 1 := by
  rw [mem_planes_two, sq_eq_one_iff]
  constructor <;> rintro (h | h)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

/-- In these coordinates the two planes are the four sheets. -/
theorem fourSheets_mem_planes (q : ℂ × ℝ) :
    fourSheets q ∈ planes 2 ↔ (q.1.re * q.1.im) ^ 2 = 1 := by
  have h1 : (0 : ℝ) < 1 + q.1.re ^ 2 := by positivity
  rw [mem_planes_two_iff_sq, ← mul_left_inj' h1.ne', fourSheets_re]
  constructor <;> intro h <;> nlinarith

/-- The coordinates are those of the points near the two planes and between them. -/
theorem mem_range_fourSheets {q : ℂ × ℝ} (hq : (2 * q.1.re - 3) ^ 2 < 1 + q.1.im ^ 2) :
    q ∈ range fourSheets := by
  have h0 : 0 < √(1 + q.1.im ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : √(1 + q.1.im ^ 2) ^ 2 = 1 + q.1.im ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : |(2 * q.1.re - 3) / √(1 + q.1.im ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos h0, div_lt_one h0]
    exact abs_lt_of_sq_lt_sq (by rwa [h1]) h0.le
  obtain ⟨h3, h4⟩ := abs_lt.1 h2
  refine ⟨(⟨Real.tan (Real.arcsin ((2 * q.1.re - 3) / √(1 + q.1.im ^ 2))), q.1.im⟩, q.2), ?_⟩
  have h5 : Real.arctan (Real.tan (Real.arcsin ((2 * q.1.re - 3) / √(1 + q.1.im ^ 2)))) =
      Real.arcsin ((2 * q.1.re - 3) / √(1 + q.1.im ^ 2)) :=
    Real.arctan_tan (Real.neg_pi_div_two_lt_arcsin.2 h3) (Real.arcsin_lt_pi_div_two.2 h4)
  refine Prod.ext (Complex.ext ?_ rfl) rfl
  simp only [fourSheets]
  rw [h5, Real.sin_arcsin h3.le h4.le, div_mul_cancel₀ _ h0.ne']
  ring

/-! ### Two opposite tubes -/

/-- The zero set of this function is the set of the four sheets, of which two are joined by a tube
near the line `im z = c`.  The parameter `l` is the shape of the tube. -/
def sheetFn (c l : ℝ) (q : ℂ × ℝ) : ℝ :=
  (q.1.re * q.1.im) ^ 2 - 1 +
    2 * Real.smoothTransition (2 - (q.1.im - c) ^ 2 - q.2 ^ 2) * (1 + l * q.1.re ^ 2)

theorem contDiff_sheetFn (c : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => sheetFn c p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.2.1.re := contDiff_re.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.2.1.im := contDiff_im.comp contDiff_snd
  unfold sheetFn
  fun_prop

theorem fderiv_sheetFn (c l : ℝ) (q : ℂ × ℝ) (u v w : ℝ) :
    fderiv ℝ (sheetFn c l) q (⟨u, v⟩, w) =
      2 * (q.1.re * q.1.im) * (u * q.1.im + q.1.re * v) +
        (2 * (deriv Real.smoothTransition (2 - (q.1.im - c) ^ 2 - q.2 ^ 2) *
          -(2 * ((q.1.im - c) * v + q.2 * w))) * (1 + l * q.1.re ^ 2) +
        2 * Real.smoothTransition (2 - (q.1.im - c) ^ 2 - q.2 ^ 2) * (l * (2 * q.1.re * u))) := by
  have hd : DifferentiableAt ℝ (sheetFn c l) q :=
    ((contDiff_sheetFn c).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q
  refine fderiv_eq_of_line hd ?_
  have hx := hasDerivAt_affine q.1.re u
  have hy := hasDerivAt_affine q.1.im v
  have ht := hasDerivAt_affine q.2 w
  have hh := (((hy.sub_const c).pow 2).const_sub 2).sub (ht.pow 2)
  have hS := HasDerivAt.comp (h₂ := Real.smoothTransition) (0 : ℝ)
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt hh
  have := (((hx.mul hy).pow 2).sub_const 1).add
    ((hS.const_mul 2).mul (((hx.pow 2).const_mul l).const_add 1))
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp
    ring
  · simp [sheetFn]

/-- The tube meets only points whose height is bounded from both sides. -/
theorem sq_mem_Ioo_of_smoothTransition {c x t : ℝ} (hc : c ^ 2 = 4)
    (h : Real.smoothTransition (2 - (x - c) ^ 2 - t ^ 2) ≠ 0) :
    x ^ 2 ∈ Ioo (1 / 3 : ℝ) 12 ∧ t ^ 2 < 2 := by
  have h1 : 0 < 2 - (x - c) ^ 2 - t ^ 2 := by
    by_contra h2
    exact h (Real.smoothTransition.zero_of_nonpos (not_lt.1 h2))
  have h2 : x ^ 2 + 2 < 2 * c * x := by nlinarith [sq_nonneg t]
  have h3 : (x ^ 2 + 2) ^ 2 < 16 * x ^ 2 := by
    have := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, hc] at this
    linarith
  refine ⟨⟨?_, ?_⟩, by nlinarith [sq_nonneg (x - c)]⟩ <;> nlinarith [sq_nonneg x]

/-- The tube lies in the ball of radius `4`. -/
theorem mem_closedBall_of_smoothTransition {c : ℝ} {q : ℂ × ℝ} (hc : c ^ 2 = 4)
    (hS : Real.smoothTransition (2 - (q.1.im - c) ^ 2 - q.2 ^ 2) ≠ 0)
    (h : (q.1.re * q.1.im) ^ 2 ≤ 1) : q ∈ closedBall (0 : ℂ × ℝ) 4 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := sq_mem_Ioo_of_smoothTransition hc hS
  have h4 : q.1.re ^ 2 < 3 := by nlinarith [sq_nonneg q.1.re]
  rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, Real.norm_eq_abs]
  refine ⟨le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq (by linarith) (by norm_num)⟩
  rw [Complex.sq_norm, Complex.normSq_apply]
  linarith

/-- The shape of the tube does not matter. -/
theorem isotopicIn_sheetFn {c : ℝ} (hc : c ^ 2 = 4) :
    IsotopicIn univ {q | sheetFn c 0 q = 0} {q | sheetFn c 1 q = 0} := by
  refine FurtherNotions.exists_isSupportedFamily_of_regular (contDiff_sheetFn c) isOpen_univ
    (isCompact_closedBall 0 4) (subset_univ _) (fun l hl q hq => ?_) fun l hl q _ hq h => ?_
  · by_cases hS : Real.smoothTransition (2 - (q.1.im - c) ^ 2 - q.2 ^ 2) = 0
    · exact Or.inr fun s => by simpa [sheetFn, hS] using hq
    refine Or.inl (mem_closedBall_of_smoothTransition hc hS ?_)
    have : 0 ≤ Real.smoothTransition (2 - (q.1.im - c) ^ 2 - q.2 ^ 2) * (1 + l * q.1.re ^ 2) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (by have := hl.1; positivity)
    rw [sheetFn] at hq
    linarith
  · have hd : ∀ u v w : ℝ, _ = (0 : ℝ) := fun u v w =>
      (fderiv_sheetFn c l q u v w).symm.trans (by rw [h]; rfl)
    have h4 := Real.smoothTransition.nonneg (2 - (q.1.im - c) ^ 2 - q.2 ^ 2)
    have h1 := hd 1 0 0
    have h2 : q.1.re * (q.1.im ^ 2 +
        2 * l * Real.smoothTransition (2 - (q.1.im - c) ^ 2 - q.2 ^ 2)) = 0 := by linarith
    rw [sheetFn] at hq
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [h3] at hq
      have h5 := Real.smoothTransition_eq_half_iff.1
        (by linarith : Real.smoothTransition (2 - (q.1.im - c) ^ 2 - q.2 ^ 2) = 1 / 2)
      have h6 := hd 0 (q.1.im - c) q.2
      rw [h5, Real.smoothTransition_hasDerivAt_half.deriv, h3] at h6
      linarith
    · have h5 : q.1.im ^ 2 = 0 := by nlinarith [sq_nonneg q.1.im, mul_nonneg hl.1 h4]
      have h6 : Real.smoothTransition (2 - (q.1.im - c) ^ 2 - q.2 ^ 2) = 0 := by
        by_contra hS
        have := (sq_mem_Ioo_of_smoothTransition hc hS).1.1
        linarith
      rw [h6, mul_pow, h5] at hq
      norm_num at hq

/-- The zero set of this function consists of the planes `re z = 1, 2`, joined by a tube about the
line `im z = c`. -/
def movedTubeFn (a c : ℝ) (q : ℂ × ℝ) : ℝ :=
  (2 * q.1.re - 3) ^ 2 - 1 + 2 * Real.smoothTransition (2 - a * ((q.1.im - c) ^ 2 + q.2 ^ 2))

theorem fderiv_movedTubeFn (a c : ℝ) (q : ℂ × ℝ) (u v w : ℝ) :
    fderiv ℝ (movedTubeFn a c) q (⟨u, v⟩, w) = 4 * (2 * q.1.re - 3) * u +
      2 * (deriv Real.smoothTransition (2 - a * ((q.1.im - c) ^ 2 + q.2 ^ 2)) *
        -(2 * a * ((q.1.im - c) * v + q.2 * w))) := by
  have hd : DifferentiableAt ℝ (movedTubeFn a c) q := by
    have h1 := contDiff_re
    have h2 := contDiff_im
    have : ContDiff ℝ ∞ (movedTubeFn a c) := by
      unfold movedTubeFn
      fun_prop
    exact this.differentiable (by simp) q
  refine fderiv_eq_of_line hd ?_
  have hx := hasDerivAt_affine q.1.re u
  have hy := hasDerivAt_affine q.1.im v
  have ht := hasDerivAt_affine q.2 w
  have hh := ((((hy.sub_const c).pow 2).add (ht.pow 2)).const_mul a).const_sub 2
  have hS := HasDerivAt.comp (h₂ := Real.smoothTransition) (0 : ℝ)
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt hh
  have := ((((hx.const_mul 2).sub_const 3).pow 2).sub_const 1).add (hS.const_mul 2)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp
    ring
  · simp [movedTubeFn]

/-- The tube between two planes may be moved. -/
theorem isotopicIn_movedTubeFn {c : ℝ} (hc : c ^ 2 = 4) :
    IsotopicIn univ {q | movedTubeFn 1 c q = 0} {q | movedTubeFn 2 0 q = 0} := by
  have h1 := contDiff_re.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ × ℝ))
  have h2 := contDiff_im.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ × ℝ))
  have key := FurtherNotions.exists_isSupportedFamily_of_regular (O := univ)
    (G := fun l => movedTubeFn (1 + Real.smoothTransition l) ((1 - Real.smoothTransition l) * c))
    (by unfold movedTubeFn; fun_prop) isOpen_univ (isCompact_closedBall 0 6) (subset_univ _)
    (fun l _ q hq => ?_) fun l _ q _ hq h => ?_
  · simp only [Real.smoothTransition.one, Real.smoothTransition.zero, sub_self, zero_mul,
      one_add_one_eq_two, add_zero, sub_zero, one_mul] at key
    exact key
  · by_cases hqC : q ∈ closedBall (0 : ℂ × ℝ) 6
    · exact Or.inl hqC
    have h3 := Real.smoothTransition.nonneg (2 - (1 + Real.smoothTransition l) *
      ((q.1.im - (1 - Real.smoothTransition l) * c) ^ 2 + q.2 ^ 2))
    rw [movedTubeFn] at hq
    have h4 : ∀ s : ℝ, Real.smoothTransition (2 - (1 + Real.smoothTransition s) *
        ((q.1.im - (1 - Real.smoothTransition s) * c) ^ 2 + q.2 ^ 2)) = 0 := fun s => by
      refine Real.smoothTransition.zero_of_nonpos (not_lt.1 fun h5 => hqC ?_)
      have h6 := Real.smoothTransition.nonneg s
      have h7 := Real.smoothTransition.le_one s
      set σ := Real.smoothTransition s
      have h8 : (q.1.im - (1 - σ) * c) ^ 2 + q.2 ^ 2 < 2 := by
        nlinarith [sq_nonneg (q.1.im - (1 - σ) * c), sq_nonneg q.2]
      have h9 : ((1 - σ) * c) ^ 2 ≤ 4 := by
        rw [mul_pow, hc]
        nlinarith
      have h10 : q.1.im ^ 2 ≤ 12 := by
        nlinarith [sq_nonneg (q.1.im - 2 * ((1 - σ) * c)), sq_nonneg q.2]
      have h11 : q.1.re ^ 2 ≤ 4 := by nlinarith
      rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, Real.norm_eq_abs]
      refine ⟨le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num)⟩
      · rw [Complex.sq_norm, Complex.normSq_apply]
        linarith
      · nlinarith [sq_nonneg (q.1.im - (1 - σ) * c)]
    refine Or.inr fun s => ?_
    rw [h4] at hq
    rw [movedTubeFn, h4, hq]
  · have hd : ∀ u v w : ℝ, _ = (0 : ℝ) := fun u v w =>
      (fderiv_movedTubeFn _ _ q u v w).symm.trans (by rw [h]; rfl)
    have h3 := hd 1 0 0
    have h4 := hd 0 (q.1.im - (1 - Real.smoothTransition l) * c) q.2
    have h5 : 2 * q.1.re - 3 = 0 := by linarith
    rw [movedTubeFn, h5] at hq
    have h6 := Real.smoothTransition_eq_half_iff.1 (by linarith : Real.smoothTransition
      (2 - (1 + Real.smoothTransition l) *
        ((q.1.im - (1 - Real.smoothTransition l) * c) ^ 2 + q.2 ^ 2)) = 1 / 2)
    rw [h6, Real.smoothTransition_hasDerivAt_half.deriv] at h4
    linarith

theorem setOf_movedTubeFn : {q | movedTubeFn 2 0 q = 0} = tubedPlanes 2 0 := by
  rw [tubedPlanes_two_zero]
  ext q
  have h1 : handleCut (q.1.im ^ 2 + q.2 ^ 2) =
      Real.smoothTransition (2 - 2 * ((q.1.im - 0) ^ 2 + q.2 ^ 2)) := by
    rw [handleCut, ← Real.smoothTransition_one_sub]
    congr 1
    ring
  rw [tube, mem_ofPred_eq, mem_ofPred_eq, movedTubeFn, h1]
  constructor <;> intro h <;> linarith

theorem preimage_fourSheets (c : ℝ) :
    fourSheets ⁻¹' {q | movedTubeFn 1 c q = 0} = {q | sheetFn c 1 q = 0} := by
  ext q
  have h1 : (0 : ℝ) < 1 + q.1.re ^ 2 := by positivity
  have h2 := fourSheets_re q
  rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, ← mul_left_inj' h1.ne', movedTubeFn, sheetFn,
    show (fourSheets q).1.im = q.1.im from rfl, show (fourSheets q).2 = q.2 from rfl, one_mul,
    one_mul, ← sub_sub]
  constructor <;> intro h <;> nlinarith

/-- Two opposite tubes are the tube between the planes. -/
theorem isotopicIn_implant_tube {Ω U : Set (ℂ × ℝ)} {f : ℂ × ℝ → ℂ × ℝ} (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes 2) {c : ℝ} (hc : c ^ 2 = 4) :
    IsotopicIn Ω (implant (f ∘ fourSheets) U {q | sheetFn c 0 q = 0})
      (implant f U (tubedPlanes 2 0)) := by
  refine ((isotopicIn_sheetFn hc).implant (isWindow_comp_fourSheets hf)).trans ?_
  rw [implant_restrict (M := {q | movedTubeFn 1 c q = 0}) hf.injective
    isWindow_fourSheets.injective (fun q => Set.ext_iff.1 (preimage_fourSheets c) q)
    fun q hq => ?_, ← setOf_movedTubeFn]
  · exact (isotopicIn_movedTubeFn hc).implant hf
  · have h1 : 1 + q.1.im ^ 2 ≤ (2 * q.1.re - 3) ^ 2 :=
      not_lt.1 fun h1 => hq (mem_range_fourSheets h1)
    have h2 := Real.smoothTransition.nonneg (2 - (q.1.im - c) ^ 2 - q.2 ^ 2)
    rw [← mem_preimage, h, mem_planes_two_iff_sq, mem_ofPred_eq, movedTubeFn, one_mul, ← sub_sub]
    refine ⟨fun h3 => by nlinarith [sq_nonneg q.1.im], fun h3 => ?_⟩
    have h4 : Real.smoothTransition (2 - (q.1.im - c) ^ 2 - q.2 ^ 2) = 0 := by
      by_contra hS
      linarith [(sq_mem_Ioo_of_smoothTransition hc hS).1.1]
    rw [h3, h4]
    norm_num

/-- A tube of the relation `4Tu` that joins the two planes is the tube between them. -/
theorem isotopicIn_implant_tube_of_forall {Ω U X : Set (ℂ × ℝ)} {f : ℂ × ℝ → ℂ × ℝ}
    (hf : IsWindow Ω f) (h : f ⁻¹' U = planes 2) {c : ℝ} (hc : c ^ 2 = 4)
    (hin : ∀ q ∈ closedBall (0 : ℂ × ℝ) 4, f (fourSheets q) ∈ X ↔ (q.1.re * q.1.im) ^ 2 =
      1 - 2 * Real.smoothTransition (2 - (q.1.im - c) ^ 2 - q.2 ^ 2))
    (hout : X \ (f ∘ fourSheets) '' closedBall 0 4 = U \ (f ∘ fourSheets) '' closedBall 0 4) :
    IsotopicIn Ω X (implant f U (tubedPlanes 2 0)) := by
  have hinj := hf.injective.comp isWindow_fourSheets.injective
  have hout' : ∀ p ∉ (f ∘ fourSheets) '' closedBall 0 4, p ∈ X ↔ p ∈ U := fun p hp =>
    and_congr_left_iff.1 (Set.ext_iff.1 hout p) hp
  convert isotopicIn_implant_tube hf h hc using 1
  ext p
  by_cases hp : p ∈ range (f ∘ fourSheets)
  · obtain ⟨q, rfl⟩ := hp
    rw [mem_implant hinj, mem_ofPred_eq, sheetFn]
    by_cases hq : q ∈ closedBall (0 : ℂ × ℝ) 4
    · rw [comp_apply, hin q hq]
      constructor <;> intro h1 <;> linarith
    · rw [hout' _ fun h1 => hq ((hinj.mem_set_image).1 h1), comp_apply, ← mem_preimage, h,
        fourSheets_mem_planes]
      have h2 := Real.smoothTransition.nonneg (2 - (q.1.im - c) ^ 2 - q.2 ^ 2)
      by_cases hS : Real.smoothTransition (2 - (q.1.im - c) ^ 2 - q.2 ^ 2) = 0
      · rw [hS]
        constructor <;> intro h1 <;> linarith
      · refine iff_of_false (fun h1 => ?_) fun h1 => ?_ <;>
          exact hq (mem_closedBall_of_smoothTransition hc hS (by linarith))
  · rw [mem_implant_of_notMem hp, hout' _ fun h1 => hp (image_subset_range _ _ h1)]

/-! ### The other two tubes -/

/-- A window about one of the two planes. -/
theorem exists_window_of_planes_two {Ω U : Set (ℂ × ℝ)} {f : ℂ × ℝ → ℂ × ℝ} (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes 2) {c : ℝ} (hc : c = 1 ∨ c = 2) : ∃ e, IsWindow Ω e ∧
      (∀ q, e q ∈ U ↔ q.2 = 0) ∧
        ∀ y t : ℝ, |t| ≤ 1 / 2 → e (y * Complex.I, t) = f ((c + t : ℝ) + y * Complex.I, 0) := by
  obtain ⟨σ, hσ, hσi, hσd, hσR, hσr⟩ :=
    exists_embedding_ball c (r := 1 / 2) (R := 1) (by norm_num) (by norm_num)
  have h1 := ComparisonTheorems.WehrliEmbedded.isWindow_prodMap (U := univ) (J := univ) (f := id)
    (g := fun t => σ (c + t)) contDiff_id (hσ.comp (contDiff_const.add contDiff_id)) injective_id
    (hσi.comp (add_right_injective c)) (fun z => by rw [fderiv_id]; exact bijective_id)
    (fun t => by rw [fderiv_comp_add_left]; exact hσd _) (subset_univ _) (subset_univ _)
  have h2 : IsWindow Ω (f ∘ swapAxes) := hf.comp_of_inverse swapAxes.contDiff swapAxes.contDiff
    swapAxes_swapAxes swapAxes_swapAxes
  refine ⟨_, ComparisonTheorems.WehrliEmbedded.isWindow_comp h1 (isOpen_univ.prod isOpen_univ)
    h2.contDiff.contDiffOn h2.injective.injOn (fun x _ => h2.bijective_fderiv x)
    fun x _ => h2.range_subset ⟨x, rfl⟩, fun q => ?_, fun y t ht => ?_⟩
  · have h3 : |σ (c + q.2) - c| < 1 := hσR ⟨_, rfl⟩
    have h4 : σ c = c := hσr c (by simp)
    have h5 : σ (c + q.2) = c ↔ q.2 = 0 :=
      ⟨fun h6 => by simpa using hσi (h6.trans h4.symm), fun h6 => by rw [h6, add_zero, h4]⟩
    rw [comp_apply, comp_apply, ← mem_preimage, h, mem_planes_two_iff_sq, ← h5, swapAxes_apply]
    obtain ⟨h6, h7⟩ := abs_lt.1 h3
    simp only [Prod.map_snd, Prod.map_fst, id_eq, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, sq_eq_one_iff]
    rcases hc with rfl | rfl
    · constructor
      · rintro (h8 | h8) <;> linarith
      · intro h8
        right
        linarith
    · constructor
      · rintro (h8 | h8) <;> linarith
      · intro h8
        left
        linarith
  · have h3 : σ (c + t) = c + t := hσr _ (by simpa using ht)
    simp only [comp_apply, swapAxes_apply, Prod.map_apply, h3, id_eq]
    simp

/-- A tube of the relation `4Tu` that joins one of the two planes with itself is a handle. -/
theorem isotopicIn_handledPlanes {Ω U : Set (ℂ × ℝ)} {f g : ℂ × ℝ → ℂ × ℝ} (hΩ : IsOpen Ω)
    (hs : ∀ p ∈ U ∩ Ω, IsSurfaceAt U p) (hf : IsWindow Ω f) (h : f ⁻¹' U = planes 2)
    (hg : IsWindow Ω g) (hgU : g ⁻¹' U = planes 2) {ε : ℝ} {j : ℕ}
    (hε : ε = 1 ∧ j = 0 ∨ ε = -1 ∧ j = 1)
    (hx : ∀ x : ℝ, |x - 3 / 2| ≤ 5 / 8 →
      g (x, 0) = f (fourSheets (⟨-2 * ε, ε * (x - 3 / 2)⟩, 0))) :
    IsotopicIn Ω (implant g U (tubedPlanes 2 0)) (implant f U (handledPlanes 2 j)) := by
  obtain ⟨hj, hjε, hε2, hεa⟩ : ((j : ℝ) + 1 = 1 ∨ (j : ℝ) + 1 = 2) ∧ 2 * ((j : ℝ) + 1) - 3 = -ε ∧
      ε ^ 2 = 1 ∧ |ε| = 1 := by
    rcases hε with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  -- the height of the arch
  set b : ℝ → ℝ := fun y => (3 + Real.sin (Real.arctan (-2 * ε)) * √(1 + y ^ 2)) / 2 - (j + 1)
    with hb
  have hbc : ContDiff ℝ ∞ b := ((contDiff_const.add (contDiff_const.mul
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun y => by positivity))).div_const 2).sub
      contDiff_const
  have hfour : ∀ y : ℝ, fourSheets (⟨-2 * ε, y⟩, 0) = ((j + 1 + b y : ℝ) + y * Complex.I, 0) :=
    fun y => by
      refine Prod.ext (Complex.ext ?_ ?_) rfl
      · simp [fourSheets, hb, -Complex.ofReal_sub, -Complex.ofReal_add]
      · simp [fourSheets]
  -- it is low, and it ends on the plane
  have hbX : ∀ y, ∃ X, 0 < -(ε * X) ∧ 5 * X ^ 2 = 4 * (1 + y ^ 2) ∧ 2 * b y = X + ε := fun y => by
    refine ⟨Real.sin (Real.arctan (-2 * ε)) * √(1 + y ^ 2), ?_, ?_, by simp only [hb]; linarith⟩
    · have h1 : -(ε * (Real.sin (Real.arctan (-2 * ε)) * √(1 + y ^ 2))) =
          2 * ε ^ 2 / √(1 + (-2 * ε) ^ 2) * √(1 + y ^ 2) := by
        rw [Real.sin_arctan]
        ring
      rw [h1, hε2]
      positivity
    · have h1 : √(1 + (-2 * ε) ^ 2) ^ 2 = 5 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, hε2]
        norm_num
      rw [Real.sin_arctan, mul_pow, div_pow, h1, Real.sq_sqrt (by positivity), mul_pow, hε2]
      ring
  have hb1 : ∀ y : ℝ, |y| ≤ 5 / 8 → |b y| ≤ 1 / 2 := fun y hy => by
    obtain ⟨X, h1, h2, h3⟩ := hbX y
    have h4 : y ^ 2 ≤ (5 / 8) ^ 2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
    have h5 : (ε * X) ^ 2 < 4 := by rw [mul_pow, hε2]; linarith
    have h6 : (2 * b y) ^ 2 ≤ 1 := by
      rw [h3]
      nlinarith
    exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have hb0 : ∀ y : ℝ, y ^ 2 = 1 / 4 → b y = 0 := fun y hy => by
    obtain ⟨X, h1, h2, h3⟩ := hbX y
    have h4 : (ε * X - 1) * (ε * X + 1) = 0 := by
      have : (ε * X) ^ 2 = 1 := by rw [mul_pow, hε2]; linarith
      linarith
    have h5 : ε * X + 1 = 0 := (mul_eq_zero.1 h4).resolve_left (by linarith)
    have h6 : X + ε = 0 := by linear_combination ε * h5 - X * hε2
    linarith
  obtain ⟨e, he, heU, hef⟩ := exists_window_of_planes_two hf h hj
  have hge : ∀ x : ℝ, |x - 3 / 2| ≤ 5 / 8 →
      g (x, 0) = e ((ε * (x - 3 / 2) : ℝ) * Complex.I, b (ε * (x - 3 / 2))) := fun x hx' => by
    rw [hx x hx', hfour, hef _ _ (hb1 _ (by rwa [abs_mul, hεa, one_mul]))]
  have harch := isotopicIn_arch (m := 1) (i := 0) (a := 0) he heU hg hgU one_pos contDiff_const hbc
    (by
      have h1 : IsOpen {x : ℝ | |x - 3 / 2| < 5 / 8} := isOpen_lt (by fun_prop) continuous_const
      have h2 : Icc (((0 : ℕ) : ℝ) + 1) ((0 : ℕ) + 2) ⊆ {x : ℝ | |x - 3 / 2| < 5 / 8} :=
        fun x hx => by
          rw [Nat.cast_zero, zero_add, zero_add] at hx
          rw [mem_ofPred_eq, abs_lt]
          constructor <;> linarith [hx.1, hx.2]
      filter_upwards [h1.mem_nhdsSet.2 h2] with x hx'
      exact ⟨ε * (x - 3 / 2), by rw [hge x (le_of_lt hx')]; simp⟩)
  refine harch.trans ?_
  obtain ⟨e₁, he₁, he₁0, he₁U, h₁⟩ := exists_planeWindow_handledPlanes hg hgU (i := 0) two_pos
  obtain ⟨e₂, he₂, he₂0, he₂U, h₂⟩ := exists_planeWindow_handledPlanes hf h (i := j)
    (by rcases hε with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)
  rw [← h₁, ← h₂]
  refine isotopicIn_implant_handle hΩ hs he₁ he₂ he₁U he₂U ?_
  -- both handles are on one plane
  have hγ : Continuous fun y : ℝ => e (y * Complex.I, 0) :=
    he.contDiff.continuous.comp (by fun_prop)
  refine (isPreconnected_range hγ).subset_connectedComponentIn ⟨ε * (1 - 3 / 2), ?_⟩ ?_ ⟨0, ?_⟩
  · have h1 := hge 1 (by rw [abs_le]; constructor <;> norm_num)
    rw [hb0 _ (by rw [mul_pow, hε2]; norm_num)] at h1
    simpa [he₁0] using h1.symm
  · rintro _ ⟨y, rfl⟩
    exact ⟨(heU _).2 rfl, he.range_subset ⟨_, rfl⟩⟩
  · simpa [he₂0] using hef 0 0 (by norm_num)

/-! ### The relation -/

namespace TubeTheory

variable {Ω U : Set (ℂ × ℝ)} {V : Type*} [AddCommGroup V] (L : TubeTheory Ω V)
  {f : ℂ × ℝ → ℂ × ℝ}

/-- The relation for two planes. -/
theorem cls_tube_add_cls_tube (hU : L.IsSurface U) (hf : IsWindow Ω f) (h : f ⁻¹' U = planes 2) :
    L.cls (implant f U (tubedPlanes 2 0)) + L.cls (implant f U (tubedPlanes 2 0)) =
      L.cls (implant f U (handledPlanes 2 0)) + L.cls (implant f U (handledPlanes 2 1)) := by
  have hw := isWindow_comp_fourSheets hf
  obtain ⟨g, hg⟩ := exists_fourTubeWindows (U := U) hw fun q _ => by
    rw [comp_apply, ← mem_preimage, h, fourSheets_mem_planes]
  choose hgw hgU hx hin hout using hg
  have hS := fun k => L.isSurface_implant_tubedPlanes hU (hgw k) (hgU k) one_lt_two
  have key := L.cls_fourTube (C := fun k => implant (g k) U (tubedPlanes 2 0)) (fun k => hS k) hw
    (fun k => hin k) fun k => (hout k).trans (hout 0).symm
  have hT := L.isSurface_implant_tubedPlanes hU hf h one_lt_two
  have h0 := L.cls_eq_of_isotopicIn (hS 0) hT
    (isotopicIn_implant_tube_of_forall hf h (c := 2) (by norm_num)
      (fun q hq => by simpa using hin 0 q hq) (hout 0))
  have h2 := L.cls_eq_of_isotopicIn (hS 2) hT
    (isotopicIn_implant_tube_of_forall hf h (c := -2) (by norm_num) (fun q hq => by
      have h1 := hin 2 (-q.1, q.2) (by simpa [Prod.norm_def] using hq)
      have h2 : (-q.1.im - 2) ^ 2 = (q.1.im - -2) ^ 2 := by ring
      simpa [h2] using h1) (hout 2))
  have h1 := L.cls_eq_of_isotopicIn (hS 1) (L.isSurface_implant_handledPlanes hU hf h two_pos)
    (isotopicIn_handledPlanes L.isOpen (L.isSurfaceAt hU) hf h (hgw 1) (hgU 1) (Or.inl ⟨rfl, rfl⟩)
      fun x hx' => by
        rw [hx 1 x hx', comp_apply]
        refine congrArg (fun z => f (fourSheets (z, 0))) (Complex.ext ?_ ?_) <;> simp)
  have h3 := L.cls_eq_of_isotopicIn (hS 3) (L.isSurface_implant_handledPlanes hU hf h one_lt_two)
    (isotopicIn_handledPlanes L.isOpen (L.isSurfaceAt hU) hf h (hgw 3) (hgU 3) (Or.inr ⟨rfl, rfl⟩)
      fun x hx' => by
        rw [hx 3 x hx', comp_apply]
        refine congrArg (fun z => f (fourSheets (z, 0))) (Complex.ext ?_ ?_) <;>
          simp [Complex.I_pow_three])
  rw [← h1, ← h3]
  nth_rw 1 [← h0]
  rw [← h2]
  exact key

/-- **The four-tube relation with two sheets.**  Twice a surface with a tube between two consecutive
planes of the window of a line is the sum of the two surfaces with a small handle on one of the
planes. -/
theorem cls_tubedPlanes_add_self {m i : ℕ} (hU : L.IsSurface U) (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes (m + 1)) (hi : i < m) :
    L.cls (implant f U (tubedPlanes (m + 1) i)) + L.cls (implant f U (tubedPlanes (m + 1) i)) =
      L.cls (implant f U (handledPlanes (m + 1) i)) +
        L.cls (implant f U (handledPlanes (m + 1) (i + 1))) := by
  obtain ⟨g, hg, hgU, -, hT, hH⟩ := exists_partWindow hf h (j := i) (n := 1) hi
  rw [← add_zero i, ← hT 0 one_pos, ← hH 0 zero_le_one, add_zero, ← hH 1 le_rfl]
  exact L.cls_tube_add_cls_tube hU hg hgU

end TubeTheory

end RefinedNotions.EmbeddedLocal
