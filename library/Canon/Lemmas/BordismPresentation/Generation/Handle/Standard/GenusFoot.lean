/-
The feet of the standard handle of index one which adds a genus.
-/
import Canon.Bordism.Circle
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.Circles
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfLineProd
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The feet of the genus handle

The feet lie in the cylinder over the circle, about the two points over `± i` at the middle
height: each is a plane `z ↦ (1 / 2 + σ (z 1) / 6, direction of 3 (z 0) ± i)` for the profile
`σ t = t / √(1 + t²)`.  The closed unit disc of such a plane is cut out over the direction of
`3 u ± i`, `|u| ≤ 1`, by `|r - 1 / 2| ≤ √(1 - u²) / (6 √(2 - u²))`.

## Main definitions

* `BordismPresentation.Generation.footDir`: the direction of `3 u ± i`.
* `BordismPresentation.Generation.genusFoot`: the two planes.

## Main results

* `isLocalDiffeomorph_genusFoot`, `injective_uncurry_genusFoot`: they are two disjoint planes.
* `exists_footReparam`: their unit discs read with the width of the interval over each direction.
* `exists_footWeight`: a weight whose pinched squares have these intervals on top.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric BordismB Real

noncomputable section

namespace BordismPresentation.Generation

/-- The sign of a foot: `1` for the foot `true`, `-1` for the foot `false`. -/
def footSign (i : Bool) : ℝ := cond i 1 (-1)

/-- The direction of `3 u + i` for the foot `true`, of `3 u - i` for the foot `false`. -/
def footDir (i : Bool) (u : ℝ) : Circle := Circle.exp (footSign i * (π / 2 - arctan (3 * u)))

/-- The profile of a foot across the height. -/
private def footHeight (t : ℝ) : ℝ := 1 / 2 + t / √(1 + t ^ 2) / 6

/-- The two planes of the feet in the cylinder over the circle. -/
def genusFoot (i : Bool) (z : EuclideanSpace ℝ (Fin 2)) :
    (BordismB.cylinder circle).carrier :=
  (cylinderDiffeomorph circle).symm
    (projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + z 1 / √(1 + z 1 ^ 2) / 6), footDir i (z 0))

/-- The direction is the normalisation of `3 u ± i`. -/
theorem coe_footDir (i : Bool) (u : ℝ) : (footDir i u : ℂ) =
    (√(1 + (3 * u) ^ 2))⁻¹ • (((3 * u : ℝ) : ℂ) + (footSign i : ℂ) * Complex.I) := by
  have hc : cos (footSign i * (π / 2 - arctan (3 * u))) =
      (√(1 + (3 * u) ^ 2))⁻¹ * (3 * u) := by
    rw [← div_eq_inv_mul, ← sin_arctan, ← cos_pi_div_two_sub]
    cases i
    · rw [show footSign false = -1 from rfl, neg_one_mul, cos_neg]
    · rw [show footSign true = 1 from rfl, one_mul]
  have hs : sin (footSign i * (π / 2 - arctan (3 * u))) =
      (√(1 + (3 * u) ^ 2))⁻¹ * footSign i := by
    rw [← one_div, mul_comm (1 / _) (footSign i), ← cos_arctan, ← sin_pi_div_two_sub]
    cases i
    · rw [show footSign false = -1 from rfl, neg_one_mul, sin_neg, neg_one_mul]
    · rw [show footSign true = 1 from rfl, one_mul, one_mul]
  rw [footDir, Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, hc]; simp
  · rw [Complex.exp_ofReal_mul_I_im, hs]; simp

/-- A nonnegative multiple of a point of the circle on the line of a flat side of the stadium
gives the direction. -/
theorem eq_footDir {i : Bool} {u k : ℝ} {x : Circle} (hk : 0 ≤ k)
    (h : k • (x : ℂ) = ((u / 4 : ℝ) : ℂ) + ((footSign i / 12 : ℝ) : ℂ) * Complex.I) :
    x = footDir i u := by
  set c := √(1 + (3 * u) ^ 2) / 12 with hc
  have hs : 0 < √(1 + (3 * u) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hcp : 0 < c := by rw [hc]; positivity
  have e : k • (x : ℂ) = c • (footDir i u : ℂ) := by
    rw [h, coe_footDir, smul_smul, hc]
    rw [show √(1 + (3 * u) ^ 2) / 12 * (√(1 + (3 * u) ^ 2))⁻¹ = 1 / 12 by field_simp]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hkc : k = c := by
    have := congrArg (fun z : ℂ => ‖z‖) e
    simp only [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg hk,
      abs_of_pos hcp] at this
    exact this
  exact Circle.coe_injective (smul_right_injective ℂ hcp.ne' (hkc ▸ e))

/-- The profile takes its values strictly between one third and two thirds. -/
private theorem footHeight_mem (t : ℝ) : footHeight t ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
  have hs : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h : |t / √(1 + t ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos hs, div_lt_one hs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  constructor <;> unfold footHeight <;> linarith [(abs_lt.1 h).1, (abs_lt.1 h).2]

/-- The inverse of the profile. -/
private def footHeightInv (r : ℝ) : ℝ := (6 * r - 3) / √(1 - (6 * r - 3) ^ 2)

private theorem footHeightInv_footHeight (t : ℝ) : footHeightInv (footHeight t) = t := by
  have hs : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e : 6 * footHeight t - 3 = t / √(1 + t ^ 2) := by rw [footHeight]; ring
  have e' : 1 - (t / √(1 + t ^ 2)) ^ 2 = (√(1 + t ^ 2))⁻¹ ^ 2 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + t ^ 2 by positivity)
    field_simp
    linarith
  rw [footHeightInv, e, e', Real.sqrt_sq (inv_nonneg.2 hs.le)]
  field_simp

private theorem footHeight_footHeightInv {r : ℝ} (hr : r ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
    footHeight (footHeightInv r) = r := by
  have hp : 0 < 1 - (6 * r - 3) ^ 2 := by nlinarith [hr.1, hr.2]
  have hs := Real.sqrt_pos.2 hp
  have e : 1 + footHeightInv r ^ 2 = (√(1 - (6 * r - 3) ^ 2))⁻¹ ^ 2 := by
    have h2 := Real.sq_sqrt hp.le
    rw [footHeightInv]
    field_simp
    linarith
  rw [footHeight, e, Real.sqrt_sq (inv_nonneg.2 hs.le), footHeightInv]
  field_simp
  ring

/-- The angle of a foot, as a diffeomorphism of the line onto an interval. -/
private theorem isLocalDiffeomorph_footAngle (i : Bool) : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
    fun u => footSign i * (π / 2 - arctan (3 * u)) := by
  have hs : footSign i * footSign i = 1 := by cases i <;> simp [footSign]
  let D : Set ℝ := {y | footSign i * y ∈ Ioo 0 π}
  have hD : IsOpen D := isOpen_Ioo.preimage (continuous_const.mul continuous_id)
  let P : PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
    { toFun := fun u => footSign i * (π / 2 - arctan (3 * u))
      invFun := fun y => tan (π / 2 - footSign i * y) / 3
      source := univ
      target := D
      map_source' := fun u _ => by
        show footSign i * _ ∈ Ioo 0 π
        rw [← mul_assoc, hs, one_mul]
        constructor <;> linarith [arctan_lt_pi_div_two (3 * u), neg_pi_div_two_lt_arctan (3 * u)]
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun u _ => by
        show tan _ / 3 = u
        rw [← mul_assoc, hs, one_mul, sub_sub_cancel, tan_arctan]
        ring
      right_inv' := fun y hy => by
        show footSign i * _ = y
        rw [mul_div_cancel₀ _ three_ne_zero, arctan_tan (by linarith [hy.2]) (by linarith [hy.1]),
          sub_sub_cancel, ← mul_assoc, hs, one_mul]
      open_source := isOpen_univ
      open_target := hD
      contMDiffOn_toFun := (contDiff_const.mul (contDiff_const.sub
        (contDiff_arctan.comp (contDiff_const.mul contDiff_id)))).contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        refine contMDiffOn_iff_contDiffOn.2 fun y hy => ContDiffAt.contDiffWithinAt ?_
        have hc : cos (π / 2 - footSign i * y) ≠ 0 :=
          (cos_pos_of_mem_Ioo ⟨by linarith [hy.2], by linarith [hy.1]⟩).ne'
        exact ((contDiffAt_tan.2 hc).comp y
          (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))).div_const _ }
  exact fun u => ⟨P, mem_univ u, fun _ _ => rfl⟩

/-- **The feet are planes.** -/
theorem isLocalDiffeomorph_genusFoot (i : Bool) :
    IsLocalDiffeomorph (𝓡 2) (𝓡∂ (1 + 1)) ∞ (genusFoot i) := by
  intro z
  let L := ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  have h1 : IsLocalDiffeomorphAt (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : EuclideanSpace ℝ (Fin 2) => (z 1, z 0)) z := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact L.toDiffeomorph.isLocalDiffeomorph z
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one (footHeight (id p.1)), p.2)) (z 1, z 0) :=
    Manifold.isRealCoord_real.isLocalDiffeomorphAt_prod Manifold.isRealCoord_Icc isOpen_univ
      isOpen_Ioo (φ := footHeight) (ψ := footHeightInv)
      ((contDiff_const.add (((contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt
        fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne')
        fun t => (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + t ^ 2)).ne')).div_const
          6)).contDiffOn)
      (fun r hr => by
        have hp : 0 < 1 - (6 * r - 3) ^ 2 := by nlinarith [hr.1, hr.2]
        refine ContDiffAt.contDiffWithinAt ?_
        exact ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).div
          (ContDiffAt.sqrt (contDiffAt_const.sub
            (((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).pow 2)) hp.ne')
          (Real.sqrt_pos.2 hp).ne')
      (fun t _ _ => ⟨footHeight_mem t, Ioo_subset_Icc_self
        (Ioo_subset_Ioo (by norm_num) (by norm_num) (footHeight_mem t))⟩)
      (fun _ _ _ => ⟨mem_univ _, mem_univ _⟩)
      (fun t _ _ => footHeightInv_footHeight t)
      (fun r hr _ => footHeight_footHeightInv hr) (mem_univ _)
  have h3 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (footDir i))
      (projIcc (0 : ℝ) 1 zero_le_one (footHeight (z 1)), z 0) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph _)
      (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_footAngle i _)
        (Manifold.isLocalDiffeomorph_circleExp _))
  exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _ h1 h2) h3)
    ((cylinderDiffeomorph circle).symm.isLocalDiffeomorph _)

/-- The feet miss the two ends of the cylinder. -/
theorem genusFoot_notMem_ends (i : Bool) (z : EuclideanSpace ℝ (Fin 2)) :
    genusFoot i z ∉ (BordismB.cylinder circle).inCollar '' {p | p.1.1 0 = 0} ∧
      genusFoot i z ∉ (BordismB.cylinder circle).outCollar '' {p | p.1.1 0 = 0} := by
  have hm : ((cylinderDiffeomorph circle (genusFoot i z)).1 : ℝ) = footHeight (z 1) := by
    rw [genusFoot, Diffeomorph.apply_symm_apply]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one
      (Ioo_subset_Icc_self (Ioo_subset_Ioo (by norm_num) (by norm_num) (footHeight_mem (z 1)))))
  constructor <;> rintro ⟨p, hp, e⟩
  · have h0 : ((cylinderInCollar circle.carrier p).1 : ℝ) = 0 := by
      rw [cylinderInCollar_fst, show Manifold.halfLineCoord p.1 = 0 from hp]
      simp [collarProfile]
    have e' : ((cylinderInCollar circle.carrier p).1 : ℝ) = footHeight (z 1) :=
      (congrArg (fun x => ((cylinderDiffeomorph circle x).1 : ℝ)) e).trans hm
    linarith [(footHeight_mem (z 1)).1]
  · have h0 : ((cylinderOutCollar circle.carrier p).1 : ℝ) = 1 := by
      rw [cylinderOutCollar_fst, show Manifold.halfLineCoord p.1 = 0 from hp]
      simp [collarProfile]
    have e' : ((cylinderOutCollar circle.carrier p).1 : ℝ) = footHeight (z 1) :=
      (congrArg (fun x => ((cylinderDiffeomorph circle x).1 : ℝ)) e).trans hm
    linarith [(footHeight_mem (z 1)).2]

/-- **The feet are disjoint and embedded.** -/
theorem injective_uncurry_genusFoot : Injective (uncurry genusFoot) := by
  rintro ⟨i, z⟩ ⟨j, z'⟩ h
  obtain ⟨hr, hd⟩ := Prod.ext_iff.1 ((cylinderDiffeomorph circle).symm.injective h)
  have hm : ∀ t, footHeight t ∈ Icc (0 : ℝ) 1 := fun t =>
    Ioo_subset_Icc_self (Ioo_subset_Ioo (by norm_num) (by norm_num) (footHeight_mem t))
  have h1 : z 1 = z' 1 := by
    have e := congrArg Subtype.val hr
    change (projIcc (0 : ℝ) 1 zero_le_one (footHeight (z 1)) : ℝ) =
      projIcc (0 : ℝ) 1 zero_le_one (footHeight (z' 1)) at e
    rw [projIcc_of_mem _ (hm _), projIcc_of_mem _ (hm _)] at e
    exact (footHeightInv_footHeight _).symm.trans
      ((congrArg footHeightInv e).trans (footHeightInv_footHeight _))
  have e : (footDir i (z 0) : ℂ) = footDir j (z' 0) := congrArg Subtype.val hd
  rw [coe_footDir, coe_footDir] at e
  have hre := congrArg Complex.re e
  have him := congrArg Complex.im e
  simp at hre him
  have ha : 0 < (√(1 + (3 * z 0) ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hb : 0 < (√(1 + (3 * z' 0) ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  obtain rfl : i = j := by
    cases i <;> cases j <;> simp [footSign] at him <;> first | rfl | (exfalso; linarith)
  have hab : (√(1 + (3 * z 0) ^ 2))⁻¹ = (√(1 + (3 * z' 0) ^ 2))⁻¹ := by
    cases i <;> simp [footSign] at him <;> rw [him]
  have h0 : z 0 = z' 0 := by
    rw [hab] at hre
    linarith [mul_left_cancel₀ hb.ne' hre]
  exact Prod.ext rfl (PiLp.ext fun k => by fin_cases k <;> assumption)

/-- The point of the pinched disc read by a foot: the closed disc is carried to itself, keeping
the first coordinate and fixing the circle, so that the height of the foot becomes the second
coordinate over `√(2 - u²)`. -/
theorem exists_footReparam :
    ∃ H : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      Bijective H ∧ (∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 → H z = z) ∧
      ∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (H z : EuclideanSpace ℝ (Fin 2)) 0 = (z : EuclideanSpace ℝ (Fin 2)) 0 ∧
        (H z : EuclideanSpace ℝ (Fin 2)) 1 / √(2 - (z : EuclideanSpace ℝ (Fin 2)) 0 ^ 2) =
          (z : EuclideanSpace ℝ (Fin 2)) 1 / √(1 + (z : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) := by
  have hn : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 1 ↔ v 0 ^ 2 + v 1 ^ 2 ≤ 1 := fun v => by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simp [Fin.sum_univ_two]
  have hn1 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := fun v => by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_two]
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z =>
    !₂[z 0, z 1 * (√(2 - z 0 ^ 2) / √(1 + z 1 ^ 2))]
  have hp : ∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (z : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (z : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 ≤ 1 :=
    fun z => (hn _).1 (mem_closedBall_zero_iff.1 z.2)
  have hm : ∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      h z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => by
    rw [mem_closedBall_zero_iff, hn]
    simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hz := hp z
    generalize (z : EuclideanSpace ℝ (Fin 2)) 0 = a at hz ⊢
    generalize (z : EuclideanSpace ℝ (Fin 2)) 1 = b at hz ⊢
    rw [mul_pow, div_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by positivity)]
    have : b ^ 2 * ((2 - a ^ 2) / (1 + b ^ 2)) ≤ 1 - a ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hc : Continuous fun z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => h z := by
    have hd : Continuous fun z : EuclideanSpace ℝ (Fin 2) => √(2 - z 0 ^ 2) / √(1 + z 1 ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) fun z =>
        (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + z 1 ^ 2)).ne'
    fun_prop
  let H : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨fun z => ⟨h z, hm z⟩, hc.subtype_mk _⟩
  have h0 : ∀ z, (H z : EuclideanSpace ℝ (Fin 2)) 0 = (z : EuclideanSpace ℝ (Fin 2)) 0 :=
    fun z => by simp [H, h]
  have h1 : ∀ z, (H z : EuclideanSpace ℝ (Fin 2)) 1 / √(2 - (z : EuclideanSpace ℝ (Fin 2)) 0 ^ 2) =
      (z : EuclideanSpace ℝ (Fin 2)) 1 / √(1 + (z : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) := fun z => by
    have hs : √(2 - (z : EuclideanSpace ℝ (Fin 2)) 0 ^ 2) ≠ 0 :=
      (Real.sqrt_pos.2 (by nlinarith [hp z])).ne'
    simp only [H, h, ContinuousMap.coe_mk, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    field_simp
  refine ⟨H, ⟨fun z z' e => ?_, fun v => ?_⟩, fun z hz => ?_, fun z => ⟨h0 z, h1 z⟩⟩
  · have a0 := h0 z
    rw [e, h0] at a0
    have a1 := h1 z
    rw [e, ← a0, h1] at a1
    refine Subtype.ext (PiLp.ext fun k => ?_)
    fin_cases k
    · exact a0.symm
    · refine (footHeightInv_footHeight _).symm.trans ((congrArg footHeightInv ?_).trans
        (footHeightInv_footHeight _))
      exact congrArg (fun r => 1 / 2 + r / 6) a1.symm
  · have hv := hp v
    set a := (v : EuclideanSpace ℝ (Fin 2)) 0
    set b := (v : EuclideanSpace ℝ (Fin 2)) 1
    have hd : 0 < 2 - a ^ 2 - b ^ 2 := by linarith
    set t := b / √(2 - a ^ 2 - b ^ 2) with ht
    have ht2 : t ^ 2 = b ^ 2 / (2 - a ^ 2 - b ^ 2) := by rw [ht, div_pow, Real.sq_sqrt hd.le]
    have htb : t ^ 2 ≤ b ^ 2 := ht2 ▸ div_le_self (sq_nonneg b) (by linarith)
    refine ⟨⟨!₂[a, t], mem_closedBall_zero_iff.2 ((hn _).2 (by simp; linarith))⟩,
      Subtype.ext (PiLp.ext fun k => ?_)⟩
    fin_cases k
    · simp [H, h, a]
    · have hst : √(2 - a ^ 2) / √(1 + t ^ 2) = √(2 - a ^ 2 - b ^ 2) := by
        rw [ht2, ← Real.sqrt_div (by nlinarith)]
        congr 1
        field_simp
        ring
      simp only [H, h, ContinuousMap.coe_mk, Fin.mk_one, PiLp.toLp_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [hst, ht, div_mul_cancel₀ _ (Real.sqrt_pos.2 hd).ne']
  · refine Subtype.ext (PiLp.ext fun k => ?_)
    fin_cases k
    · exact h0 z
    · have e := (hn1 _).1 hz
      simp only [H, h, ContinuousMap.coe_mk, Fin.mk_one, PiLp.toLp_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [show 2 - (z : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 =
          1 + (z : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 by linarith,
        div_self (Real.sqrt_pos.2 (by positivity)).ne', mul_one]

/-- **The weight of the feet.**  A weight is changed, keeping its zeros, so that where it was
`1 - |u|` the pinched square has the interval of the foot over the direction of `u` on top. -/
theorem exists_footWeight {X : Type*} [TopologicalSpace X] (f : C(X, I)) : ∃ f' : C(X, I),
    (∀ x, (f' x : ℝ) = 0 ↔ (f x : ℝ) = 0) ∧ ∀ x (u θ : ℝ), |u| = 1 - f x →
      (1 + f' x * θ) / (2 + f' x) = 1 / 2 + (2 * θ - 1) * √(1 - u ^ 2) / √(2 - u ^ 2) / 6 := by
  let g : X → ℝ := fun x => (f x : ℝ) * (2 - f x)
  have hg : ∀ x, 0 ≤ g x := fun x => mul_nonneg (f x).2.1 (by linarith [(f x).2.2])
  let A : X → ℝ := fun x => √(g x) / √(1 + g x) / 6
  have hs : ∀ x, 0 < √(1 + g x) := fun x => Real.sqrt_pos.2 (by linarith [hg x])
  have hA : ∀ x, A x ∈ Icc (0 : ℝ) (1 / 6) := fun x => by
    refine ⟨by have := hs x; positivity, ?_⟩
    have : √(g x) / √(1 + g x) ≤ 1 :=
      (div_le_one (hs x)).2 (Real.sqrt_le_sqrt (by linarith))
    simp only [A]; linarith
  have hd : ∀ x, 0 < 1 - 2 * A x := fun x => by linarith [(hA x).2]
  have hAc : Continuous A := by
    have : Continuous g := by fun_prop
    exact (Continuous.div (by fun_prop) (by fun_prop) fun x => (hs x).ne').div_const 6
  let f' : C(X, I) := ⟨fun x => ⟨4 * A x / (1 - 2 * A x),
    div_nonneg (by linarith [(hA x).1]) (hd x).le,
    (div_le_one (hd x)).2 (by linarith [(hA x).2])⟩,
    ((continuous_const.mul hAc).div (continuous_const.sub (continuous_const.mul hAc))
      fun x => (hd x).ne').subtype_mk _⟩
  refine ⟨f', fun x => ?_, fun x u θ hu => ?_⟩
  · show 4 * A x / (1 - 2 * A x) = 0 ↔ _
    rw [div_eq_zero_iff, or_iff_left (hd x).ne', mul_eq_zero, or_iff_right four_ne_zero]
    simp only [A, div_eq_zero_iff, or_iff_left (hs x).ne', Real.sqrt_eq_zero (hg x), g,
      mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      exacts [h, absurd h (by linarith [(f x).2.2]), absurd h (by norm_num)]
    · exact fun h => .inl (.inl h)
  · have e : g x = 1 - u ^ 2 := by
      simp only [g]; rw [← sq_abs, hu]; ring
    have e2 : (2 : ℝ) - u ^ 2 = 1 + g x := by rw [e]; ring
    rw [← e, e2]
    show (1 + 4 * A x / (1 - 2 * A x) * θ) / (2 + 4 * A x / (1 - 2 * A x)) = _
    rw [show (2 * θ - 1) * √(g x) / √(1 + g x) / 6 = (2 * θ - 1) * A x by simp only [A]; ring]
    have hd' := (hd x).ne'
    rw [show 2 + 4 * A x / (1 - 2 * A x) = 2 / (1 - 2 * A x) by
        rw [eq_div_iff hd', add_mul, div_mul_cancel₀ _ hd']; ring,
      show 1 + 4 * A x / (1 - 2 * A x) * θ = (1 - 2 * A x + 4 * A x * θ) / (1 - 2 * A x) by
        rw [eq_div_iff hd', add_mul, mul_right_comm, div_mul_cancel₀ _ hd']; ring,
      div_div_div_cancel_right₀ hd']
    ring

end BordismPresentation.Generation
