/-
The double of a disc with round holes is a smooth surface.
-/
import Canon.Lemmas.Surface.RoundDouble
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Bordism.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The double of a disc with round holes is a smooth surface

The double of the unit disc with pairwise disjoint round holes is the set
`z² = (1 - ‖w‖²) ∏ i, (‖w - a i‖² - r i²)` of points `(w, z)` of space.  The derivative of the
function that cuts it out does not vanish on it, so it is a closed surface, smooth in space and
oriented by the gradient.

## Main definitions and statements

* `Checks.RoundHoles.isRegularLevelSet_doubleSet`, `Checks.RoundHoles.fderiv_roundProfile_ne_zero`
* `Checks.RoundHoles.levelSurface`: the closed oriented surface of a compact regular level set.
* `Checks.RoundHoles.mfderiv_ne_zero_of_deriv`: velocities of curves, read in space.
-/

open Set Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace Checks.RoundHoles

open Surface

/-- The projection of space to the plane of the first two coordinates. -/
def floor : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1]

/-- The projection of a point keeps the first two coordinates. -/
theorem floor_apply (q : EuclideanSpace ℝ (Fin 3)) : floor q = !₂[q 0, q 1] := by
  ext i
  fin_cases i <;> rfl

/-- The function of which the double of the set `Φ ≥ 0` is the zero set. -/
def defect (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  q 2 ^ 2 - Φ (floor q)

/-- The derivative of the function that cuts out the double. -/
theorem hasFDerivAt_defect {Φ : EuclideanSpace ℝ (Fin 2) → ℝ} (q : EuclideanSpace ℝ (Fin 3))
    (hΦ : DifferentiableAt ℝ Φ (floor q)) :
    HasFDerivAt (defect Φ) ((2 * q 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) -
      (fderiv ℝ Φ (floor q)).comp floor) q := by
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have h' : HasFDerivAt (fun q => Φ (floor q)) ((fderiv ℝ Φ (floor q)).comp floor) q :=
    hΦ.hasFDerivAt.comp q floor.hasFDerivAt
  have h := (h2.pow 2).fun_sub h'
  simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat] at h
  exact h

/-- The double of the set where a smooth function of the plane is not negative is a regular level
set when the derivative does not vanish at the zeros of the function. -/
theorem isRegularLevelSet_doubleSet {Φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (h0 : ∀ w, Φ w = 0 → fderiv ℝ Φ w ≠ 0) : IsRegularLevelSet (doubleSet Φ) (defect Φ) where
  mem_iff q := by
    rw [defect, floor_apply, sub_eq_zero]
    rfl
  contDiff := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2).sub
    (hΦ.comp floor.contDiff)
  fderiv_ne_zero q hq h := by
    rw [(hasFDerivAt_defect q (hΦ.differentiable (by simp) _)).fderiv] at h
    have hv := fun v => DFunLike.congr_fun h v
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
      PiLp.proj_apply, smul_eq_mul] at hv
    have hz : q 2 = 0 := by
      have := hv !₂[0, 0, 1]
      have e : floor !₂[0, 0, 1] = 0 := by
        rw [floor_apply]
        ext i
        fin_cases i <;> simp
      rw [e, map_zero] at this
      simpa using this
    refine h0 (floor q) ?_ ?_
    · have : q 2 ^ 2 = Φ !₂[q 0, q 1] := hq
      rw [floor_apply, ← this, hz]
      norm_num
    · ext w
      have := hv !₂[w 0, w 1, 0]
      have e : floor !₂[w 0, w 1, 0] = w := by
        rw [floor_apply]
        ext i
        fin_cases i <;> simp
      rw [e, hz] at this
      simpa using this

/-- The derivative of the squared distance from a point, less a positive constant, does not vanish
where the difference is zero. -/
theorem fderiv_norm_sq_sub_ne_zero {a w : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc : 0 < c)
    (h : ‖w - a‖ ^ 2 - c = 0) : fderiv ℝ (fun w => ‖w - a‖ ^ 2 - c) w ≠ 0 := by
  have h1 : HasFDerivAt (fun w => ‖w - a‖ ^ 2 - c) (2 • innerSL ℝ (w - a)) w := by
    simpa using ((hasStrictFDerivAt_norm_sq (w - a)).hasFDerivAt.comp w
      ((hasFDerivAt_id w).sub_const a)).sub_const c
  rw [h1.fderiv]
  intro h0
  have h2 := DFunLike.congr_fun h0 (w - a)
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply,
    nsmul_eq_mul, Nat.cast_ofNat] at h2
  linarith

/-- At a zero of the first factor where the second is not zero, the derivative of a product does
not vanish when that of the first factor does not. -/
theorem fderiv_mul_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f h : E → ℝ}
    {w : E} (hf : DifferentiableAt ℝ f w) (hh : DifferentiableAt ℝ h w) (h0 : f w = 0)
    (h1 : h w ≠ 0) (hf' : fderiv ℝ f w ≠ 0) : fderiv ℝ (fun x => f x * h x) w ≠ 0 := by
  rw [fderiv_fun_mul hf hh, h0, zero_smul, zero_add]
  exact smul_ne_zero h1 hf'

section Round

variable {g : ℕ} {a : Fin g → EuclideanSpace ℝ (Fin 2)} {r : Fin g → ℝ}

/-- The profile of a round-holed disc is smooth. -/
theorem contDiff_roundProfile : ContDiff ℝ ∞ (roundProfile a r) := by
  unfold roundProfile
  have h : ∀ b : EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ fun w => ‖w - b‖ ^ 2 := fun b =>
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact (contDiff_const.sub (contDiff_id.norm_sq ℝ)).mul
    (contDiff_prod fun i _ => (h (a i)).sub contDiff_const)

/-- **The derivative of the profile of a round-holed disc does not vanish at its zeros.** -/
theorem fderiv_roundProfile_ne_zero (hr : ∀ i, 0 < r i) (hin : ∀ i, ‖a i‖ + r i < 1)
    (hdisj : Pairwise fun i j => r i + r j < dist (a i) (a j)) {w : EuclideanSpace ℝ (Fin 2)}
    (h : roundProfile a r w = 0) : fderiv ℝ (roundProfile a r) w ≠ 0 := by
  have hc : ∀ (b : EuclideanSpace ℝ (Fin 2)) (c : ℝ), ContDiff ℝ 1 fun w => ‖w - b‖ ^ 2 - c :=
    fun b c => ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const
  have hd := fun b c => (hc b c).differentiable one_ne_zero
  have hd' : Differentiable ℝ fun w : EuclideanSpace ℝ (Fin 2) => 1 - ‖w‖ ^ 2 :=
    (contDiff_const.sub (contDiff_id.norm_sq ℝ (n := 1))).differentiable one_ne_zero
  have hp : ∀ s : Finset (Fin g), Differentiable ℝ fun w => ∏ i ∈ s, (‖w - a i‖ ^ 2 - r i ^ 2) :=
    fun s => (contDiff_prod fun i _ => hc (a i) _).differentiable one_ne_zero
  rcases mul_eq_zero.1 h with h1 | h1
  · refine fderiv_mul_ne_zero (hd' w) (hp _ w) h1 (Finset.prod_ne_zero_iff.2 fun i _ hi =>
      (one_sub_norm_sq_pos hr hin hi.le).ne' h1) ?_
    have h2 := fderiv_norm_sq_sub_ne_zero (a := 0) (w := w) one_pos (by simp; linarith)
    intro h3
    apply h2
    have e : (fun w : EuclideanSpace ℝ (Fin 2) => ‖w - 0‖ ^ 2 - 1) = fun w => -(1 - ‖w‖ ^ 2) := by
      funext w
      rw [sub_zero]
      ring
    rw [e, fderiv_fun_neg, h3, neg_zero]
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h1
    have e : roundProfile a r = fun w => (‖w - a i‖ ^ 2 - r i ^ 2) *
        ((1 - ‖w‖ ^ 2) * ∏ j ∈ Finset.univ.erase i, (‖w - a j‖ ^ 2 - r j ^ 2)) := by
      funext w
      rw [roundProfile, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      ring
    rw [e]
    refine fderiv_mul_ne_zero (hd _ _ w) ((hd' w).fun_mul (hp _ w)) hi (mul_ne_zero
      (one_sub_norm_sq_pos hr hin hi.le).ne' (Finset.prod_ne_zero_iff.2 fun j hj => ?_))
      (fderiv_norm_sq_sub_ne_zero (pow_pos (hr i) 2) hi)
    exact (norm_sq_sub_sq_pos hr hdisj (Finset.ne_of_mem_erase hj).symm hi.le).ne'

end Round

section LevelSurface

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {G : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The surface of a compact regular level set of space, oriented by the gradient of the function:
a pair of tangent vectors is positive when with the gradient before it is a positive frame. -/
def levelSurface (h : IsRegularLevelSet S G) (hS : IsCompact S) :
    BordismB.ClosedOrientedManifold 2 :=
  letI := h.chartedSpace finrank_euclidean_three
  haveI := h.isManifold finrank_euclidean_three
  { carrier := S
    compactSpace := isCompact_iff_compactSpace.1 hS
    orientation := Manifold.Orientation.ofTransverse euclideanBasisThree
      (N := fun x => gradient G (x : EuclideanSpace ℝ (Fin 3)))
      ((h.contMDiff_val finrank_euclidean_three).of_le (by simp))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
        ((h.contDiff.continuous_fderiv (by simp)).comp continuous_subtype_val))
      (h.injective_mfderiv_val finrank_euclidean_three) (by
        rintro x ⟨v, hv⟩
        have h1 := h.fderiv_mfderiv_val finrank_euclidean_three x v
        rw [hv] at h1
        have h2 : inner ℝ (gradient G (x : EuclideanSpace ℝ (Fin 3))) (gradient G x) = 0 := by
          rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]
        rw [inner_self_eq_zero, gradient, map_eq_zero_iff _ (LinearIsometryEquiv.injective _)] at h2
        exact h.fderiv_ne_zero x x.2 h2) }

/-- The velocity of a curve of a regular level set does not vanish when it does not vanish in
space. -/
theorem mfderiv_ne_zero_of_deriv (h : IsRegularLevelSet S G) {f : ℝ → S}
    (hf : ContDiff ℝ ∞ fun t => (f t : EuclideanSpace ℝ (Fin 3))) {t : ℝ}
    (ht : deriv (fun t => (f t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) :
    letI := h.chartedSpace finrank_euclidean_three
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f t (1 : ℝ) ≠ 0 := by
  let _ := h.chartedSpace finrank_euclidean_three
  intro h0
  have h1 := mfderiv_comp t
    (((h.contMDiff_val finrank_euclidean_three) (f t)).mdifferentiableAt (by simp))
    ((h.contMDiff_of_comp_val finrank_euclidean_three hf.contMDiff t).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h1
  exact ht ((DFunLike.congr_fun h1 (1 : ℝ)).trans ((congrArg
    (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val (f t)) h0).trans (map_zero _)))

end LevelSurface

end Checks.RoundHoles
