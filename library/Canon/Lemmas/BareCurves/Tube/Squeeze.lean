/-
Lemmas only: squeezing the thickened annulus in itself does not change the classes of links.
-/
import Canon.Lemmas.BareCurves.Tube.Model
import Canon.Lemmas.Homfly.Annulus.Radial

/-!
# Squeezing the thickened annulus

The map `BareCurves.squeeze l` embeds the thickened annulus in itself, and is isotopic to the
identity.

## Main results

* `BareCurves.isEmbeddingFamily_squeeze`: it is an embedding.
* `BareCurves.mk_eq_of_points_eq_squeeze`: it does not change the class of a link.
-/

open Homfly hiding thickening
open Homfly.Annulus Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The map that keeps the angle, and takes the distance `r` from the axis to `f r` and the height
`h` to `g h`. -/
private def profileMap (f g : ℝ → ℝ) (p : R3) : R3 :=
  !₂[f (axisDist p) / axisDist p * p 0, f (axisDist p) / axisDist p * p 1, g (p 2)]

private theorem axisDist_profileMap {f g : ℝ → ℝ} {p : R3} (hp : 0 < axisDist p)
    (hf : 0 ≤ f (axisDist p)) : axisDist (profileMap f g p) = f (axisDist p) := by
  rw [axisDist, show profileMap f g p 0 * profileMap f g p 0 +
      profileMap f g p 1 * profileMap f g p 1 = f (axisDist p) * f (axisDist p) by
    simp only [profileMap, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    linear_combination -f (axisDist p) ^ 2 * axisDist_mul_self p]
  exact Real.sqrt_mul_self hf

private theorem det_fderiv_profileMap {f g : ℝ → ℝ} {f' g' : ℝ} {p : R3} (hp : 0 < axisDist p)
    (hf : HasDerivAt f f' (axisDist p)) (hg : HasDerivAt g g' (p 2)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun j => fderiv ℝ (profileMap f g) p (EuclideanSpace.single j (1 : ℝ))) =
      f (axisDist p) / axisDist p * f' * g' := by
  let P : Fin 3 → R3 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hP : ∀ i, HasFDerivAt (fun y : R3 => y i) (P i) p := fun i => (P i).hasFDerivAt
  have hq := ((hP 0).mul (hP 0)).add ((hP 1).mul (hP 1))
  have hd : HasFDerivAt axisDist _ p :=
    hq.sqrt (by
      rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, ← axisDist_mul_self]
      positivity)
  have hφ := (hf.comp_hasFDerivAt p hd).mul ((hasDerivAt_inv hp.ne').comp_hasFDerivAt p hd)
  have h0 : HasFDerivAt (fun y => profileMap f g y 0) _ p :=
    (hφ.mul (hP 0)).congr_of_eventuallyEq (.of_forall fun y => by
      simp [profileMap, div_eq_mul_inv])
  have h1 : HasFDerivAt (fun y => profileMap f g y 1) _ p :=
    (hφ.mul (hP 1)).congr_of_eventuallyEq (.of_forall fun y => by
      simp [profileMap, div_eq_mul_inv])
  have h2 : HasFDerivAt (fun y => profileMap f g y 2) (g' • P 2) p :=
    (hg.comp_hasFDerivAt p (hP 2)).congr_of_eventuallyEq (.of_forall fun y => by simp [profileMap])
  have hd' : DifferentiableAt ℝ (profileMap f g) p := (differentiableAt_piLp 2).2 fun l => by
    fin_cases l
    exacts [h0.differentiableAt, h1.differentiableAt, h2.differentiableAt]
  have key : ∀ l v, fderiv ℝ (profileMap f g) p v l =
      fderiv ℝ (fun y => profileMap f g y l) p v := fun l v => by
    have e := ((EuclideanSpace.proj l : R3 →L[ℝ] ℝ).hasFDerivAt.comp p hd'.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun e v).symm
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, key, h0.fderiv, h1.fderiv, h2.fderiv]
  simp [P, ← axisDist.eq_def]
  field_simp
  linear_combination 4 * g' * f (axisDist p) * axisDist p ^ 2 *
    (f (axisDist p) - axisDist p * f') * axisDist_mul_self p

/-- The function `x ↦ x / √(1 + x ^ 2)`. -/
theorem contDiff_div_sqrt : ContDiff ℝ ∞ fun x : ℝ => x / √(1 + x ^ 2) :=
  contDiff_id.div ((by fun_prop : ContDiff ℝ ∞ fun x : ℝ => 1 + x ^ 2).sqrt fun x => by positivity)
    fun x => (Real.sqrt_pos.2 (by positivity)).ne'

theorem hasDerivAt_div_sqrt (x : ℝ) :
    HasDerivAt (fun x : ℝ => x / √(1 + x ^ 2)) (((1 + x ^ 2) * √(1 + x ^ 2))⁻¹) x := by
  have h0 : 0 < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have h2 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt h0.le
  have h3 : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  refine ((hasDerivAt_id' x).div (h1.sqrt h0.ne') h3).congr_deriv ?_
  field_simp
  linear_combination x ^ 2 * h2

private theorem injective_of_hasDerivAt {f : ℝ → ℝ} (h : ∀ x, ∃ f' > 0, HasDerivAt f f' x) :
    Function.Injective f := by
  refine (strictMono_of_deriv_pos fun x => ?_).injective
  obtain ⟨f', hf', hf⟩ := h x
  rwa [hf.deriv]

theorem injective_div_sqrt : Function.Injective fun x : ℝ => x / √(1 + x ^ 2) :=
  injective_of_hasDerivAt fun x => ⟨_, by positivity, hasDerivAt_div_sqrt x⟩

/-- The distance from the axis at the time `u`, while the annulus is squeezed. -/
private def profile (l u r : ℝ) : ℝ :=
  (1 - u) * r + u * ((3 + l * (2 * r - 3) / √(1 + (l * (2 * r - 3)) ^ 2)) / 2)

/-- The height at the time `u`, while the annulus is squeezed. -/
private def height (l u h : ℝ) : ℝ :=
  (1 - u) * h + u * (l * (h / √(1 + h ^ 2)))

private theorem contDiff_profile (l : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => profile l q.1 q.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      l * (2 * q.2 - 3) / √(1 + (l * (2 * q.2 - 3)) ^ 2) :=
    contDiff_div_sqrt.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => l * (2 * q.2 - 3))
  unfold profile
  fun_prop

private theorem contDiff_height (l : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => height l q.1 q.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 / √(1 + q.2 ^ 2) := contDiff_div_sqrt.comp contDiff_snd
  unfold height
  fun_prop

private theorem exists_hasDerivAt_profile {l : ℝ} (hl : 0 < l) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (r : ℝ) : ∃ f' > 0, HasDerivAt (profile l u) f' r := by
  have h0 : HasDerivAt (fun r : ℝ => l * (2 * r - 3)) (l * 2) r := by
    simpa using (((hasDerivAt_id' r).const_mul 2).sub_const 3).const_mul l
  have h1 := ((hasDerivAt_id' r).const_mul (1 - u)).add
    (((((hasDerivAt_div_sqrt (l * (2 * r - 3))).comp r h0).const_add 3).div_const 2).const_mul u)
  refine ⟨_, ?_, h1⟩
  have h2 : 0 < ((1 + (l * (2 * r - 3)) ^ 2) * √(1 + (l * (2 * r - 3)) ^ 2))⁻¹ * (l * 2) / 2 := by
    positivity
  rcases hu.1.eq_or_lt with rfl | h3
  · simp
  · exact add_pos_of_nonneg_of_pos (by linarith [hu.2]) (mul_pos h3 h2)

private theorem exists_hasDerivAt_height {l : ℝ} (hl : 0 < l) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : ℝ) : ∃ g' > 0, HasDerivAt (height l u) g' h := by
  have h1 := ((hasDerivAt_id' h).const_mul (1 - u)).add
    (((hasDerivAt_div_sqrt h).const_mul l).const_mul u)
  refine ⟨_, ?_, h1⟩
  have h2 : 0 < l * ((1 + h ^ 2) * √(1 + h ^ 2))⁻¹ := by positivity
  rcases hu.1.eq_or_lt with rfl | h3
  · simp
  · exact add_pos_of_nonneg_of_pos (by linarith [hu.2]) (mul_pos h3 h2)

private theorem profile_mem {l u r : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (1 : ℝ) 2) :
    profile l u r ∈ Ioo (1 : ℝ) 2 := by
  have h (x : ℝ) : x / √(1 + x ^ 2) ∈ Ioo (-1 : ℝ) 1 := by
    have h0 : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos h0, div_lt_one h0]
    exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  have h1 := h (l * (2 * r - 3))
  exact (convex_Ioo (1 : ℝ) 2) hr (y := (3 + l * (2 * r - 3) / √(1 + (l * (2 * r - 3)) ^ 2)) / 2)
    ⟨by linarith [h1.1], by linarith [h1.2]⟩ (by linarith [hu.2]) hu.1 (by ring)

private theorem contDiffOn_profileMap (l : ℝ) : ContDiffOn ℝ ∞
    (fun q : ℝ × R3 => profileMap (profile l q.1) (height l q.1) q.2)
    (univ ×ˢ thickening region) := by
  intro q hq
  have hr : 0 < axisDist q.2 := by linarith [(mem_thickening_region_axisDist.1 hq.2).1]
  have h0 : q.2 0 * q.2 0 + q.2 1 * q.2 1 ≠ 0 := by
    rw [← axisDist_mul_self]
    positivity
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × R3 => axisDist q.2) q :=
    ContDiffAt.sqrt (by fun_prop) h0
  have hφ : ContDiffAt ℝ ∞ (fun q : ℝ × R3 => profile l q.1 (axisDist q.2) / axisDist q.2) q :=
    ((contDiff_profile l).contDiffAt.comp q (contDiffAt_fst.prodMk hd)).div hd hr.ne'
  refine ContDiffAt.contDiffWithinAt ((contDiffAt_piLp 2).2 fun i => ?_)
  fin_cases i
  · exact hφ.mul (by fun_prop)
  · exact hφ.mul (by fun_prop)
  · exact ((contDiff_height l).comp (contDiff_fst.prodMk (by fun_prop))).contDiffAt

/-- The annulus, while it is squeezed. -/
private theorem isEmbeddingPath_squeeze {l : ℝ} (hl : 0 < l) : IsEmbeddingPath region region
    fun (_ : Fin 1) u => profileMap (profile l u) (height l u) where
  smooth _ := contDiffOn_profileMap l
  isEmbeddingFamily u hu := by
    have hr {p : R3} (hp : p ∈ thickening region) : 0 < axisDist p ∧ axisDist p ∈ Ioo (1 : ℝ) 2 :=
      have h := mem_thickening_region_axisDist.1 hp
      ⟨by linarith [h.1], h⟩
    have hd {p : R3} (hp : p ∈ thickening region) :
        axisDist (profileMap (profile l u) (height l u) p) = profile l u (axisDist p) :=
      axisDist_profileMap (hr hp).1 (by linarith [(profile_mem (l := l) hu (hr hp).2).1])
    refine ⟨fun _ => ?_, fun _ p hp => ?_, fun i j p hp q hq e => ?_, fun _ p hp => ?_⟩
    · exact (contDiffOn_profileMap l).comp
        ((contDiff_const (c := u)).prodMk contDiff_id).contDiffOn fun p hp => ⟨mem_univ _, hp⟩
    · obtain ⟨f', hf', hf⟩ := exists_hasDerivAt_profile hl hu (axisDist p)
      obtain ⟨g', hg', hg⟩ := exists_hasDerivAt_height hl hu (p 2)
      rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos,
        det_fderiv_profileMap (hr hp).1 hf hg]
      have h1 := (profile_mem (l := l) hu (hr hp).2).1
      have h2 := (hr hp).1
      have h3 : 0 < profile l u (axisDist p) := by linarith
      positivity
    · refine ⟨Subsingleton.elim _ _, ?_⟩
      have h1 : axisDist p = axisDist q :=
        injective_of_hasDerivAt (exists_hasDerivAt_profile hl hu) (by rw [← hd hp, ← hd hq, e])
      have h2 : p 2 = q 2 := injective_of_hasDerivAt (exists_hasDerivAt_height hl hu)
        (congrArg (fun v : R3 => v 2) e)
      have h3 : profile l u (axisDist p) / axisDist p ≠ 0 := by
        have h1 := (profile_mem (l := l) hu (hr hp).2).1
        exact div_ne_zero (by linarith) (hr hp).1.ne'
      have e0 := congrArg (fun v : R3 => v 0) e
      have e1 := congrArg (fun v : R3 => v 1) e
      simp only [profileMap, ← h1, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at e0 e1
      ext k
      fin_cases k
      exacts [mul_left_cancel₀ h3 e0, mul_left_cancel₀ h3 e1, h2]
    · rw [mem_thickening_region_axisDist, hd hp]
      exact profile_mem hu (hr hp).2

private theorem profileMap_zero (l : ℝ) : EqOn (profileMap (profile l 0) (height l 0)) id
    (thickening region) := fun p hp => by
  have h : axisDist p ≠ 0 := by
    linarith [(mem_thickening_region_axisDist.1 hp).1]
  ext k
  fin_cases k <;> simp [profileMap, profile, height, h]

private theorem profileMap_one (l : ℝ) : profileMap (profile l 1) (height l 1) = squeeze l := by
  funext p
  have h : axisDist p = ‖shadow p‖ := by rw [norm_shadow, axisDist, sq, sq]
  ext k
  fin_cases k <;> simp [profileMap, profile, height, h, squeeze, shadow, div_div, mul_div_assoc]

/-- **The thickened annulus, squeezed**, is embedded in itself. -/
theorem isEmbeddingFamily_squeeze {l : ℝ} (hl : 0 < l) :
    IsEmbeddingFamily (fun _ => region) region fun _ : Fin 1 => squeeze l := by
  have h := (isEmbeddingPath_squeeze hl).isEmbeddingFamily 1 ⟨zero_le_one, le_rfl⟩
  rwa [profileMap_one] at h

/-- **Squeezing a link** does not change its class. -/
theorem mk_eq_of_points_eq_squeeze {l : ℝ} (hl : 0 < l) {D D' : ClosedLink region}
    (h : D'.1.points = pushPoints (squeeze l) '' D.1.points) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)) D' = Quot.mk _ D := by
  refine ((isEmbeddingPath_squeeze hl).mk_eq (fun _ => D) D D' ?_ ?_).symm
  · rw [iUnion_const]
    refine ((image_congr fun q hq => ?_).trans (image_id _)).symm
    rw [pushPoints_congr (isOpen_thickening region) (profileMap_zero l)
      (IsEmbeddingFamily.fst_mem_thickening D.2 hq), pushPoints_id]
  · rw [iUnion_const, profileMap_one, h]

end BareCurves
