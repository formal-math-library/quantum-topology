/-
Complex structures in coordinates that make a curve straight.
-/
import Canon.Lemmas.BareCurves.GlobalCurve
import Canon.Lemmas.BareCurves.StraightCurve

/-!
# Structures that are standard near infinity

Let `w` be a map of the plane near the first axis of `ℂ × ℂ²`, and `J` a complex structure near the
standard one.  In the coordinates `(z, y) ↦ w z + (0, y)` the structure is still near the standard
one.  Here it is continued to a structure that is standard where `z` is not small, so that the first
axis is a curve wherever `w` is one.

## Main results

* `BareCurves.exists_straight_structure`
-/

open Complex HolderDbar Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Ring

variable {A : Type*} [Ring A] {i j R : A}

/-- The conjugates of square roots of minus one. -/
theorem conj_mul_conj (hR : IsUnit R) (hi : i * i = -1) :
    Ring.inverse R * i * R * (Ring.inverse R * i * R) = -1 := by
  have h1 := Ring.mul_inverse_cancel _ hR
  have h2 := Ring.inverse_mul_cancel _ hR
  calc _ = Ring.inverse R * i * (R * Ring.inverse R) * i * R := by noncomm_ring
    _ = Ring.inverse R * (i * i) * R := by rw [h1]; noncomm_ring
    _ = -1 := by rw [hi, mul_neg, mul_one, neg_mul, h2]

/-- A conjugation of square roots of minus one. -/
theorem mul_mixer [Algebra ℝ A] (hi : i * i = -1) (hj : j * j = -1) :
    i * (1 + (-1 / 2 : ℝ) • (i * (j - i))) = (1 + (-1 / 2 : ℝ) • (i * (j - i))) * j := by
  have h1 : i * (i * (j - i)) = i - j := by
    rw [← mul_assoc, hi]
    noncomm_ring
  have h2 : i * (j - i) * j = j - i := by
    rw [mul_assoc, sub_mul, hj, mul_sub, ← mul_assoc, hi]
    noncomm_ring
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2, mul_one, one_mul]
  module

end Ring

/-- The standard structure: the multiplication by `I`. -/
def mulI : Along →L[ℝ] Along :=
  I • ContinuousLinearMap.id ℝ Along

theorem mulI_apply (x : Along) : mulI x = I • x :=
  rfl

theorem mulI_mul_self : mulI * mulI = -1 :=
  ContinuousLinearMap.ext fun x => by
    show I • I • x = -x
    rw [smul_smul, I_mul_I, neg_one_smul]

theorem norm_mulI_le : ‖mulI‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [mulI_apply, norm_smul, norm_I]

/-- The derivative of the coordinates along `w`. -/
def axisFrame (w : ℂ → Along) (z : ℂ) : Along →L[ℝ] Along :=
  1 + (fderiv ℝ w z - .inl ℝ ℂ (Fin 2 → ℂ)).comp (.fst ℝ ℂ (Fin 2 → ℂ))

theorem axisFrame_apply (w : ℂ → Along) (z : ℂ) (y : Along) :
    axisFrame w z y = fderiv ℝ w z y.1 + (0, y.2) := by
  show y + (fderiv ℝ w z y.1 - (y.1, 0)) = _
  have h : y = (y.1, 0) + (0, y.2) := by simp
  nth_rw 1 [h]
  abel

/-- The structure in the coordinates along `w`. -/
def pulled (J : Along → Along →L[ℝ] Along) (w : ℂ → Along) (x : Along) : Along →L[ℝ] Along :=
  Ring.inverse (axisFrame w x.1) * J (w x.1 + (0, x.2)) * axisFrame w x.1

/-- A field of linear maps that conjugates the standard structure to the other one near zero, and
is the identity away from zero. -/
def mixer (χ : ℂ → ℝ) (J : Along → Along →L[ℝ] Along) (w : ℂ → Along) (x : Along) :
    Along →L[ℝ] Along :=
  1 + χ x.1 • ((-1 / 2 : ℝ) • (mulI * (pulled J w x - mulI)))

/-- The structure that is standard away from zero. -/
def straightened (χ : ℂ → ℝ) (J : Along → Along →L[ℝ] Along) (w : ℂ → Along) (x : Along) :
    Along →L[ℝ] Along :=
  Ring.inverse (mixer χ J w x) * mulI * mixer χ J w x

/-- The part of `H × ℂ²` where the structures change. -/
def axisCore (H : Set ℂ) : Set Along :=
  {x | x.1 ∈ H ∧ ‖x.1‖ ≤ 1 / 2 ∧ ‖x.2‖ ≤ 1}

/-- The modulus of continuity of the structures. -/
def modulusAt (x y : Along) : ℝ :=
  rootDist x.1 y.1 + ‖x.2 - y.2‖

theorem modulusAt_nonneg (x y : Along) : 0 ≤ modulusAt x y :=
  add_nonneg (rootDist_nonneg _ _) (norm_nonneg _)

section Estimates

variable {H : Set ℂ} {J : Along → Along →L[ℝ] Along} {ε : ℝ} {w : ℂ → Along} {χ : ℂ → ℝ} {K : ℝ}

theorem norm_fst_sub_le {x y : Along} (hx : x ∈ axisCore H) (hy : y ∈ axisCore H) :
    ‖x.1 - y.1‖ ≤ 1 :=
  (norm_sub_le _ _).trans (by linarith [hx.2.1, hy.2.1])

theorem isSmallOn_axisFrame
    (hw' : IsSmallOn H rootDist ε fun z => fderiv ℝ w z - .inl ℝ ℂ (Fin 2 → ℂ)) :
    IsSmallOn (axisCore H) modulusAt ε fun x =>
      (fderiv ℝ w x.1 - .inl ℝ ℂ (Fin 2 → ℂ)).comp (.fst ℝ ℂ (Fin 2 → ℂ)) := fun x hx => by
  have h1 (T : ℂ →L[ℝ] Along) : ‖T.comp (.fst ℝ ℂ (Fin 2 → ℂ))‖ ≤ ‖T‖ :=
    (T.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ..))
  refine ⟨(h1 _).trans (hw' _ hx.1).1, fun y hy => ?_⟩
  rw [← ContinuousLinearMap.sub_comp]
  refine (h1 _).trans (((hw' _ hx.1).2 _ hy.1).trans ?_)
  have := (norm_nonneg _).trans (hw' _ hx.1).1
  gcongr
  exact le_add_of_nonneg_right (norm_nonneg _)

theorem add_mem_ball (hw : ∀ z ∈ H, ‖w z - (z, 0)‖ ≤ ε) (hε : ε < 1) {x : Along}
    (hx : x ∈ axisCore H) : w x.1 + (0, x.2) ∈ ball 0 2 := by
  have h1 : w x.1 + (0, x.2) = w x.1 - (x.1, 0) + x := by
    refine Prod.ext ?_ ?_ <;> simp
  have h2 : ‖x‖ ≤ 1 := max_le (hx.2.1.trans (by norm_num)) hx.2.2
  rw [mem_ball_zero_iff, h1]
  linarith [norm_add_le (w x.1 - (x.1, 0)) x, hw x.1 hx.1]

theorem isSmallOn_structure (hH : IsHalf H) (hJ : IsNearStandard J ε) (hε : ε < 1)
    (hws : Differentiable ℝ w) (hw : ∀ z ∈ H, ‖w z - (z, 0)‖ ≤ ε)
    (hw' : IsSmallOn H rootDist ε fun z => fderiv ℝ w z - .inl ℝ ℂ (Fin 2 → ℂ)) :
    IsSmallOn (axisCore H) modulusAt (2 * ε) fun x => J (w x.1 + (0, x.2)) - mulI := fun x hx => by
  have hε0 := (norm_nonneg _).trans (hw _ hx.1)
  have h1 {x : Along} (hx : x ∈ axisCore H) := add_mem_ball hw hε hx
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun y => ?_, fun y hy => ?_⟩
  · refine (hJ.norm_sub_le _ (h1 hx) y).trans ?_
    gcongr
    linarith
  · rw [sub_sub_sub_cancel_right]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith) (modulusAt_nonneg _ _))
      fun u => (hJ.norm_sub_le' _ (h1 hx) _ (h1 hy) u).trans ?_
    have h2 : ‖w x.1 - w y.1‖ ≤ 2 * ‖x.1 - y.1‖ := by
      refine hH.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ => (hws z).hasFDerivAt.hasFDerivWithinAt) (fun z hz => ?_) hy.1 hx.1
      have h3 := norm_le_norm_sub_add (fderiv ℝ w z) (.inl ℝ ℂ (Fin 2 → ℂ))
      linarith [(hw' z hz).1, ContinuousLinearMap.norm_inl_le_one ℝ ℂ (Fin 2 → ℂ)]
    have h3 : ‖w x.1 + (0, x.2) - (w y.1 + (0, y.2))‖ ≤ 2 * modulusAt x y := by
      have h4 : w x.1 + (0, x.2) - (w y.1 + (0, y.2)) = w x.1 - w y.1 + (0, x.2 - y.2) := by
        refine Prod.ext ?_ ?_ <;> simp
        abel
      have h5 : ‖((0, x.2 - y.2) : Along)‖ = ‖x.2 - y.2‖ := by simp [Prod.norm_def]
      rw [h4, modulusAt]
      refine (norm_add_le _ _).trans ?_
      rw [h5]
      linarith [le_rootDist (norm_fst_sub_le hx hy), norm_nonneg (x.2 - y.2)]
    have h4 := mul_le_mul_of_nonneg_left h3 hε0
    have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg u)
    linarith

/-- **The structure that is standard away from zero** is near the standard one. -/
theorem isSmallOn_straightened (hH : IsHalf H) (hJ : IsNearStandard J ε) (hK : 1 ≤ K)
    (hχ : IsSmallOn (closedBall 0 (1 / 2)) rootDist K χ) (hε : 448 * K * ε ≤ 1)
    (hws : Differentiable ℝ w) (hw : ∀ z ∈ H, ‖w z - (z, 0)‖ ≤ ε)
    (hw' : IsSmallOn H rootDist ε fun z => fderiv ℝ w z - .inl ℝ ℂ (Fin 2 → ℂ)) :
    (∀ x ∈ axisCore H, IsUnit (axisFrame w x.1) ∧ IsUnit (mixer χ J w x)) ∧
      IsSmallOn (axisCore H) modulusAt (6272 * K * ε) fun x => straightened χ J w x - mulI := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hw 0 hH.zero_mem)
  have hε1 : 448 * ε ≤ 1 := by nlinarith
  have h1 := (isSmallOn_axisFrame hw').mono modulusAt_nonneg (show ε ≤ 2 * ε by linarith)
  have h2 := isSmallOn_structure hH hJ (by linarith) hws hw hw'
  have h3 : IsSmallOn (axisCore H) modulusAt (28 * (2 * ε)) fun x => pulled J w x - mulI :=
    (h1.conj norm_mulI_le h2 (by linarith) modulusAt_nonneg).congr fun x _ => by
      rw [add_sub_cancel]
      rfl
  have h4 : IsSmallOn (axisCore H) modulusAt K fun x => χ x.1 :=
    hχ.comp (f := Prod.fst) (fun x hx => mem_closedBall_zero_iff.2 hx.2.1) fun x _ y _ =>
      le_add_of_nonneg_right (norm_nonneg _)
  have h5 := (IsSmallOn.const norm_mulI_le modulusAt_nonneg (S := axisCore H)).mul h3
    modulusAt_nonneg
  have h6 := h4.bilin (h5.clm (L := (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _) (by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (by norm_num))) (L := ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le
    modulusAt_nonneg
  have h7 : 2 * K * (2 * 1 * (28 * (2 * ε))) ≤ 1 / 2 := by linarith
  have h8 := h6.conj norm_mulI_le (IsSmallOn.const (c := 0) (by
    rw [norm_zero]
    positivity) modulusAt_nonneg) h7 modulusAt_nonneg
  refine ⟨fun x hx => ⟨(h1.inverse (by linarith) modulusAt_nonneg).1 x hx,
    (h6.inverse h7 modulusAt_nonneg).1 x hx⟩, (h8.congr fun x _ => ?_).mono modulusAt_nonneg ?_⟩
  · rw [add_zero]
    rfl
  · linarith

end Estimates

section Smooth

variable {J : Along → Along →L[ℝ] Along} {w : ℂ → Along} {χ : ℂ → ℝ}

theorem contDiff_axisFrame (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ fun x : Along => axisFrame w x.1 :=
  contDiff_const.add ((((hw.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).sub
    contDiff_const).clm_comp contDiff_const)

/-- The points where the structure is defined. -/
def axisDomain (χ : ℂ → ℝ) (J : Along → Along →L[ℝ] Along) (w : ℂ → Along) : Set Along :=
  {x | w x.1 + (0, x.2) ∈ ball 0 2 ∧ IsUnit (axisFrame w x.1) ∧ IsUnit (mixer χ J w x)}

theorem contDiffOn_straightened (hJ : ContDiffOn ℝ ∞ J (ball 0 2)) (hw : ContDiff ℝ ∞ w)
    (hχ : ContDiff ℝ ∞ χ) :
    IsOpen (axisDomain χ J w) ∧ ContDiffOn ℝ ∞ (straightened χ J w) (axisDomain χ J w) := by
  have h1 : ContDiff ℝ ∞ fun x : Along => w x.1 + (0, x.2) :=
    (hw.comp contDiff_fst).add (contDiff_const.prodMk contDiff_snd)
  have h2 := contDiff_axisFrame hw
  set U : Set Along := {x | w x.1 + (0, x.2) ∈ ball 0 2 ∧ IsUnit (axisFrame w x.1)} with hU
  have hUo : IsOpen U := (isOpen_ball.preimage h1.continuous).inter
    (Units.isOpen.preimage h2.continuous)
  have hi {V : Set Along} {f : Along → Along →L[ℝ] Along} (hf : ContDiffOn ℝ ∞ f V)
      (h : ∀ x ∈ V, IsUnit (f x)) : ContDiffOn ℝ ∞ (fun x => Ring.inverse (f x)) V := fun x hx => by
    obtain ⟨u, hu⟩ := h x hx
    exact (hu ▸ contDiffAt_ringInverse ℝ u).comp_contDiffWithinAt x (hf x hx)
  have h3 : ContDiffOn ℝ ∞ (pulled J w) U :=
    ((hi h2.contDiffOn fun x hx => hx.2).mul (hJ.comp h1.contDiffOn fun x hx => hx.1)).mul
      h2.contDiffOn
  have h4 : ContDiffOn ℝ ∞ (mixer χ J w) U :=
    contDiffOn_const.add ((hχ.comp contDiff_fst).contDiffOn.smul
      ((contDiffOn_const.mul (h3.sub contDiffOn_const)).const_smul _))
  have h5 : axisDomain χ J w = U ∩ mixer χ J w ⁻¹' {f | IsUnit f} := by
    ext x
    exact and_assoc.symm
  rw [h5]
  refine ⟨h4.continuousOn.isOpen_inter_preimage hUo Units.isOpen, ?_⟩
  have h6 := h4.mono (inter_subset_left (t := mixer χ J w ⁻¹' {f | IsUnit f}))
  exact ((hi h6 fun x hx => hx.2).mul contDiffOn_const).mul h6

end Smooth

section Algebra

variable {J : Along → Along →L[ℝ] Along} {w : ℂ → Along} {χ : ℂ → ℝ} {x : Along}

theorem straightened_of_eq_zero (h : χ x.1 = 0) : straightened χ J w x = mulI := by
  have h1 : mixer χ J w x = 1 := by
    refine ContinuousLinearMap.ext fun y => ?_
    show y + χ x.1 • _ = y
    rw [h, zero_smul, add_zero]
  rw [straightened, h1, Ring.inverse_one, one_mul, mul_one]

theorem straightened_mul_self (h : IsUnit (mixer χ J w x)) :
    straightened χ J w x * straightened χ J w x = -1 :=
  conj_mul_conj h mulI_mul_self

/-- Near zero the new structure is the old one in the coordinates along `w`. -/
theorem frame_mul_straightened (h : χ x.1 = 1) (hx : x ∈ axisDomain χ J w)
    (hJ : J (w x.1 + (0, x.2)) * J (w x.1 + (0, x.2)) = -1) :
    axisFrame w x.1 * straightened χ J w x = J (w x.1 + (0, x.2)) * axisFrame w x.1 := by
  have h4 : mulI * mixer χ J w x = mixer χ J w x * pulled J w x := by
    rw [mixer, h, one_smul]
    exact mul_mixer mulI_mul_self (conj_mul_conj hx.2.1 hJ)
  have h5 : straightened χ J w x = pulled J w x := by
    rw [straightened, mul_assoc, h4, ← mul_assoc, Ring.inverse_mul_cancel _ hx.2.2, one_mul]
  rw [h5, pulled, ← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hx.2.1, one_mul]

/-- Where `w` is a curve, the first axis is a curve for the new structure. -/
theorem straightened_apply_axis {z : ℂ} (hx : ((z, 0) : Along) ∈ axisDomain χ J w)
    (hJ : ∀ a, J (w z) (fderiv ℝ w z a) = fderiv ℝ w z (I * a)) (a : ℂ) :
    straightened χ J w (z, 0) (a, 0) = (I * a, 0) := by
  have hi {R : Along →L[ℝ] Along} (hR : IsUnit R) {u v : Along} (h : R u = v) :
      Ring.inverse R v = u := by
    rw [← h]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hR) u
  have h1 (a : ℂ) : axisFrame w z (a, 0) = fderiv ℝ w z a := by
    rw [axisFrame_apply]
    exact add_zero _
  have h2 (a : ℂ) : pulled J w (z, 0) (a, 0) = (I * a, 0) := by
    refine hi hx.2.1 ?_
    show axisFrame w z (I * a, 0) = J (w z + (0, 0)) (axisFrame w z (a, 0))
    rw [h1, h1, Prod.mk_zero_zero, add_zero, hJ]
  have h3 (a : ℂ) : mixer χ J w (z, 0) (a, 0) = (a, 0) := by
    have h4 : pulled J w (z, 0) (a, 0) - mulI (a, 0) = 0 := by
      rw [h2, mulI_apply]
      refine Prod.ext ?_ ?_ <;> simp
    show (a, 0) + χ z • ((-1 / 2 : ℝ) • (mulI (pulled J w (z, 0) (a, 0) - mulI (a, 0)))) = _
    rw [h4, map_zero, smul_zero, smul_zero, add_zero]
  refine hi hx.2.2 ?_
  show _ = mulI (mixer χ J w (z, 0) (a, 0))
  rw [h3, h3, mulI_apply]
  refine Prod.ext ?_ ?_ <;> simp

end Algebra

/-- **The structure in the coordinates along a curve**, continued to one that is standard where the
first coordinate is not small. -/
theorem exists_straight_structure : ∃ C : ℝ, 0 < C ∧ ∀ {H : Set ℂ}, IsHalf H →
    ∀ {J : Along → Along →L[ℝ] Along} {ε : ℝ}, ε ≤ C⁻¹ → IsNearStandard J ε → ∀ {w : ℂ → Along},
    ContDiff ℝ ∞ w → (∀ z ∈ H, ‖w z - (z, 0)‖ ≤ ε) →
    IsSmallOn H rootDist ε (fun z => fderiv ℝ w z - .inl ℝ ℂ (Fin 2 → ℂ)) →
    ∃ (J' : Along → Along →L[ℝ] Along) (U : Set Along), IsLocalised J' H U (C * ε) ∧
      (∀ x, x.1 ∈ H → ‖x.1‖ ≤ 3 / 8 → ‖x.2‖ ≤ 1 → ∀ y,
        axisFrame w x.1 (J' x y) = J (w x.1 + (0, x.2)) (axisFrame w x.1 y)) ∧
      ∀ z ∈ H, (∀ a, J (w z) (fderiv ℝ w z a) = fderiv ℝ w z (I * a)) → ∀ a,
        J' (z, 0) (a, 0) = (I * a, 0) := by
  let b : ContDiffBump (0 : ℂ) := ⟨3 / 8, 7 / 16, by norm_num, by norm_num⟩
  obtain ⟨K, hK, hb⟩ := exists_isSmallOn_of_hasCompactSupport (b.contDiff (n := 1))
    b.hasCompactSupport
  have hb1 : IsSmallOn (closedBall 0 (1 / 2)) rootDist (K + 1) b :=
    (hb fun y hy z hz => by
      rw [mem_closedBall_zero_iff] at hy hz
      linarith [norm_sub_le y z]).mono rootDist_nonneg (by linarith)
  have hb0 {z : ℂ} (hz : 7 / 16 ≤ ‖z‖) : b z = 0 :=
    b.zero_of_le_dist (by rwa [dist_zero_right])
  refine ⟨25088 * (K + 1), by positivity, ?_⟩
  intro H hH J ε hε hJ w hw hwε hwd
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hwε 0 hH.zero_mem)
  have hε1 : 448 * (K + 1) * ε ≤ 1 := by
    rw [← one_div, le_div_iff₀' (by positivity)] at hε
    have : 0 ≤ (K + 1) * ε := by positivity
    linarith
  obtain ⟨h1, h2⟩ := isSmallOn_straightened hH hJ (by linarith) hb1 hε1
    (hw.differentiable (by simp)) hwε hwd
  have hε2 : ε < 1 := by nlinarith
  have h3 {x : Along} (hx : x ∈ axisCore H) : x ∈ axisDomain b J w :=
    ⟨add_mem_ball hwε hε2 hx, h1 x hx⟩
  have h4 {x : Along} (hx : 7 / 16 ≤ ‖x.1‖) : straightened b J w x = mulI :=
    straightened_of_eq_zero (hb0 hx)
  have hn {x : Along} (hx : x ∈ axisCore H) (y : Along) :
      ‖straightened b J w x y - I • y‖ ≤ 6272 * (K + 1) * ε * ‖y‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (h2 x hx).1 y
  have hd {x x' : Along} (hx : x ∈ axisCore H) (hx' : x' ∈ axisCore H) (y : Along) :
      ‖straightened b J w x y - straightened b J w x' y‖ ≤
        6272 * (K + 1) * ε * modulusAt x x' * ‖y‖ := by
    have h := (h2 x hx).2 x' hx'
    rw [sub_sub_sub_cancel_right] at h
    exact ContinuousLinearMap.le_of_opNorm_le _ h y
  have hD : 0 ≤ 6272 * (K + 1) * ε := by positivity
  obtain ⟨h5, h6⟩ := contDiffOn_straightened (χ := b) hJ.contDiffOn hw b.contDiff
  have h7 : IsOpen {x : Along | 7 / 16 < ‖x.1‖} := isOpen_lt continuous_const continuous_fst.norm
  refine ⟨straightened b J w, axisDomain b J w ∪ {x | 7 / 16 < ‖x.1‖}, ⟨h5.union h7,
    h6.union_of_isOpen ((contDiffOn_const (c := mulI)).congr fun x hx => h4 (le_of_lt hx)) h5
      h7,
      fun x hx y => ?_, fun x h8 h9 => ?_, fun x h8 h9 y => ?_, fun x h8 h9 x' h8' h9' y => ?_,
      fun x h8 h9 x' h8' h9' y => ?_, fun x hx y => ?_⟩, fun x h8 h9 h10 y => ?_,
      fun z hz h8 a => ?_⟩
  · refine DFunLike.congr_fun (g := (-1 : Along →L[ℝ] Along)) (hx.elim
      (fun hx => straightened_mul_self hx.2.2) fun hx => ?_) y
    rw [h4 (le_of_lt hx), mulI_mul_self]
  · exact (le_or_gt ‖x.1‖ (1 / 2)).imp (fun h => h3 ⟨h8, h, h9⟩) fun h => lt_trans (by norm_num) h
  · rcases le_or_gt ‖x.1‖ (1 / 2) with h | h
    · refine (hn ⟨h8, h, h9⟩ y).trans ?_
      gcongr
      linarith
    · rw [h4 (le_trans (by norm_num) h.le), mulI_apply, sub_self, norm_zero]
      positivity
  · have hs {x x' : Along} (h8 : x.1 ∈ H) (h9 : ‖x.2‖ ≤ 1) (h : ‖x.1‖ ≤ 1 / 2)
        (h' : 1 / 2 < ‖x'.1‖) (y : Along) : ‖straightened b J w x y - mulI y‖ ≤
          25088 * (K + 1) * ε * √‖x - x'‖ * ‖y‖ := by
      rcases le_or_gt (7 / 16) ‖x.1‖ with h10 | h10
      · rw [h4 h10, sub_self, norm_zero]
        positivity
      · refine (hn ⟨h8, h, h9⟩ y).trans ?_
        have h11 : ‖x.1 - x'.1‖ ≤ ‖x - x'‖ := norm_fst_le (x - x')
        have h11 : 1 / 4 ≤ √‖x - x'‖ := Real.le_sqrt_of_sq_le (by
          linarith [norm_sub_norm_le x'.1 x.1, norm_sub_rev x'.1 x.1])
        have h12 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h11 hD) (norm_nonneg y)
        linarith
    rcases le_or_gt ‖x.1‖ (1 / 2) with h | h
    · rcases le_or_gt ‖x'.1‖ (1 / 2) with h' | h'
      · refine (hd ⟨h8, h, h9⟩ ⟨h8', h', h9'⟩ y).trans ?_
        have h10 : rootDist x.1 x'.1 ≤ √‖x - x'‖ := Real.sqrt_le_sqrt (norm_fst_le (x - x'))
        have h11 : ‖x.2 - x'.2‖ ≤ ‖x - x'‖ := norm_snd_le (x - x')
        have h12 : ‖x - x'‖ ≤ 2 := max_le ((norm_sub_le _ _).trans (by linarith))
          ((norm_sub_le _ _).trans (by linarith))
        have h13 : √‖x - x'‖ ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
        have h14 : modulusAt x x' ≤ 4 * √‖x - x'‖ := by
          rw [modulusAt]
          nlinarith [Real.mul_self_sqrt (norm_nonneg (x - x')), Real.sqrt_nonneg ‖x - x'‖]
        have h15 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h14 hD) (norm_nonneg y)
        linarith
      · rw [h4 (x := x') (le_trans (by norm_num) h'.le)]
        exact hs h8 h9 h h' y
    · rcases le_or_gt ‖x'.1‖ (1 / 2) with h' | h'
      · rw [h4 (x := x) (le_trans (by norm_num) h.le), norm_sub_rev, norm_sub_rev x]
        exact hs h8' h9' h' h y
      · rw [h4 (x := x') (le_trans (by norm_num) h'.le), h4 (le_trans (by norm_num) h.le), sub_self,
          norm_zero]
        positivity
  · rcases le_or_gt ‖x.1‖ (1 / 2) with h | h
    · refine (hd ⟨h8, h, h9⟩ ⟨h8' ▸ h8, h8' ▸ h, h9'⟩ y).trans ?_
      rw [modulusAt, rootDist, h8', sub_self, norm_zero, Real.sqrt_zero, zero_add]
      gcongr
      linarith
    · rw [h4 (x := x') (h8' ▸ le_trans (by norm_num) h.le), h4 (le_trans (by norm_num) h.le),
        sub_self, norm_zero]
      positivity
  · rw [h4 (le_trans (by norm_num) hx), mulI_apply]
  · exact DFunLike.congr_fun (frame_mul_straightened (b.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 h9)) (h3 ⟨h8, h9.trans (by norm_num), h10⟩)
        (ContinuousLinearMap.ext fun u => hJ.sq _ (add_mem_ball hwε hε2
          ⟨h8, h9.trans (by norm_num), h10⟩) u)) y
  · rcases le_or_gt ‖z‖ (1 / 2) with h9 | h9
    · exact straightened_apply_axis (h3 ⟨hz, h9, by simp⟩) h8 a
    · rw [h4 (le_trans (by norm_num) h9.le), mulI_apply]
      refine Prod.ext ?_ ?_ <;> simp

end BareCurves
