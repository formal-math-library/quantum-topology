/-
Two-forms near infinity of the resolved conifold, as forms on a space of matrices.
-/
import Canon.Lemmas.Geometry.Conifold.ChartForms
import Canon.Lemmas.StatementNotions.CurveArea.UniformTame

/-!
# The end of the resolved conifold

Near infinity the resolved conifold is a cone in the space of matrices. It is a retract of its
neighbourhood there, and so each of its two-forms is the restriction of a form on this
neighbourhood. If the form is asymptotic to that of the cone, then it is bounded, and its derivative
is bounded at the scale of the distance.

## Main definitions

* `BareCurves.endForm`: the form on the space of matrices.

## Main results

* `BareCurves.endForm_apply`: its values on the resolved conifold.
* `BareCurves.exists_forall_endForm`: it is closed and bounded near infinity.
-/

open ConifoldTransition Filter Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- A two-form on the resolved conifold, near infinity as a form on the space of matrices. -/
def endForm (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ) :
    (Fin 2 → Fin 2 → ℂ) → (Fin 2 → Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  pullbackTwoForm (fun W => conifoldMap (conifoldInverse (0, W))) η

/-- The covector that belongs to a matrix near the cone. -/
def coneCovector (W : Fin 2 → Fin 2 → ℂ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  cotangentRetraction (conifoldInverse (0, W))

/-- The matrices near the cone: they have a covector that is not zero. -/
def nearCone : Set (Fin 2 → Fin 2 → ℂ) :=
  {W | (conifoldInverse (0, W)).1 ≠ 0 ∧ (coneCovector W).2 ≠ 0}

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} {W : Fin 2 → Fin 2 → ℂ}

/-- The matrices near the cone are not zero. -/
theorem ne_zero_of_mem_nearCone (hW : W ∈ nearCone) : W ≠ 0 := by
  rintro rfl
  exact hW.1 (by ext k; simp [conifoldInverse, quadricPoint])

/-- The covector depends smoothly on the matrix. -/
theorem contDiffAt_conifoldInverse_mk (hW : W ≠ 0) :
    ContDiffAt ℝ ∞ (fun W => conifoldInverse (0, W)) W :=
  ContDiffAt.comp W (contDiffAt_conifoldInverse (x := (0, W)) hW)
    (contDiffAt_const.prodMk contDiffAt_id)

/-- So does the covector after the retraction. -/
theorem contDiffAt_coneCovector (hW : W ∈ nearCone) : ContDiffAt ℝ ∞ coneCovector W :=
  ContDiffAt.comp W (contDiffAt_cotangentRetraction hW.1)
    (contDiffAt_conifoldInverse_mk (ne_zero_of_mem_nearCone hW))

/-- The matrices near the cone form an open set. -/
theorem isOpen_nearCone : IsOpen nearCone := by
  refine isOpen_iff_mem_nhds.2 fun W hW => ?_
  filter_upwards [(continuous_fst.continuousAt.comp (contDiffAt_conifoldInverse_mk
    (ne_zero_of_mem_nearCone hW)).continuousAt).eventually_ne hW.1,
    (continuous_snd.continuousAt.comp (contDiffAt_coneCovector hW).continuousAt).eventually_ne hW.2]
    with W' h h' using ⟨h, h'⟩

/-- The covectors lie in the cotangent bundle of the sphere. -/
theorem coneCovector_mem (hW : W ∈ nearCone) : coneCovector W ∈ cotangentSphere :=
  cotangentRetraction_mem hW.1

/-- The matrices of the points of the resolved conifold off its zero section are near the cone. -/
theorem snd_mem_nearCone {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx : x ∈ resolvedConifold)
    (h0 : x.2 ≠ 0) : x.2 ∈ nearCone := by
  obtain ⟨h1, h2, -⟩ := conifoldMap_conifoldInverse (x := x) ⟨hx, fun h => h0 h.2⟩
  have h3 : conifoldInverse (0, x.2) = conifoldInverse x := rfl
  refine ⟨h3 ▸ fst_ne_zero h1, ?_⟩
  rw [coneCovector, h3, cotangentRetraction_eq h1]
  exact h2

/-- The retraction on the resolved conifold. -/
theorem conifoldMap_conifoldInverse_eventuallyEq (hW : W ∈ nearCone) :
    (fun W => conifoldMap (conifoldInverse (0, W))) =ᶠ[𝓝 W] conifoldMap ∘ coneCovector := by
  filter_upwards [isOpen_nearCone.mem_nhds hW] with W' hW'
  exact (conifoldMap_eq_coneLift_retraction hW'.1 hW'.2).trans
    (conifoldMap_eq (coneCovector_mem hW') hW'.2).symm

/-- This retraction is smooth. -/
theorem contDiffAt_conifoldMap_conifoldInverse (hW : W ∈ nearCone) :
    ContDiffAt ℝ ∞ (fun W => conifoldMap (conifoldInverse (0, W))) W :=
  (ContDiffAt.comp W (contDiffAt_conifoldMap (coneCovector_mem hW) hW.2)
    (contDiffAt_coneCovector hW)).congr_of_eventuallyEq
      (conifoldMap_conifoldInverse_eventuallyEq hW)

/-- The form is smooth near the cone. -/
theorem contDiffAt_endForm (hη : IsKahlerForm η) (hW : W ∈ nearCone) :
    ContDiffAt ℝ ∞ (endForm η) W :=
  contDiffAt_pullbackTwoForm hη.1.contDiffAt (contDiffAt_conifoldMap_conifoldInverse hW)

/-- The form is closed near the cone. -/
theorem extDeriv_endForm (hη : IsKahlerForm η) (hW : W ∈ nearCone) :
    _root_.extDeriv (endForm η) W = 0 := by
  have h1 := contDiffAt_conifoldMap_conifoldInverse hW
  have h2 : ∀ᶠ W' in 𝓝 W, conifoldMap (conifoldInverse (0, W')) ∈ resolvedConifold := by
    filter_upwards [conifoldMap_conifoldInverse_eventuallyEq hW, isOpen_nearCone.mem_nhds hW]
      with W' h h'
    rw [h]
    exact (conifoldMap_mem (coneCovector_mem h') h'.2).1
  have h3 := fderiv_mem_resolvedConifoldTangent (h1.differentiableAt (by simp)) h2
  refine (extDeriv_pullback (hη.1.differentiable (by simp) _) h1 minSmoothness_two_le).trans ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact (congrArg _ (funext fun i => by fin_cases i <;> rfl)).trans
    ((hη.2 _ h2.self_of_nhds).1 _ (h3 (v 0)) _ (h3 (v 1)) _ (h3 (v 2)))

/-- **The values of the form** on the resolved conifold. -/
theorem endForm_apply {x v v' : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx : x ∈ resolvedConifold)
    (h0 : x.2 ≠ 0) (hv : v ∈ resolvedConifoldTangent x) (hv' : v' ∈ resolvedConifoldTangent x) :
    endForm η x.2 ![v.2, v'.2] = η x ![v, v'] := by
  obtain ⟨h1, h2, h3⟩ := conifoldMap_conifoldInverse (x := x) ⟨hx, fun h => h0 h.2⟩
  have h4 := HasFDerivAt.comp (g := conifoldMap) (f := fun W => conifoldInverse (0, W)) x.2
    ((contDiffAt_conifoldMap h1 h2).differentiableAt (by simp)).hasFDerivAt
    ((contDiffAt_conifoldInverse_mk h0).differentiableAt (by simp)).hasFDerivAt
  have h5 (v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : fderiv ℝ conifoldInverse x v =
      fderiv ℝ (fun W => conifoldInverse (0, W)) x.2 v.2 := by
    have h5 := ((contDiffAt_conifoldInverse_mk h0).differentiableAt (by simp)).hasFDerivAt.comp x
      hasFDerivAt_snd
    exact DFunLike.congr_fun (HasFDerivAt.fderiv (f := conifoldInverse) h5) v
  have h6 {v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hv : v ∈ resolvedConifoldTangent x) :
      fderiv ℝ (fun W => conifoldMap (conifoldInverse (0, W))) x.2 v.2 = v := by
    refine (DFunLike.congr_fun (HasFDerivAt.fderiv
      (f := fun W => conifoldMap (conifoldInverse (0, W))) h4) v.2).trans ?_
    refine Eq.trans ?_ (StatementNotions.CurveArea.fderiv_conifoldInverse_mem hx h0 hv).2
    exact congrArg (fderiv ℝ conifoldMap (conifoldInverse x)) (h5 v).symm
  rw [endForm, pullbackTwoForm_apply, h6 hv, h6 hv']
  exact congrArg (fun y => η y ![v, v']) h3

/-- The radial flows match. -/
theorem conifoldInverse_smul (s : ℝ) (W : Fin 2 → Fin 2 → ℂ) :
    conifoldInverse (0, Real.exp (s / 2) • W) = liouvilleFlow s (conifoldInverse (0, W)) := by
  have h1 : Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) := by
    rw [← Real.exp_add, add_halves]
  have h2 := Real.exp_pos (s / 2)
  have hz (k : Fin 4) : quadricPoint (Real.exp (s / 2) • W) k =
      (Real.exp (s / 2) : ℂ) * quadricPoint W k := by
    fin_cases k <;> simp [quadricPoint, -Complex.ofReal_exp] <;> ring
  have hr : √((∑ i, ∑ j, Complex.normSq ((Real.exp (s / 2) • W) i j)) / 4) =
      Real.exp (s / 2) * √((∑ i, ∑ j, Complex.normSq (W i j)) / 4) := by
    have h3 : (∑ i, ∑ j, Complex.normSq ((Real.exp (s / 2) • W) i j)) / 4 =
        Real.exp (s / 2) ^ 2 * ((∑ i, ∑ j, Complex.normSq (W i j)) / 4) := by
      simp [Fin.sum_univ_two, -Complex.ofReal_exp, Complex.normSq_ofReal]
      ring
    rw [h3, Real.sqrt_mul (by positivity), Real.sqrt_sq h2.le]
  rw [liouvilleFlow, h1]
  simp only [conifoldInverse, hz, hr, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  generalize Real.exp (s / 2) = r at h2
  refine Prod.ext ?_ ?_
  · ext k
    exact mul_div_mul_left _ _ h2.ne'
  · ext k
    simp
    ring

/-- The radial flows match after the retraction, too. -/
theorem coneCovector_smul (s : ℝ) (W : Fin 2 → Fin 2 → ℂ) :
    coneCovector (Real.exp (s / 2) • W) = liouvilleFlow s (coneCovector W) := by
  rw [coneCovector, conifoldInverse_smul, cotangentRetraction_liouvilleFlow, coneCovector]

/-- The radial flow stays near the cone. -/
theorem smul_mem_nearCone (s : ℝ) (hW : W ∈ nearCone) : Real.exp (s / 2) • W ∈ nearCone := by
  refine ⟨?_, ?_⟩
  · rw [conifoldInverse_smul]
    exact hW.1
  · rw [coneCovector_smul]
    exact smul_ne_zero (Real.exp_pos s).ne' hW.2

/-- The Liouville flow is linear. -/
theorem hasFDerivAt_liouvilleFlow (s : ℝ)
    (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (liouvilleFlow s) ((ContinuousLinearMap.fst ℝ _ _).prod
      (Real.exp s • ContinuousLinearMap.snd ℝ _ _)) a :=
  ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))).prod
      (Real.exp s • ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt

/-- The derivative of the covector at a larger matrix. -/
theorem fderiv_coneCovector_smul (s : ℝ) (hW : W ∈ nearCone) (v : Fin 2 → Fin 2 → ℂ) :
    fderiv ℝ coneCovector (Real.exp (s / 2) • W) v =
      Real.exp (-(s / 2)) • liouvilleFlow s (fderiv ℝ coneCovector W v) := by
  have h1 := ((contDiffAt_coneCovector (smul_mem_nearCone s hW)).differentiableAt
    (by simp)).hasFDerivAt.comp W ((hasFDerivAt_id W).const_smul (Real.exp (s / 2)))
  have h2 := (hasFDerivAt_liouvilleFlow s (coneCovector W)).comp W
    ((contDiffAt_coneCovector hW).differentiableAt (by simp)).hasFDerivAt
  have h3 := DFunLike.congr_fun ((h1.congr_of_eventuallyEq
    (Eventually.of_forall fun W => (coneCovector_smul s W).symm)).unique h2) v
  have h4 : Real.exp (s / 2) • fderiv ℝ coneCovector (Real.exp (s / 2) • W) v =
      liouvilleFlow s (fderiv ℝ coneCovector W v) := (map_smul _ _ _).symm.trans h3
  rw [← h4, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- Near infinity the form is that of the cotangent bundle. -/
theorem endForm_eq (hW : W ∈ nearCone) :
    endForm η W = pullbackTwoForm coneCovector (conifoldDiscrepancy η + canonicalForm) W := by
  have hg := (contDiffAt_coneCovector hW).differentiableAt (by simp)
  have hm := coneCovector_mem hW
  have h1 := conifoldMap_conifoldInverse_eventuallyEq hW
  have h2 : fderiv ℝ (fun W => conifoldMap (conifoldInverse (0, W))) W =
      (fderiv ℝ conifoldMap (coneCovector W)).comp (fderiv ℝ coneCovector W) :=
    h1.fderiv_eq.trans (fderiv_comp W
      ((contDiffAt_conifoldMap hm hW.2).differentiableAt (by simp)) hg)
  have h3 (v : Fin 2 → Fin 2 → ℂ) :
      fderiv ℝ coneCovector W v ∈ cotangentSphereTangent (coneCovector W) :=
    fderiv_mem_cotangentSphereTangent hg (by
      filter_upwards [isOpen_nearCone.mem_nhds hW] with W' hW' using coneCovector_mem hW') v
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl, endForm,
    pullbackTwoForm_apply, pullbackTwoForm_apply, h2, h1.eq_of_nhds]
  have h4 := conifoldDiscrepancy_tangent η hm hW.2 (h3 (v 0)) (h3 (v 1))
  exact (eq_add_of_sub_eq h4.symm)

/-- At the scale of the distance the form differs little from that of the cone. -/
theorem endForm_smul (s : ℝ) (hW : W ∈ nearCone) :
    endForm η (Real.exp (s / 2) • W) = pullbackTwoForm coneCovector
      (fun a => Real.exp (-s) • pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η) a +
        canonicalForm a) W := by
  have h1 : Real.exp (-s) = Real.exp (-(s / 2)) * Real.exp (-(s / 2)) := by
    rw [← Real.exp_add]
    ring_nf
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl,
    endForm_eq (smul_mem_nearCone s hW), pullbackTwoForm_apply, pullbackTwoForm_apply,
    fderiv_coneCovector_smul s hW, fderiv_coneCovector_smul s hW, coneCovector_smul]
  generalize coneCovector W = a
  generalize fderiv ℝ coneCovector W (v 0) = p
  generalize fderiv ℝ coneCovector W (v 1) = q
  have h2 (c : ℝ) (ξ : (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ)
      (u w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      ξ ![c • u, c • w] = c * c * ξ ![u, w] := by
    have h3 := ξ.map_smul_univ (fun _ => c) ![u, w]
    rw [Fin.prod_univ_two, smul_eq_mul] at h3
    rw [← h3]
    exact congrArg ξ (funext fun i => by fin_cases i <;> rfl)
  have h3 : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η) a ![p, q] =
      conifoldDiscrepancy η (liouvilleFlow s a) ![liouvilleFlow s p, liouvilleFlow s q] := by
    rw [pullbackTwoForm_apply, (hasFDerivAt_liouvilleFlow s a).fderiv]
    rfl
  have h4 : canonicalForm (liouvilleFlow s a) ![liouvilleFlow s p, liouvilleFlow s q] =
      Real.exp s * canonicalForm a ![p, q] := by
    rw [canonicalForm_apply, canonicalForm_apply]
    simp only [liouvilleFlow, real_inner_smul_left]
    ring
  rw [h2, ← h1]
  change _ * (conifoldDiscrepancy η (liouvilleFlow s a) _ + canonicalForm (liouvilleFlow s a) _) =
    Real.exp (-s) * pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η) a ![p, q] +
      canonicalForm a ![p, q]
  rw [h3, h4, mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- A family of linear maps, applied to a function: bounds for the values and the derivative. -/
theorem exists_forall_norm_apply_le {X V F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : X → V} {P : X → F →L[ℝ] G} {K : Set X}
    (hK : IsCompact K) (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (hP : ∀ x ∈ K, ContDiffAt ℝ ∞ P x) :
    ∃ C ≥ 0, ∀ x ∈ K, ∀ α : V → F, DifferentiableAt ℝ α (g x) → ‖P x (α (g x))‖ ≤ C * ‖α (g x)‖ ∧
      ‖fderiv ℝ (fun y => P y (α (g y))) x‖ ≤ C * (‖α (g x)‖ + ‖fderiv ℝ α (g x)‖) := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (f := P)
    fun x hx => (hP x hx).continuousAt.continuousWithinAt
  obtain ⟨A', hA'⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ P)
    fun x hx => ((hP x hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ g)
    fun x hx => ((hg x hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  refine ⟨|A| + |A'| + |A| * |B|, by positivity, fun x hx α hα => ?_⟩
  have h1 : HasFDerivAt (fun y => P y (α (g y))) _ x :=
    ((hP x hx).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hα.hasFDerivAt.comp x ((hg x hx).differentiableAt (by simp)).hasFDerivAt)
  have h2 : ‖P x‖ ≤ |A| := (hA x hx).trans (le_abs_self A)
  have h3 := abs_nonneg A
  have h4 := abs_nonneg A'
  have h5 := mul_nonneg h3 (abs_nonneg B)
  constructor
  · exact ((P x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h2.trans (by linarith)) (norm_nonneg _))
  · rw [h1.fderiv]
    have h6 : ‖(P x).comp ((fderiv ℝ α (g x)).comp (fderiv ℝ g x))‖ ≤
        |A| * (‖fderiv ℝ α (g x)‖ * |B|) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h2
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          ((hB x hx).trans (le_abs_self B)) (norm_nonneg _))) (norm_nonneg _) h3)
    have h7 : ‖(fderiv ℝ P x).flip (α (g x))‖ ≤ |A'| * ‖α (g x)‖ :=
      ((fderiv ℝ P x).flip.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.opNorm_flip _).trans_le ((hA' x hx).trans (le_abs_self A')))
        (norm_nonneg _))
    refine ((norm_add_le _ _).trans (add_le_add h6 h7)).trans ?_
    have h8 := norm_nonneg (fderiv ℝ α (g x))
    have h9 := norm_nonneg (α (g x))
    have h10 : 0 ≤ (|A| + |A'|) * ‖fderiv ℝ α (g x)‖ + (|A| + |A| * |B|) * ‖α (g x)‖ := by
      positivity
    linarith

set_option maxSynthPendingDepth 3 in
/-- A pullback is bounded by the form, and so is its derivative. -/
theorem exists_forall_norm_pullbackTwoForm_le {X V : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] {g : X → V} {K : Set X}
    (hK : IsCompact K) (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) :
    ∃ C ≥ 0, ∀ x ∈ K, ∀ α : V → V [⋀^Fin 2]→L[ℝ] ℝ, DifferentiableAt ℝ α (g x) →
      ‖pullbackTwoForm g α x‖ ≤ C * ‖α (g x)‖ ∧ ‖fderiv ℝ (pullbackTwoForm g α) x‖ ≤
        C * (‖α (g x)‖ + ‖fderiv ℝ α (g x)‖) := by
  let P (x : X) : (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] X [⋀^Fin 2]→L[ℝ] ℝ :=
    ContinuousLinearMap.toTwoForm.comp (pullbackBilinear (fderiv ℝ g x))
  have hP (x : X) (hx : x ∈ K) : ContDiffAt ℝ ∞ P x := contDiffAt_const.clm_comp
    ((contDiff_pullbackBilinear (V := V) (X := X)).contDiffAt.comp x
      ((hg x hx).fderiv_right (by simp)))
  obtain ⟨C, hC0, hC⟩ := exists_forall_norm_apply_le hK hg hP
  refine ⟨C, hC0, fun x hx α hα => ?_⟩
  have h1 : pullbackTwoForm g α = fun y => P y (α (g y)) :=
    funext fun y => (toTwoForm_pullbackBilinear _ _).symm
  rw [h1]
  exact hC x hx α hα

/-- The matrices of the cone of length one. -/
def unitCone : Set (Fin 2 → Fin 2 → ℂ) :=
  {W | W 0 0 * W 1 1 - W 0 1 * W 1 0 = 0} ∩ Metric.sphere 0 1

/-- They form a compact set. -/
theorem isCompact_unitCone : IsCompact unitCone :=
  (isCompact_sphere 0 1).inter_left (isClosed_eq (by fun_prop) continuous_const)

/-- They have a covector that is not zero. -/
theorem unitCone_subset : unitCone ⊆ nearCone := by
  intro W hW
  have h0 : W ≠ 0 := ne_zero_of_mem_unit_sphere ⟨W, hW.2⟩
  refine snd_mem_nearCone (x := (columnLine W, W)) (columnLine_mem hW.1 fun h => h0 ?_) h0
  refine funext fun i => funext fun j => Complex.normSq_eq_zero.1 ?_
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Complex.normSq_nonneg _).1 h i (Finset.mem_univ i)) j (Finset.mem_univ j)

set_option maxSynthPendingDepth 3 in
/-- The form is bounded with its derivative at the matrices whose covector is large. -/
theorem exists_forall_norm_endForm_le (hη : IsKahlerForm η) (hη' : IsAsymptoticToConeForm η)
    {K : Set (Fin 2 → Fin 2 → ℂ)} (hK : IsCompact K)
    (hKc : ∀ W ∈ K, W ∈ nearCone ∧ ‖(coneCovector W).2‖ = 1) :
    ∃ B ≥ 0, ∀ W ∈ K, ∀ s ≥ 0, ‖endForm η (Real.exp (s / 2) • W)‖ ≤ B ∧
      ‖fderiv ℝ (endForm η) (Real.exp (s / 2) • W)‖ * Real.exp (s / 2) ≤ B := by
  obtain ⟨ε, hε, h⟩ := hη'
  obtain ⟨C₀, hC₀⟩ := h 0
  obtain ⟨C₁, hC₁⟩ := h 1
  obtain ⟨A, hA0, hA⟩ := exists_forall_norm_pullbackTwoForm_le hK fun W hW =>
    contDiffAt_coneCovector (hKc W hW).1
  refine ⟨A * ((|C₀| + ‖canonicalForm (0, 0)‖) + |C₁|), by positivity, fun W hW s hs => ?_⟩
  obtain ⟨hWc, hW1⟩ := hKc W hW
  have hm := coneCovector_mem hWc
  let β := pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η)
  have hβ : DifferentiableAt ℝ β (coneCovector W) := by
    refine (contDiffAt_pullbackTwoForm (f := liouvilleFlow s) (a := coneCovector W)
      (contDiffAt_conifoldDiscrepancy hη.1 (b := liouvilleFlow s (coneCovector W))
        (fst_ne_zero (a := coneCovector W) hm) ?_) ?_).differentiableAt (by simp)
    · rw [cotangentRetraction_liouvilleFlow, cotangentRetraction_eq hm]
      exact smul_ne_zero (Real.exp_pos s).ne' hWc.2
    · exact contDiffAt_fst.prodMk (contDiffAt_snd.const_smul (Real.exp s))
  have h1 (C : ℝ) : Real.exp (-s) * (C * Real.exp ((1 - ε) * s)) ≤ |C| := by
    have h1 : Real.exp (-s) * Real.exp ((1 - ε) * s) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by nlinarith)
    calc _ = C * (Real.exp (-s) * Real.exp ((1 - ε) * s)) := by ring
      _ ≤ |C| * (Real.exp (-s) * Real.exp ((1 - ε) * s)) := by
        gcongr
        exact le_abs_self C
      _ ≤ |C| := mul_le_of_le_one_right (abs_nonneg C) h1
  have h2 : ‖Real.exp (-s) • β (coneCovector W) + canonicalForm (coneCovector W)‖ ≤
      |C₀| + ‖canonicalForm (0, 0)‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [canonicalForm_eq_const]))
    have h2 := hC₀ s hs _ hm hW1
    rw [norm_iteratedFDeriv_zero] at h2
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (h1 C₀)
  have h3 : HasFDerivAt (fun a => Real.exp (-s) • β a + canonicalForm a)
      (Real.exp (-s) • fderiv ℝ β (coneCovector W)) (coneCovector W) := by
    rw [canonicalForm_eq_const]
    exact (hβ.hasFDerivAt.fun_const_smul (Real.exp (-s))).add_const (canonicalForm (0, 0))
  have h4 : ‖fderiv ℝ (fun a => Real.exp (-s) • β a + canonicalForm a) (coneCovector W)‖ ≤
      |C₁| := by
    have h2 := hC₁ s hs _ hm hW1
    rw [norm_iteratedFDeriv_one] at h2
    rw [h3.fderiv, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (h1 C₁)
  obtain ⟨h5, h6⟩ := hA W hW _ h3.differentiableAt
  have h7 : (fun W => endForm η (Real.exp (s / 2) • W)) =ᶠ[𝓝 W] pullbackTwoForm coneCovector
      (fun a => Real.exp (-s) • β a + canonicalForm a) := by
    filter_upwards [isOpen_nearCone.mem_nhds hWc] with W' hW' using endForm_smul s hW'
  constructor
  · rw [h7.eq_of_nhds]
    refine h5.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hA0)
    exact le_add_of_nonneg_right (abs_nonneg _)
  · have h8 := ((contDiffAt_endForm hη (smul_mem_nearCone s hWc)).differentiableAt
      (by simp)).hasFDerivAt.comp W ((hasFDerivAt_id W).const_smul (Real.exp (s / 2)))
    have h9 : Real.exp (s / 2) • fderiv ℝ (endForm η) (Real.exp (s / 2) • W) = fderiv ℝ
        (pullbackTwoForm coneCovector (fun a => Real.exp (-s) • β a + canonicalForm a)) W := by
      rw [← h7.fderiv_eq, HasFDerivAt.fderiv (f := fun W => endForm η (Real.exp (s / 2) • W)) h8]
      ext v w
      simp
    rw [mul_comm, ← Real.norm_of_nonneg (Real.exp_pos (s / 2)).le, ← norm_smul,
      Real.norm_of_nonneg (Real.exp_pos (s / 2)).le, h9]
    exact h6.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h4) hA0)

/-- **Two-forms near infinity**: the form is closed and bounded, and its derivative is bounded at
the scale of the distance. -/
theorem exists_forall_endForm (hη : IsKahlerForm η) (hη' : IsAsymptoticToConeForm η) :
    ∃ r > 0, ∃ B R, 0 < R ∧ ∀ x ∈ resolvedConifold, R ≤ ‖x.2‖ → ∀ W ∈ Metric.ball x.2 (r * ‖x.2‖),
      ContDiffAt ℝ ∞ (endForm η) W ∧ _root_.extDeriv (endForm η) W = 0 ∧ ‖endForm η W‖ ≤ B ∧
        ‖fderiv ℝ (endForm η) W‖ * ‖x.2‖ ≤ B := by
  obtain ⟨r, hr, hrc⟩ := isCompact_unitCone.exists_cthickening_subset_open isOpen_nearCone
    unitCone_subset
  have hK := isCompact_unitCone.cthickening (r := r)
  have hc : ContinuousOn (fun W => ‖(coneCovector W).2‖) (Metric.cthickening r unitCone) :=
    fun W hW => (continuous_snd.continuousAt.comp
      (contDiffAt_coneCovector (hrc hW)).continuousAt).norm.continuousWithinAt
  obtain ⟨a, ha, hKa⟩ := hK.exists_forall_le' hc fun W hW => norm_pos_iff.2 (hrc hW).2
  let ψ (W : Fin 2 → Fin 2 → ℂ) := Real.exp (-Real.log ‖(coneCovector W).2‖ / 2) • W
  have hψ : ContinuousOn ψ (Metric.cthickening r unitCone) :=
    ((hc.log fun W hW => norm_ne_zero_iff.2 (hrc hW).2).neg.div_const 2).rexp.smul continuousOn_id
  obtain ⟨B, hB0, hB⟩ := exists_forall_norm_endForm_le hη hη' (hK.image_of_continuousOn hψ) (by
    rintro _ ⟨W, hW, rfl⟩
    refine ⟨smul_mem_nearCone _ (hrc hW), ?_⟩
    have h1 := norm_pos_iff.2 (hrc hW).2
    rw [coneCovector_smul, liouvilleFlow, norm_smul, Real.norm_eq_abs, Real.abs_exp, Real.exp_neg,
      Real.exp_log h1, inv_mul_cancel₀ h1.ne'])
  refine ⟨r, hr, max B (B * Real.exp (-Real.log a / 2)), Real.exp (-Real.log a / 2), Real.exp_pos _,
    fun x hx hxR W hW => ?_⟩
  have hρ : 0 < ‖x.2‖ := (Real.exp_pos _).trans_le hxR
  have hx0 : ‖x.2‖⁻¹ • x.2 ∈ unitCone := by
    refine ⟨?_, by simp [norm_smul, hρ.ne']⟩
    have h1 := det_eq_zero (n := x.1) (W := x.2) hx
    simp
    linear_combination (‖x.2‖⁻¹ : ℂ) ^ 2 * h1
  have hW0 : ‖x.2‖⁻¹ • W ∈ Metric.cthickening r unitCone := by
    refine Metric.mem_cthickening_of_dist_le _ _ r unitCone hx0 ?_
    rw [dist_smul₀, norm_inv, norm_norm, inv_mul_le_iff₀ hρ, mul_comm]
    exact (Metric.mem_ball.1 hW).le
  obtain ⟨s, hs0, hsW, hsa⟩ : ∃ s ≥ 0, Real.exp (s / 2) • ψ (‖x.2‖⁻¹ • W) = W ∧
      ‖x.2‖ ≤ Real.exp (-Real.log a / 2) * Real.exp (s / 2) := by
    have h1 := Real.log_le_log ha (hKa _ hW0)
    have h2 := (Real.le_log_iff_exp_le hρ).2 hxR
    refine ⟨Real.log ‖(coneCovector (‖x.2‖⁻¹ • W)).2‖ + 2 * Real.log ‖x.2‖, by linarith, ?_, ?_⟩
    · rw [smul_smul, ← Real.exp_add]
      ring_nf
      rw [Real.exp_log hρ, smul_inv_smul₀ hρ.ne']
    · rw [← Real.exp_add, ← Real.log_le_iff_le_exp hρ]
      linarith
  obtain ⟨h1, h2⟩ := hB _ (mem_image_of_mem ψ hW0) s hs0
  have hWc : W ∈ nearCone := hsW ▸ smul_mem_nearCone s (smul_mem_nearCone _ (hrc hW0))
  rw [hsW] at h1 h2
  refine ⟨contDiffAt_endForm hη hWc, extDeriv_endForm hη hWc, h1.trans (le_max_left _ _),
    le_trans ?_ (le_max_right _ _)⟩
  calc _ ≤ ‖fderiv ℝ (endForm η) W‖ * (Real.exp (-Real.log a / 2) * Real.exp (s / 2)) := by gcongr
    _ = ‖fderiv ℝ (endForm η) W‖ * Real.exp (s / 2) * Real.exp (-Real.log a / 2) := by ring
    _ ≤ _ := by gcongr

end BareCurves
