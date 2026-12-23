/-
Matrix functions of positive determinant on a closed manifold of dimension at most four, up to
homotopy.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.SlitFrame
import Canon.Lemmas.Gauge.QuaternionMatrix
import Canon.Lemmas.Manifold.P1Structure
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Matrix functions of positive determinant on a manifold of dimension at most four

A continuous function on a closed manifold of dimension at most four, whose values are complex
matrices of size three with positive real determinant, is homotopic through such functions to one
whose values are unit quaternions.  For it is near a smooth function, the first column of which
avoids a half-line, and a frame that depends on this column alone deforms to the identity.

## Main definitions

* `Manifold.P1Lift.PosDet`: the matrices of positive real determinant.
* `Manifold.P1Lift.quaternionBlock`: the matrix of a unit quaternion.

## Main results

* `Manifold.P1Lift.exists_homotopic_quaternionBlock`: deformation to the unit quaternions.
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator
open Set Metric Module Topology Matrix

noncomputable section

namespace Manifold.P1Lift

/-- The complex matrices of size three with positive real determinant. -/
abbrev PosDet : Type := {A : Matrix (Fin 3) (Fin 3) ℂ // HasPosDet A}

/-- The group of unit quaternions. -/
private abbrev X := sphere (0 : ℍ[ℝ]) 1

/-- Products of matrices of positive determinant. -/
theorem HasPosDet.mul {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : HasPosDet A) (hB : HasPosDet B) :
    HasPosDet (A * B) := by
  obtain ⟨r, hr, h⟩ := hA
  obtain ⟨s, hs, h'⟩ := hB
  exact ⟨r * s, mul_pos hr hs, by rw [det_mul, h, h', Complex.ofReal_mul]⟩

/-- A matrix of determinant one has positive determinant. -/
theorem HasPosDet.of_det_eq_one {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det = 1) : HasPosDet A :=
  ⟨1, one_pos, by rw [hA, Complex.ofReal_one]⟩

variable {M : Type*} [TopologicalSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A homotopy of matrix functions from a continuous family. -/
private theorem homotopic_of_continuous {g g' : C(M, PosDet)}
    {K : unitInterval → M → Matrix (Fin 3) (Fin 3) ℂ}
    (hK : Continuous fun p : unitInterval × M => K p.1 p.2) (hd : ∀ t x, HasPosDet (K t x))
    (h0 : ∀ x, K 0 x = g x) (h1 : ∀ x, K 1 x = g' x) : g.Homotopic g' :=
  ⟨{ toFun := fun p => ⟨K p.1 p.2, hd _ _⟩
     continuous_toFun := hK.subtype_mk _
     map_zero_left := fun x => Subtype.ext (h0 x)
     map_one_left := fun x => Subtype.ext (h1 x) }⟩

/-- The last column multiplied by a number of modulus one which makes the determinant positive. -/
private def fixDet (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  A * diagonal ![1, 1, (‖A.det‖ : ℂ) / A.det]

/-- The determinant has become positive. -/
private theorem hasPosDet_fixDet {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0) :
    HasPosDet (fixDet A) :=
  ⟨‖A.det‖, norm_pos_iff.2 hA, by
    rw [fixDet, det_mul, det_diagonal, Fin.prod_univ_three]
    simp [mul_div_cancel₀ _ hA]⟩

/-- A matrix of positive determinant stays the same. -/
private theorem fixDet_of_hasPosDet {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : HasPosDet A) :
    fixDet A = A := by
  obtain ⟨r, hr, h⟩ := hA
  have h1 : (‖A.det‖ : ℂ) / A.det = 1 := by
    rw [h, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self (Complex.ofReal_ne_zero.2 hr.ne')]
  rw [fixDet, h1, show (![1, 1, 1] : Fin 3 → ℂ) = fun _ => 1 by ext i; fin_cases i <;> rfl,
    diagonal_one, mul_one]

/-- The new matrix depends smoothly on an invertible matrix. -/
private theorem contDiffAt_fixDet {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0) :
    ContDiffAt ℝ ∞ fixDet A := by
  have h1 : ContDiffAt ℝ ∞ (fun A : Matrix (Fin 3) (Fin 3) ℂ => A.det) A := by
    simp only [det_fin_three]
    have h := fun i j => Gauge.contDiffAt_entry A i j
    exact (((((((h _ _).mul (h _ _)).mul (h _ _)).sub (((h _ _).mul (h _ _)).mul (h _ _))).sub
      (((h _ _).mul (h _ _)).mul (h _ _))).add (((h _ _).mul (h _ _)).mul (h _ _))).add
      (((h _ _).mul (h _ _)).mul (h _ _))).sub (((h _ _).mul (h _ _)).mul (h _ _))
  have h2 : ContDiffAt ℝ ∞ (fun A : Matrix (Fin 3) (Fin 3) ℂ => (‖A.det‖ : ℂ) / A.det) A := by
    simp only [div_eq_mul_inv]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp A (h1.norm ℝ hA)).mul (h1.inv hA)
  refine contDiffAt_id.mul (Gauge.contDiffAt_of_entries fun i j => ?_)
  rcases eq_or_ne i j with rfl | hij
  · simp only [diagonal_apply_eq]
    fin_cases i
    exacts [contDiffAt_const, contDiffAt_const, h2]
  · simp only [diagonal_apply_ne _ hij]
    exact contDiffAt_const

/-- The new matrix of a continuous family. -/
private theorem continuous_fixDet {Y : Type*} [TopologicalSpace Y]
    {f : Y → Matrix (Fin 3) (Fin 3) ℂ} (hf : Continuous f) (h : ∀ y, (f y).det ≠ 0) :
    Continuous fun y => fixDet (f y) :=
  continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (contDiffAt_fixDet (h y)).continuousAt hf.continuousAt

/-- The matrix of size three of a quaternion that is not zero. -/
private theorem hasPosDet_block {q : ℍ[ℝ]} (hq : q ≠ 0) :
    HasPosDet (Gauge.firstRowBlock (Pi.single 0 1) (Quaternion.toMatrix q)) :=
  ⟨Quaternion.normSq q, lt_of_le_of_ne Quaternion.normSq_nonneg
    (Quaternion.normSq_ne_zero.2 hq).symm, by
      rw [Gauge.det_firstRowBlock, Pi.single_eq_same, one_mul, Quaternion.det_toMatrix]⟩

/-- The block matrix depends continuously on the block. -/
private theorem continuous_firstRowBlock {Y : Type*} [TopologicalSpace Y] {r : Y → Fin 3 → ℂ}
    {B : Y → Matrix (Fin 2) (Fin 2) ℂ} (hr : Continuous r) (hB : Continuous B) :
    Continuous fun y => Gauge.firstRowBlock (r y) (B y) := by
  refine continuous_matrix fun i j => ?_
  induction i using Fin.cases with
  | zero => exact (continuous_apply j).comp hr
  | succ i =>
    induction j using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact hB.matrix_elem i j

/-- A unit quaternion as a matrix of size three: a one and the matrix of the quaternion in `SU(2)`
along the diagonal. -/
def quaternionBlock : C(sphere (0 : ℍ[ℝ]) 1, PosDet) where
  toFun q := ⟨Gauge.firstRowBlock (Pi.single 0 1) (Quaternion.toMatrix q), hasPosDet_block
    (norm_ne_zero_iff.1 (by simp))⟩
  continuous_toFun := (continuous_firstRowBlock continuous_const
    (Quaternion.toMatrixCLM.continuous.comp continuous_subtype_val)).subtype_mk _

/-- The value of the matrix of a unit quaternion. -/
theorem coe_quaternionBlock (q : sphere (0 : ℍ[ℝ]) 1) : (quaternionBlock q : Matrix _ _ ℂ) =
    Gauge.firstRowBlock (Pi.single 0 1) (Quaternion.toMatrix q) := rfl

/-- The matrix of the unit. -/
theorem coe_quaternionBlock_one :
    (quaternionBlock 1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  rw [coe_quaternionBlock, show ((1 : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = 1 from rfl, map_one]
  conv_rhs => rw [← Gauge.firstRowBlock_eq_self (Y := 1) fun i =>
    Matrix.one_apply_ne (Fin.succ_ne_zero i), Matrix.submatrix_one _ (Fin.succ_injective 2)]
  refine congrArg (fun r => Gauge.firstRowBlock r 1) (funext fun j => ?_)
  rw [Matrix.one_apply, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The quaternion whose matrix has the first column of a given matrix. -/
private def columnQuaternion : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℍ[ℝ] where
  toFun B := ⟨(B 0 0).re, (B 0 0).im, -(B 1 0).re, (B 1 0).im⟩
  map_add' _ _ := Quaternion.ext _ _ rfl rfl (neg_add _ _) rfl
  map_smul' r _ := Quaternion.ext _ _ (Complex.smul_re _ _) (Complex.smul_im _ _)
    ((congrArg Neg.neg (Complex.smul_re _ _)).trans (smul_neg r _).symm) (Complex.smul_im _ _)

/-- The first column of the matrix of this quaternion. -/
private theorem toMatrix_columnQuaternion (B : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    Quaternion.toMatrix (columnQuaternion B) i 0 = B i 0 := by
  rw [Quaternion.toMatrix_apply]
  fin_cases i
  · exact Complex.re_add_im _
  · change -((-(B 1 0).re : ℝ) : ℂ) + (B 1 0).im * Complex.I = B 1 0
    rw [Complex.ofReal_neg, neg_neg, Complex.re_add_im]

/-- A matrix function with the first column `(1, 0, 0)` deforms to the unit quaternions. -/
private theorem exists_homotopic_of_column (g : C(M, PosDet))
    (hg : ∀ x i, (g x : Matrix (Fin 3) (Fin 3) ℂ) i 0 = if i = 0 then 1 else 0) :
    ∃ u : C(M, X), g.Homotopic (quaternionBlock.comp u) := by
  have hgc : Continuous fun x => (g x : Matrix (Fin 3) (Fin 3) ℂ) :=
    continuous_subtype_val.comp g.continuous
  let B : M → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    (g x : Matrix (Fin 3) (Fin 3) ℂ).submatrix Fin.succ Fin.succ
  have hB : Continuous B := hgc.matrix_submatrix _ _
  have hgB : ∀ x, Gauge.firstRowBlock ((g x : Matrix (Fin 3) (Fin 3) ℂ) 0) (B x) = g x := fun x =>
    Gauge.firstRowBlock_eq_self fun i => by rw [hg, if_neg (Fin.succ_ne_zero i)]
  have hdet : ∀ x, ∃ r : ℝ, 0 < r ∧ (B x).det = r := fun x => by
    obtain ⟨r, hr, h⟩ := (g x).2
    refine ⟨r, hr, ?_⟩
    have h1 := congrArg det (hgB x)
    rwa [Gauge.det_firstRowBlock, hg, if_pos rfl, one_mul, h] at h1
  let q : M → ℍ[ℝ] := fun x => columnQuaternion (B x)
  have hq : Continuous q := columnQuaternion.continuous_of_finiteDimensional.comp hB
  have hq0 : ∀ x, q x ≠ 0 := fun x h => by
    obtain ⟨r, hr, h1⟩ := hdet x
    have h2 : ∀ i, B x i 0 = 0 := fun i => (toMatrix_columnQuaternion (B x) i).symm.trans (by
      rw [show columnQuaternion (B x) = 0 from h, map_zero, Matrix.zero_apply])
    rw [det_eq_zero_of_column_eq_zero 0 h2] at h1
    exact hr.ne (Complex.ofReal_injective h1)
  have hnorm : ∀ x, ‖q x‖ ≠ 0 := fun x => norm_ne_zero_iff.2 (hq0 x)
  have hu : ∀ x, ‖q x‖⁻¹ • q x ∈ sphere (0 : ℍ[ℝ]) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hnorm x)]
  let u : C(M, X) := ⟨fun x => ⟨_, hu x⟩, ((hq.norm.inv₀ hnorm).smul hq).subtype_mk hu⟩
  refine ⟨u, ?_⟩
  have ht : Continuous fun p : unitInterval × M => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hs : ∀ t : unitInterval, 0 ≤ 1 - (t : ℝ) := fun t => by linarith [t.2.2]
  -- the rest of the first row is removed
  have hB' : ∀ x, HasPosDet (Gauge.firstRowBlock (Pi.single 0 1) (B x)) := fun x => by
    rw [HasPosDet, Gauge.det_firstRowBlock, Pi.single_eq_same, one_mul]
    exact hdet x
  let g₁ : C(M, PosDet) := ⟨fun x => ⟨_, hB' x⟩,
    (continuous_firstRowBlock continuous_const hB).subtype_mk _⟩
  have h1 : g.Homotopic g₁ := homotopic_of_continuous
    (K := fun t x => Gauge.firstRowBlock ((1 - (t : ℝ)) • (g x : Matrix (Fin 3) (Fin 3) ℂ) 0 +
      (t : ℝ) • (Pi.single 0 1 : Fin 3 → ℂ)) (B x))
    (continuous_firstRowBlock (((continuous_const.sub ht).smul
      ((continuous_apply 0).comp (hgc.comp continuous_snd))).add (ht.smul continuous_const))
        (hB.comp continuous_snd))
    (fun t x => by
      obtain ⟨r, hr, h⟩ := hdet x
      refine ⟨r, hr, ?_⟩
      rw [Gauge.det_firstRowBlock, h, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hg, if_pos rfl,
        Pi.single_eq_same, ← add_smul, sub_add_cancel, one_smul, one_mul])
    (fun x => by
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact hgB x)
    fun x => by simp [g₁]
  -- the second column of the block becomes that of a quaternion
  let g₂ : C(M, PosDet) := ⟨fun x => ⟨_, hasPosDet_block (hq0 x)⟩,
    (continuous_firstRowBlock continuous_const
      (Quaternion.toMatrixCLM.continuous.comp hq)).subtype_mk _⟩
  have h2 : g₁.Homotopic g₂ := homotopic_of_continuous
    (K := fun t x => Gauge.firstRowBlock (Pi.single 0 1)
      ((1 - (t : ℝ)) • B x + (t : ℝ) • Quaternion.toMatrix (q x)))
    (continuous_firstRowBlock continuous_const (((continuous_const.sub ht).smul
      (hB.comp continuous_snd)).add
        (ht.smul (Quaternion.toMatrixCLM.continuous.comp (hq.comp continuous_snd)))))
    (fun t x => by
      obtain ⟨r, hr, h⟩ := hdet x
      have hn : 0 < Quaternion.normSq (q x) := lt_of_le_of_ne Quaternion.normSq_nonneg
        (Quaternion.normSq_ne_zero.2 (hq0 x)).symm
      refine ⟨(1 - t) * r + t * Quaternion.normSq (q x), ?_, ?_⟩
      · rcases (hs t).eq_or_lt with h3 | h3
        · rw [← h3, zero_mul, zero_add, show (t : ℝ) = 1 by linarith, one_mul]
          exact hn
        · exact add_pos_of_pos_of_nonneg (mul_pos h3 hr) (mul_nonneg t.2.1 hn.le)
      · have h3 := Quaternion.det_toMatrix (q x)
        rw [det_fin_two] at h h3
        rw [Gauge.det_firstRowBlock, Pi.single_eq_same, one_mul, det_fin_two]
        simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        rw [toMatrix_columnQuaternion, toMatrix_columnQuaternion] at h3 ⊢
        push_cast
        linear_combination (1 - (t : ℂ)) * h + (t : ℂ) * h3)
    (fun x => by simp [g₁])
    fun x => by
      simp only [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
      rfl
  -- the quaternion becomes a unit
  have h3 : g₂.Homotopic (quaternionBlock.comp u) := homotopic_of_continuous
    (K := fun t x => Gauge.firstRowBlock (Pi.single 0 1)
      (Quaternion.toMatrix ((1 - (t : ℝ) + t * ‖q x‖⁻¹) • q x)))
    (continuous_firstRowBlock continuous_const (Quaternion.toMatrixCLM.continuous.comp
      (((continuous_const.sub ht).add (ht.mul ((hq.comp continuous_snd).norm.inv₀
        fun p => hnorm p.2))).smul (hq.comp continuous_snd))))
    (fun t x => hasPosDet_block (smul_ne_zero (ne_of_gt (by
      have h4 : 0 < ‖q x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hq0 x))
      rcases (hs t).eq_or_lt with h3 | h3
      · rw [← h3, zero_add, show (t : ℝ) = 1 by linarith, one_mul]
        exact h4
      · exact add_pos_of_pos_of_nonneg h3 (mul_nonneg t.2.1 h4.le))) (hq0 x)))
    (fun x => by
      simp only [Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul]
      rfl)
    fun x => by
      simp only [Set.Icc.coe_one, sub_self, one_mul, zero_add]
      rfl
  exact (h1.trans h2).trans h3

/-- Near a matrix function of positive determinant there is a smooth one, and the determinant does
not vanish on the segments between them. -/
private theorem exists_smooth_near [CompactSpace M] [T2Space M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, F) ∞ M] (g : C(M, PosDet)) : ∃ P : M → Matrix (Fin 3) (Fin 3) ℂ,
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ) ∞ P ∧ ∀ (t : unitInterval) (x : M),
        ((1 - (t : ℝ)) • (g x : Matrix (Fin 3) (Fin 3) ℂ) + (t : ℝ) • P x).det ≠ 0 := by
  have hgc : Continuous fun x => (g x : Matrix (Fin 3) (Fin 3) ℂ) :=
    continuous_subtype_val.comp g.continuous
  have hU : IsOpen {A : Matrix (Fin 3) (Fin 3) ℂ | 0 < A.det.re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_id.matrix_det)
  obtain ⟨δ, hδ, h⟩ := (isCompact_range hgc).exists_thickening_subset_open hU (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨r, hr, hx⟩ := (g x).2
    rw [mem_ofPred_eq, hx]
    exact hr)
  obtain ⟨P, hP, -⟩ := hgc.exists_contMDiff_approx 𝓘(ℝ, F) ⊤ (continuous_const (y := δ))
    fun _ => hδ
  refine ⟨P, P.contMDiff, fun t x h0 => ?_⟩
  have h1 : (1 - (t : ℝ)) • (g x : Matrix (Fin 3) (Fin 3) ℂ) + (t : ℝ) • P x ∈
      {A : Matrix (Fin 3) (Fin 3) ℂ | 0 < A.det.re} := by
    refine h (mem_thickening_iff.2 ⟨_, ⟨x, rfl⟩, ?_⟩)
    rw [dist_eq_norm, show (1 - (t : ℝ)) • (g x : Matrix (Fin 3) (Fin 3) ℂ) + (t : ℝ) • P x - g x =
      (t : ℝ) • (P x - g x) by module, norm_smul, Real.norm_of_nonneg t.2.1, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg t.2.2).trans_lt (hP x)
  rw [mem_ofPred_eq, h0] at h1
  exact lt_irrefl _ h1

/-- The segment between two continuous matrix functions. -/
private theorem continuous_segment {A B : M → Matrix (Fin 3) (Fin 3) ℂ} (hA : Continuous A)
    (hB : Continuous B) :
    Continuous fun p : unitInterval × M => (1 - (p.1 : ℝ)) • A p.2 + (p.1 : ℝ) • B p.2 :=
  have ht : Continuous fun p : unitInterval × M => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  ((continuous_const.sub ht).smul (hA.comp continuous_snd)).add (ht.smul (hB.comp continuous_snd))

/-- A matrix function of positive determinant is homotopic to a smooth one. -/
theorem exists_contMDiff_homotopic [CompactSpace M] [T2Space M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, F) ∞ M] (g : C(M, PosDet)) : ∃ g' : C(M, PosDet), g.Homotopic g' ∧
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ) ∞ fun x => (g' x).1 := by
  obtain ⟨P, hP, hdet⟩ := exists_smooth_near (F := F) g
  have hgc : Continuous fun x => (g x).1 := continuous_subtype_val.comp g.continuous
  have hP0 : ∀ x, (P x).det ≠ 0 := fun x => by simpa using hdet 1 x
  refine ⟨⟨fun x => ⟨_, hasPosDet_fixDet (hP0 x)⟩,
    (continuous_fixDet hP.continuous hP0).subtype_mk _⟩, homotopic_of_continuous
    (continuous_fixDet (continuous_segment hgc hP.continuous) fun p => hdet p.1 p.2)
    (fun t x => hasPosDet_fixDet (hdet t x)) (fun x => ?_) fun x => ?_, fun x => ?_⟩
  · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact fixDet_of_hasPosDet (g x).2
  · simp only [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
    rfl
  · exact (contDiffAt_fixDet (hP0 x)).contMDiffAt.comp x (hP x)

/-- The inverse frame depends continuously on the matrix. -/
private theorem continuous_slitFrame {Y : Type*} [TopologicalSpace Y]
    {f : Y → Matrix (Fin 3) (Fin 3) ℂ} (hf : Continuous f) (h : ∀ y, Gauge.OffSlit (f y)) :
    Continuous fun y => (Gauge.slitFrame (f y)).adjugate :=
  (continuous_iff_continuousAt.2 fun y =>
    (Gauge.contDiffAt_slitFrame (h y)).continuousAt.comp hf.continuousAt).matrix_adjugate

/-- Multiplication with the inverse frame keeps the determinant positive. -/
private theorem hasPosDet_slitFrame_mul {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : Gauge.OffSlit A)
    (hB : HasPosDet B) : HasPosDet ((Gauge.slitFrame A).adjugate * B) :=
  HasPosDet.mul (HasPosDet.of_det_eq_one (by rw [det_adjugate, Gauge.det_slitFrame hA, one_pow])) hB

/-- Multiplication with the frames along the segment from a matrix function to the identity. -/
private theorem homotopic_slitFrame_mul {Y : M → Matrix (Fin 3) (Fin 3) ℂ} (hYc : Continuous Y)
    (hY : ∀ x, Gauge.OffSlit (Y x)) {g k : C(M, PosDet)}
    (hk : ∀ x, (k x : Matrix (Fin 3) (Fin 3) ℂ) = (Gauge.slitFrame (Y x)).adjugate * (g x).1) :
    k.Homotopic g := by
  have hseg : ∀ p : unitInterval × M, Gauge.OffSlit ((1 - (p.1 : ℝ)) • Y p.2 + (p.1 : ℝ) • 1) :=
    fun p => (hY p.2).segment p.1.2
  have hc := (continuous_slitFrame (continuous_segment hYc continuous_const) hseg).mul
    ((continuous_subtype_val.comp g.continuous).comp continuous_snd)
  refine homotopic_of_continuous hc (fun t x => hasPosDet_slitFrame_mul (hseg (t, x)) (g x).2)
    (fun x => ?_) fun x => ?_
  · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact (hk x).symm
  · simp only [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add, Gauge.slitFrame_one,
      adjugate_one, one_mul]

/-- A matrix function the first column of which is off the slit deforms to the unit quaternions. -/
private theorem exists_homotopic_of_offSlit (g : C(M, PosDet))
    (hg : ∀ x, Gauge.OffSlit (g x).1) : ∃ u : C(M, X), g.Homotopic (quaternionBlock.comp u) := by
  have hgc : Continuous fun x => (g x).1 := continuous_subtype_val.comp g.continuous
  let k : C(M, PosDet) := ⟨fun x => ⟨_, hasPosDet_slitFrame_mul (hg x) (g x).2⟩,
    ((continuous_slitFrame hgc hg).mul hgc).subtype_mk _⟩
  obtain ⟨u, hu⟩ := exists_homotopic_of_column k fun x i =>
    Gauge.adjugate_slitFrame_mul_apply_zero (hg x) i
  exact ⟨u, (homotopic_slitFrame_mul hgc hg fun _ => rfl).symm.trans hu⟩

/-- **Deformation to the unit quaternions.**  On a closed manifold of dimension at most four a
continuous function with values in the matrices of positive determinant is homotopic through such
functions to the matrix of a function with values in the unit quaternions. -/
theorem exists_homotopic_quaternionBlock [CompactSpace M] [T2Space M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, F) ∞ M] (hF : finrank ℝ F ≤ 4) (g : C(M, PosDet)) :
    ∃ u : C(M, sphere (0 : ℍ[ℝ]) 1), g.Homotopic (quaternionBlock.comp u) := by
  obtain ⟨k, h1, hk⟩ := exists_contMDiff_homotopic (F := F) g
  obtain ⟨S, hS⟩ := isCompact_univ.elim_nhds_subcover (fun x : M => (chartAt F x).source)
    fun x _ => chart_source_mem_nhds F x
  obtain ⟨Y, hY, hoff⟩ := Gauge.exists_offSlit_adjugate_mul (m := 1) (F := F) (by omega)
    (fun i : S => (chartAt F (i : M)).target) (fun i z => (k ((chartAt F (i : M)).symm z)).1)
    (fun i => (chartAt F (i : M)).open_target)
    (fun i => (hk.comp_contMDiffOn
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, F)) (x := (i : M)))).contDiffOn.of_le (by simp))
    fun i z _ => by
      obtain ⟨r, hr, h⟩ := (k ((chartAt F (i : M)).symm z)).2
      exact h ▸ Complex.ofReal_ne_zero.2 hr.ne'
  let k' : C(M, PosDet) := ⟨fun x => ⟨_, hasPosDet_slitFrame_mul hY (k x).2⟩,
    (continuous_const.mul (continuous_subtype_val.comp k.continuous)).subtype_mk _⟩
  obtain ⟨u, hu⟩ := exists_homotopic_of_offSlit k' fun x => by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (hS.2 (mem_univ x))
    have h2 := hoff ⟨i, hi⟩ _ ((chartAt F i).map_source hx)
    rwa [(chartAt F i).left_inv hx] at h2
  exact ⟨u, (h1.trans (homotopic_slitFrame_mul continuous_const (fun _ => hY)
    fun _ => rfl).symm).trans hu⟩

end Manifold.P1Lift
