/-
Coorientations of the descending and the ascending manifolds of a family of planar fields.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.FiberDetForm
import Canon.Lemmas.ComplementaryLemmas.ZPath.SlideComplex.Function

/-!
# Coorientations

The descending and the ascending manifolds of the four critical points lie in the zeros of functions
whose derivatives give coorientations, in the total space and in each fibre.
-/

open Set Filter Bundle Manifold
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.SlideComplex

open HandleSlide (Tot α)

/-- The tangent vectors of the total space. -/
abbrev Vec : Type := ℝ × (Fin 2 → ℝ)

/-- The form `db`. -/
def db : Vec →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)

/-- The form `dx`. -/
def dx : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj 0 ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)

/-- The form `dy`. -/
def dy : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj 1 ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)

/-- The derivative of `downP`. -/
def dP (z : Vec) : Vec →L[ℝ] ℝ :=
  -(z.2 0 * (3 - 2 * z.2 0) * (1 - z.2 0 ^ 2 * z.2 1 ^ 2)) • db +
    (2 * z.1 * z.2 0 ^ 2 * (3 - 2 * z.2 0) * z.2 1 ^ 2 - 3 * z.2 1 -
      z.1 * (3 - 4 * z.2 0) * (1 - z.2 0 ^ 2 * z.2 1 ^ 2)) • dx +
    (3 * (1 - z.2 0) + 2 * z.2 0 ^ 2 * (z.1 * z.2 0 * (3 - 2 * z.2 0) * z.2 1)) • dy

/-- The derivative of `upQ`. -/
def dQ (z : Vec) : Vec →L[ℝ] ℝ :=
  ((1 - z.2 0) * (1 + 2 * z.2 0) * (1 - z.2 0 ^ 2 * z.2 1 ^ 2)) • db +
    (3 * z.2 1 + z.1 * (1 - 4 * z.2 0) * (1 - z.2 0 ^ 2 * z.2 1 ^ 2) -
      2 * z.1 * (1 - z.2 0) * (1 + 2 * z.2 0) * z.2 0 * z.2 1 ^ 2) • dx +
    (3 * z.2 0 - 2 * z.2 0 ^ 2 * (z.1 * (1 - z.2 0) * (1 + 2 * z.2 0) * z.2 1)) • dy

/-- The derivative of `downP`. -/
theorem hasStrictFDerivAt_downP (z : Vec) :
    HasStrictFDerivAt (fun z : Vec ↦ downP z.1 z.2) (dP z) z := by
  have hb : HasStrictFDerivAt (fun z : Vec ↦ z.1) db z := db.hasStrictFDerivAt
  have hx : HasStrictFDerivAt (fun z : Vec ↦ z.2 0) dx z := dx.hasStrictFDerivAt
  have hy : HasStrictFDerivAt (fun z : Vec ↦ z.2 1) dy z := dy.hasStrictFDerivAt
  refine ((((hx.const_sub 1).const_mul 3).mul hy).sub (((hb.mul hx).mul
    ((hx.const_mul 2).const_sub 3)).mul (((hx.pow 2).mul (hy.pow 2)).const_sub 1))).congr_fderiv ?_
  ext v <;> simp [dP] <;> ring

/-- The derivative of `upQ`. -/
theorem hasStrictFDerivAt_upQ (z : Vec) :
    HasStrictFDerivAt (fun z : Vec ↦ upQ z.1 z.2) (dQ z) z := by
  have hb : HasStrictFDerivAt (fun z : Vec ↦ z.1) db z := db.hasStrictFDerivAt
  have hx : HasStrictFDerivAt (fun z : Vec ↦ z.2 0) dx z := dx.hasStrictFDerivAt
  have hy : HasStrictFDerivAt (fun z : Vec ↦ z.2 1) dy z := dy.hasStrictFDerivAt
  refine (((hx.const_mul 3).mul hy).add (((hb.mul (hx.const_sub 1)).mul
    ((hx.const_mul 2).const_add 1)).mul (((hx.pow 2).mul (hy.pow 2)).const_sub 1))).congr_fderiv ?_
  ext v <;> simp [dQ] <;> ring

theorem continuous_dP (v : Vec) : Continuous fun z ↦ dP z v := by
  simp only [dP, add_apply, smul_apply, smul_eq_mul]
  fun_prop

theorem continuous_dQ (v : Vec) : Continuous fun z ↦ dQ z v := by
  simp only [dQ, add_apply, smul_apply, smul_eq_mul]
  fun_prop

/-- The descending manifold of `p` is nowhere vertical. -/
theorem dP_pos {z : Vec} (h : downP z.1 z.2 = 0) (hx : z.2 0 < 1) (hq : z.2 0 ^ 2 * z.2 1 ^ 2 < 1) :
    0 < dP z (0, ![0, 1]) := by
  have h1 : 0 ≤ z.1 * z.2 0 * (3 - 2 * z.2 0) * z.2 1 := by
    refine nonneg_of_mul_nonneg_left (b := 1 - z.2 0 ^ 2 * z.2 1 ^ 2) ?_ (by linarith)
    have h2 : z.1 * z.2 0 * (3 - 2 * z.2 0) * z.2 1 * (1 - z.2 0 ^ 2 * z.2 1 ^ 2) =
        3 * (1 - z.2 0) * z.2 1 ^ 2 := by
      rw [downP] at h
      linear_combination (-z.2 1) * h
    rw [h2]
    have : 0 ≤ 1 - z.2 0 := by linarith
    positivity
  have h3 := mul_nonneg (sq_nonneg (z.2 0)) h1
  simp [dP, db, dx, dy]
  nlinarith

/-- The ascending manifold of `q` is nowhere vertical. -/
theorem dQ_pos {z : Vec} (h : upQ z.1 z.2 = 0) (hx : 0 < z.2 0) (hq : z.2 0 ^ 2 * z.2 1 ^ 2 < 1) :
    0 < dQ z (0, ![0, 1]) := by
  have h1 : 0 ≤ -(z.1 * (1 - z.2 0) * (1 + 2 * z.2 0) * z.2 1) := by
    refine nonneg_of_mul_nonneg_left (b := 1 - z.2 0 ^ 2 * z.2 1 ^ 2) ?_ (by linarith)
    have h2 : -(z.1 * (1 - z.2 0) * (1 + 2 * z.2 0) * z.2 1) * (1 - z.2 0 ^ 2 * z.2 1 ^ 2) =
        3 * z.2 0 * z.2 1 ^ 2 := by
      rw [upQ] at h
      linear_combination (-z.2 1) * h
    rw [h2]
    positivity
  have h3 := mul_nonneg (sq_nonneg (z.2 0)) h1
  simp [dQ, db, dx, dy]
  nlinarith

/-- The codimension of the descending manifold of a critical point. -/
def codimD : Fin 4 → ℕ := ![1, 1, 2, 2]

/-- A linear function as a map to `ℝ¹`. -/
def row {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ℓ : V →L[ℝ] ℝ) : V →L[ℝ] Fin 1 → ℝ :=
  ContinuousLinearMap.pi fun _ ↦ ℓ

/-- The form of a linear function. -/
theorem detForm_row {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ℓ : V →L[ℝ] ℝ)
    (v : Fin 1 → V) : detForm (row ℓ) v = ℓ (v 0) :=
  Matrix.det_fin_one _

/-- A function that vanishes on the descending manifold of a critical point. -/
def funD : (i : Fin 4) → Vec → Fin (codimD i) → ℝ
  | 0, z => fun _ ↦ downP z.1 z.2
  | 1, z => fun _ ↦ z.2 0 - 1
  | 2, z => z.2 - crit 2
  | 3, z => z.2 - crit 3

/-- Its derivative. -/
def eqD : (i : Fin 4) → Vec → Vec →L[ℝ] Fin (codimD i) → ℝ
  | 0, z => row (dP z)
  | 1, _ => row dx
  | 2, _ | 3, _ => ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)

/-- A function that vanishes on the ascending manifold of a critical point. -/
def funA : (i : Fin 4) → Vec → Fin (codimA i) → ℝ
  | 0, z => fun _ ↦ -z.2 0
  | 1, z => fun _ ↦ upQ z.1 z.2
  | 2, _ | 3, _ => 0

/-- Its derivative. -/
def eqA : (i : Fin 4) → Vec → Vec →L[ℝ] Fin (codimA i) → ℝ
  | 0, _ => row (-dx)
  | 1, z => row (dQ z)
  | 2, _ | 3, _ => 0

/-- The derivative of the function for a descending manifold. -/
theorem hasStrictFDerivAt_funD : ∀ i z, HasStrictFDerivAt (funD i) (eqD i z) z
  | 0, z => hasStrictFDerivAt_pi.2 fun _ ↦ hasStrictFDerivAt_downP z
  | 1, _ => hasStrictFDerivAt_pi.2 fun _ ↦ dx.hasStrictFDerivAt.sub_const 1
  | 2, _ | 3, _ => (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)).hasStrictFDerivAt.sub_const _

/-- The derivative of the function for an ascending manifold. -/
theorem hasStrictFDerivAt_funA : ∀ i z, HasStrictFDerivAt (funA i) (eqA i z) z
  | 0, _ => hasStrictFDerivAt_pi.2 fun _ ↦ (-dx).hasStrictFDerivAt
  | 1, z => hasStrictFDerivAt_pi.2 fun _ ↦ hasStrictFDerivAt_upQ z
  | 2, _ | 3, _ => hasStrictFDerivAt_const _ _

theorem continuous_eqD : ∀ i, Continuous (eqD i)
  | 0 => continuous_clm_apply.2 fun v ↦ continuous_pi fun _ ↦ continuous_dP v
  | 1 | 2 | 3 => continuous_const

theorem continuous_eqA : ∀ i, Continuous (eqA i)
  | 1 => continuous_clm_apply.2 fun v ↦ continuous_pi fun _ ↦ continuous_dQ v
  | 0 | 2 | 3 => continuous_const

/-- The inclusion of the tangent space of a fibre. -/
abbrev inr : (Fin 2 → ℝ) →L[ℝ] Vec := ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)

/-- A form that does not vanish on all vertical frames is not zero. -/
theorem detForm_ne_zero {k : ℕ} {L : Vec →L[ℝ] Fin k → ℝ} (h : detForm (L ∘L inr) ≠ 0) :
    detForm L ≠ 0 :=
  fun h0 ↦ h (AlternatingMap.ext fun v ↦ DFunLike.congr_fun h0 fun j ↦ (0, v j))

/-- The form of a linear function that does not vanish on all vertical vectors. -/
theorem detForm_row_ne_zero {ℓ : Vec →L[ℝ] ℝ} {w : Fin 2 → ℝ} (h : ℓ (0, w) ≠ 0) :
    detForm (row ℓ ∘L inr) ≠ 0 :=
  fun h0 ↦ h ((detForm_row (ℓ ∘L inr) fun _ ↦ w).symm.trans (DFunLike.congr_fun h0 _))

theorem detForm_snd_ne_zero :
    detForm (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ) ∘L inr) ≠ 0 := fun h0 ↦ by
  have := DFunLike.congr_fun h0 ![![1, 0], ![0, 1]]
  rw [detForm_apply, Matrix.det_fin_two] at this
  simp at this

theorem detForm_zero_ne_zero : detForm ((0 : Vec →L[ℝ] Fin 0 → ℝ) ∘L inr) ≠ 0 := fun h0 ↦ by
  have := DFunLike.congr_fun h0 Fin.elim0
  rw [detForm_apply, Matrix.det_isEmpty] at this
  exact one_ne_zero this

section Regular

variable {S : Set Tot} {z : Vec}

/-- The function for a descending manifold vanishes there, and its derivative gives a coorientation
in each fibre. -/
theorem regular_eqD : ∀ {i}, S ⊆ locus (crit i) → (⟨z.1, z.2⟩ : Tot) ∈ descendingManifold ξ S →
    funD i z = 0 ∧ detForm (eqD i z ∘L inr) ≠ 0
  | 0, hS, h => by
    obtain ⟨h1, h2, h3⟩ := of_mem_descendingManifold_p hS h
    exact ⟨funext fun _ ↦ h1, detForm_row_ne_zero (dP_pos h1 h2 h3).ne'⟩
  | 1, hS, h => ⟨funext fun _ ↦ sub_eq_zero.2 (of_mem_descendingManifold_q hS h).1,
      detForm_row_ne_zero (w := ![1, 0]) (by simp [dx])⟩
  | 2, hS, h => ⟨sub_eq_zero.2 (of_mem_descendingManifold_min (by norm_num) hS h),
      detForm_snd_ne_zero⟩
  | 3, hS, h => ⟨sub_eq_zero.2 (of_mem_descendingManifold_min (by norm_num) hS h),
      detForm_snd_ne_zero⟩

/-- The function for an ascending manifold vanishes there, and its derivative gives a coorientation
in each fibre. -/
theorem regular_eqA : ∀ {i}, S ⊆ locus (crit i) → (⟨z.1, z.2⟩ : Tot) ∈ ascendingManifold ξ S →
    funA i z = 0 ∧ detForm (eqA i z ∘L inr) ≠ 0
  | 0, hS, h => ⟨funext fun _ ↦ neg_eq_zero.2 (of_mem_ascendingManifold_p hS h),
      detForm_row_ne_zero (w := ![1, 0]) (by simp [dx])⟩
  | 1, hS, h => by
    obtain ⟨h1, h2, h3⟩ := of_mem_ascendingManifold_q hS h
    exact ⟨funext fun _ ↦ h1, detForm_row_ne_zero (dQ_pos h1 h2 h3).ne'⟩
  | 2, _, _ | 3, _, _ => ⟨rfl, detForm_zero_ne_zero⟩

end Regular

/-- The coorientation of a descending manifold in the total space. -/
theorem isCoorientation_eqD (i : Fin 4) :
    IsCoorientationAlongPullback α (descendingManifold ξ (locus (crit i)))
      fun z ↦ detForm (eqD i z) :=
  isCoorientationAlongPullback_detForm (by norm_num [α])
    (fun z ↦ (hasStrictFDerivAt_funD i z).hasFDerivAt) (continuous_eqD i)
    fun _ _ hz ↦ (regular_eqD le_rfl hz).imp_right detForm_ne_zero

/-- The coorientation of an ascending manifold in the total space. -/
theorem isCoorientation_eqA (i : Fin 4) :
    IsCoorientationAlongPullback α (ascendingManifold ξ (locus (crit i)))
      fun z ↦ detForm (eqA i z) :=
  isCoorientationAlongPullback_detForm (by norm_num [α])
    (fun z ↦ (hasStrictFDerivAt_funA i z).hasFDerivAt) (continuous_eqA i)
    fun _ _ hz ↦ (regular_eqA le_rfl hz).imp_right detForm_ne_zero

/-- The coorientation of a descending manifold in a fibre. -/
theorem isCoorientationAlong_eqD (b : ℝ) (i : Fin 4) :
    IsCoorientationAlong {w | (⟨b, w⟩ : Tot) ∈ descendingManifold ξ {⟨b, crit i⟩}}
      fun w ↦ detForm (eqD i (b, w) ∘L inr) :=
  isCoorientationAlong_detForm (G := fun w ↦ funD i (b, w)) (G' := fun w ↦ eqD i (b, w) ∘L inr)
    (fun w ↦ (hasStrictFDerivAt_funD i (b, w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right b w))
    (((continuous_eqD i).comp (Continuous.prodMk_right b)).clm_comp continuous_const)
    fun _ hw ↦ regular_eqD (singleton_subset_iff.2 rfl) hw

/-- The coorientation of an ascending manifold in a fibre. -/
theorem isCoorientationAlong_eqA (b : ℝ) (i : Fin 4) :
    IsCoorientationAlong {w | (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ {⟨b, crit i⟩}}
      fun w ↦ detForm (eqA i (b, w) ∘L inr) :=
  isCoorientationAlong_detForm (G := fun w ↦ funA i (b, w)) (G' := fun w ↦ eqA i (b, w) ∘L inr)
    (fun w ↦ (hasStrictFDerivAt_funA i (b, w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right b w))
    (((continuous_eqA i).comp (Continuous.prodMk_right b)).clm_comp continuous_const)
    fun _ hw ↦ regular_eqA (singleton_subset_iff.2 rfl) hw

end ComplementaryLemmas.ZPath.SlideComplex
