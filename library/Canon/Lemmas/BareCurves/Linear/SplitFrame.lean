/-
Coordinates on the image of a complex projection, from vectors that span the whole space.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-!
# Coordinates on the image of a projection

Let `J` be a complex structure on a real vector space, `P` a complex linear projection and `s` a
finite family of vectors that spans the space over the complex numbers.  The vectors `P (s k)` span
the image of `P`, and a vector of the image has a shortest system of complex coordinates with
respect to them.  It depends smoothly on all data, is complex linear, and is real for the vectors of
a real form that contains the `s k`.

## Main definitions

* `BareCurves.coordMap`: the vector with given complex coordinates.
* `BareCurves.coordInverse`: the shortest coordinates.
* `BareCurves.splitFrame J P s`: the parts of the vectors in the image and in the kernel.
-/

open ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The real linear map with the values `f k` and `f' k` at the vectors `e k` and `i e k` of the
standard basis of `ℂ ^ n`. -/
def coordMap (f f' : Fin n → E) : (Fin n → ℂ) →L[ℝ] E :=
  ∑ k, ((Complex.reCLM.comp (.proj k)).smulRight (f k) +
    (Complex.imCLM.comp (.proj k)).smulRight (f' k))

/-- The transpose of `coordMap f f'`. -/
def coordTranspose (f f' : Fin n → E) : (E →L[ℝ] ℝ) →L[ℝ] (Fin n → ℂ) :=
  .pi fun k => (apply ℝ ℝ (f k)).smulRight 1 + (apply ℝ ℝ (f' k)).smulRight Complex.I

/-- The vector with given coordinates is a sum. -/
theorem coordMap_apply (f f' : Fin n → E) (z : Fin n → ℂ) :
    coordMap f f' z = ∑ k, ((z k).re • f k + (z k).im • f' k) := by
  simp [coordMap]

/-- The real parts of the transpose are the values at the first vectors. -/
theorem coordTranspose_re (f f' : Fin n → E) (φ : E →L[ℝ] ℝ) (k : Fin n) :
    (coordTranspose f f' φ k).re = φ (f k) := by
  simp [coordTranspose]

/-- The imaginary parts of the transpose are the values at the second vectors. -/
theorem coordTranspose_im (f f' : Fin n → E) (φ : E →L[ℝ] ℝ) (k : Fin n) :
    (coordTranspose f f' φ k).im = φ (f' k) := by
  simp [coordTranspose]

/-- The vector depends smoothly on its coordinates and on the families. -/
theorem contDiff_coordMap :
    ContDiff ℝ ∞ fun x : (Fin 4 → Fin n → E) × (Fin n → ℂ) => coordMap (x.1 0) (x.1 1) x.2 := by
  have h (k : Fin n) : ContDiff ℝ ∞ fun x : (Fin 4 → Fin n → E) × (Fin n → ℂ) => x.2 k := by
    fun_prop
  have h1 (k : Fin n) := Complex.reCLM.contDiff.comp (h k)
  have h2 (k : Fin n) := Complex.imCLM.contDiff.comp (h k)
  simp only [coordMap_apply]
  exact ContDiff.sum fun k _ => ((h1 k).smul (by fun_prop)).add ((h2 k).smul (by fun_prop))

/-- The sum of the symmetric tensors `coordMap f f' ∘ coordTranspose f f'` for two pairs of
families of vectors. -/
def coordForm (q : Fin 4 → Fin n → E) : (E →L[ℝ] ℝ) →L[ℝ] E :=
  (coordMap (q 0) (q 1)).comp (coordTranspose (q 0) (q 1)) +
    (coordMap (q 2) (q 3)).comp (coordTranspose (q 2) (q 3))

/-- The symmetric tensor is a sum of squares. -/
theorem coordForm_apply (q : Fin 4 → Fin n → E) (φ : E →L[ℝ] ℝ) :
    coordForm q φ = ∑ k, (φ (q 0 k) • q 0 k + φ (q 1 k) • q 1 k) +
      ∑ k, (φ (q 2 k) • q 2 k + φ (q 3 k) • q 3 k) := by
  simp [coordForm, coordMap_apply, coordTranspose_re, coordTranspose_im]

/-- The shortest coordinates of the vector `e` with respect to `q 0` and `q 1`, when the vectors
`q 2` and `q 3` lie in a complement. -/
def coordInverse (q : Fin 4 → Fin n → E) (e : E) : Fin n → ℂ :=
  coordTranspose (q 0) (q 1) ((coordForm q).inverse e)

/-- The parts of the vectors `s` and `J s` in the image and in the kernel of the projection `P`. -/
def splitFrame (J P : E →L[ℝ] E) (s : Fin n → E) : Fin 4 → Fin n → E :=
  ![fun k => P (s k), fun k => P (J (s k)), fun k => s k - P (s k), fun k => J (s k) - P (J (s k))]

variable {J P : E →L[ℝ] E} {s : Fin n → E}

/-- The parts span the space when the vectors span it over the complex numbers. -/
theorem splitFrame_spans (hs : ∀ φ : E →L[ℝ] ℝ, (∀ k, φ (s k) = 0 ∧ φ (J (s k)) = 0) → φ = 0)
    (φ : E →L[ℝ] ℝ) (h : ∀ j k, φ (splitFrame J P s j k) = 0) : φ = 0 := by
  refine hs φ fun k => ⟨?_, ?_⟩
  · have h1 : φ (P (s k)) = 0 := h 0 k
    have h2 : φ (s k - P (s k)) = 0 := h 2 k
    rwa [map_sub, h1, sub_zero] at h2
  · have h1 : φ (P (J (s k))) = 0 := h 1 k
    have h2 : φ (J (s k) - P (J (s k))) = 0 := h 3 k
    rwa [map_sub, h1, sub_zero] at h2

/-- The vector with given coordinates is the projection of a sum. -/
theorem coordMap_splitFrame (z : Fin n → ℂ) :
    coordMap (splitFrame J P s 0) (splitFrame J P s 1) z =
      P (∑ k, ((z k).re • s k + (z k).im • J (s k))) := by
  simp [coordMap_apply, splitFrame]

/-- The vector depends complex linearly on its coordinates. -/
theorem coordMap_structure (hJ : ∀ e, J (J e) = -e) (hPJ : ∀ e, P (J e) = J (P e))
    (z : Fin n → ℂ) : coordMap (splitFrame J P s 0) (splitFrame J P s 1) (Complex.I • z) =
      J (coordMap (splitFrame J P s 0) (splitFrame J P s 1) z) := by
  rw [coordMap_splitFrame, coordMap_splitFrame, ← hPJ]
  simp [hJ, add_comm]

variable [FiniteDimensional ℝ E]

/-- If the vectors span the space, then the sum of their squares is nondegenerate. -/
theorem isInvertible_coordForm {q : Fin 4 → Fin n → E}
    (hq : ∀ φ : E →L[ℝ] ℝ, (∀ j k, φ (q j k) = 0) → φ = 0) : (coordForm q).IsInvertible := by
  have h : Function.Injective (coordForm q) := by
    refine (injective_iff_map_eq_zero _).2 fun φ h => hq φ ?_
    have h1 := congrArg φ h
    simp only [coordForm_apply, map_add, map_sum, map_smul, smul_eq_mul, map_zero] at h1
    have h2 (j k) : 0 ≤ φ (q j k) * φ (q j k) := mul_self_nonneg _
    have h3 (j j') : 0 ≤ ∑ k, (φ (q j k) * φ (q j k) + φ (q j' k) * φ (q j' k)) :=
      Finset.sum_nonneg fun k _ => add_nonneg (h2 j k) (h2 j' k)
    have h4 (j j') (h : ∑ k, (φ (q j k) * φ (q j k) + φ (q j' k) * φ (q j' k)) = 0) (k) :
        φ (q j k) = 0 ∧ φ (q j' k) = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => add_nonneg (h2 j k) (h2 j' k)).1 h k
        (Finset.mem_univ k)
      exact ⟨mul_self_eq_zero.1 (by linarith [h2 j k, h2 j' k]),
        mul_self_eq_zero.1 (by linarith [h2 j k, h2 j' k])⟩
    have h5 := h4 0 1 (by linarith [h3 0 1, h3 2 3])
    have h6 := h4 2 3 (by linarith [h3 0 1, h3 2 3])
    intro j k
    fin_cases j
    exacts [(h5 k).1, (h5 k).2, (h6 k).1, (h6 k).2]
  have h' : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).symm.finrank_eq.trans
      Subspace.dual_finrank_eq
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ h h').toContinuousLinearEquiv, rfl⟩

/-- The coordinates do not depend on the linear chart. -/
theorem coordInverse_map {q : Fin 4 → Fin n → E}
    (hq : ∀ φ : E →L[ℝ] ℝ, (∀ j k, φ (q j k) = 0) → φ = 0) (C : E →L[ℝ] E)
    (hC : Function.Injective C) (e : E) :
    coordInverse (fun j k => C (q j k)) (C e) = coordInverse q e := by
  have hC' : Function.Surjective C := LinearMap.injective_iff_surjective.1 hC
  have h : (coordForm fun j k => C (q j k)).IsInvertible := isInvertible_coordForm fun φ h => by
    have h1 := hq (φ.comp C) h
    ext x
    obtain ⟨y, rfl⟩ := hC' x
    exact congrArg (fun T : E →L[ℝ] ℝ => T y) h1
  set φ := (coordForm fun j k => C (q j k)).inverse (C e)
  have h1 : coordForm (fun j k => C (q j k)) φ = C e := h.self_apply_inverse _
  have h2 : coordForm q (φ.comp C) = e := hC (by
    rw [← h1]
    simp [coordForm_apply])
  have h3 : (coordForm q).inverse e = φ.comp C := by
    rw [← h2, (isInvertible_coordForm hq).inverse_apply_self]
  ext k
  rw [coordInverse, coordInverse, h3]
  exact Complex.ext (by simp [coordTranspose_re, φ]) (by simp [coordTranspose_im, φ])

/-- The coordinates depend smoothly on the vector and on the families. -/
theorem contDiffAt_coordInverse {x : (Fin 4 → Fin n → E) × E} (hx : (coordForm x.1).IsInvertible) :
    ContDiffAt ℝ ∞ (fun x : (Fin 4 → Fin n → E) × E => coordInverse x.1 x.2) x := by
  have h1 : ContDiff ℝ ∞ fun x : (Fin 4 → Fin n → E) × E => coordForm x.1 :=
    contDiff_clm_apply_iff.2 fun φ => by
      simp only [coordForm_apply]
      fun_prop
  have h2 : ContDiff ℝ ∞ fun x : (Fin 4 → Fin n → E) × E => coordTranspose (x.1 0) (x.1 1) :=
    contDiff_clm_apply_iff.2 fun φ => contDiff_pi.2 fun k => by
      change ContDiff ℝ ∞ fun x : (Fin 4 → Fin n → E) × E =>
        φ (x.1 0 k) • (1 : ℂ) + φ (x.1 1 k) • Complex.I
      fun_prop
  have h3 := hx.contDiffAt_map_inverse.comp x (h1.contDiffAt (x := x))
  exact h2.contDiffAt.clm_apply (h3.clm_apply contDiffAt_snd)

/-- The vectors of the image are determined by their coordinates. -/
theorem coordMap_coordInverse
    (hs : ∀ φ : E →L[ℝ] ℝ, (∀ k, φ (s k) = 0 ∧ φ (J (s k)) = 0) → φ = 0) (hP : ∀ e, P (P e) = P e)
    (e : E) : coordMap (splitFrame J P s 0) (splitFrame J P s 1)
      (coordInverse (splitFrame J P s) (P e)) = P e := by
  have h := (isInvertible_coordForm (splitFrame_spans (P := P) hs)).self_apply_inverse (P e)
  rw [coordInverse]
  generalize (coordForm (splitFrame J P s)).inverse (P e) = φ at h ⊢
  have h1 := congrArg P h
  rw [hP, coordForm_apply, map_add] at h1
  rw [coordMap_apply, ← h1]
  simp [splitFrame, hP, coordTranspose_re, coordTranspose_im]

/-- The coordinates are complex linear. -/
theorem coordInverse_structure
    (hs : ∀ φ : E →L[ℝ] ℝ, (∀ k, φ (s k) = 0 ∧ φ (J (s k)) = 0) → φ = 0) (hJ : ∀ e, J (J e) = -e)
    (hPJ : ∀ e, P (J e) = J (P e)) (e : E) :
    coordInverse (splitFrame J P s) (J e) = Complex.I • coordInverse (splitFrame J P s) e := by
  have hN := isInvertible_coordForm (splitFrame_spans (P := P) hs)
  set φ := (coordForm (splitFrame J P s)).inverse e
  have h1 : coordForm (splitFrame J P s) φ = e := hN.self_apply_inverse e
  have h2 : coordForm (splitFrame J P s) (-φ.comp J) = J e := by
    rw [← h1, coordForm_apply, coordForm_apply]
    simp only [splitFrame, ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hPJ, hJ]
    module
  have h3 : (coordForm (splitFrame J P s)).inverse (J e) = -φ.comp J := by
    rw [← h2, hN.inverse_apply_self]
  ext k
  rw [coordInverse, coordInverse, h3]
  refine Complex.ext ?_ ?_
  · simp [coordTranspose_re, coordTranspose_im, splitFrame, hPJ, φ]
  · simp [coordTranspose_re, coordTranspose_im, splitFrame, hPJ, hJ, φ]

/-- The coordinates of the vectors of a real form are real. -/
theorem coordInverse_im
    (hs : ∀ φ : E →L[ℝ] ℝ, (∀ k, φ (s k) = 0 ∧ φ (J (s k)) = 0) → φ = 0) (hP : ∀ e, P (P e) = P e)
    (hPJ : ∀ e, P (J e) = J (P e)) {R : Submodule ℝ E} (hR : ∀ k, s k ∈ R)
    (h : ∀ v ∈ R, ∀ w ∈ R, P v = J (P w) → P v = 0) {e : E} (he : e ∈ R)
    (k : Fin n) : (coordInverse (splitFrame J P s) (P e) k).im = 0 := by
  have h1 := coordMap_coordInverse hs hP e
  rw [coordInverse] at h1 ⊢
  generalize (coordForm (splitFrame J P s)).inverse (P e) = φ at h1 ⊢
  have h2 (x : Fin n → ℝ) : ∑ k, x k • s k ∈ R :=
    R.sum_mem fun k _ => R.smul_mem _ (hR k)
  have h3 : P (e - ∑ k, φ (P (s k)) • s k) = J (P (∑ k, φ (P (J (s k))) • s k)) := by
    rw [map_sub, ← h1, coordMap_apply]
    simp [splitFrame, hPJ, coordTranspose_re, coordTranspose_im, Finset.sum_add_distrib]
  have h4 := congrArg φ (h3.symm.trans (h _ (R.sub_mem he (h2 _)) _ (h2 _) h3))
  rw [← hPJ] at h4
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h4
  rw [coordTranspose_im]
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _).1 h4 k
    (Finset.mem_univ k))

end BareCurves
