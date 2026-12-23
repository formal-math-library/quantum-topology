/-
The Banach space of real Sobolev functions and distributions on the circle.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Product
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Sobolev spaces on the circle

For a real `s` the space `SobolevCircle.Space s` consists of the real distributions on the circle
of finite energy of order `s`, kept as the family of their Fourier coefficients, square
summable after weighting.  For `s > 1/2` they are continuous functions, and exactly those of finite energy.

## Main definitions

* `SobolevCircle.Space s`, `SobolevCircle.Space.coeff`: the space and the Fourier coefficients.
* `SobolevCircle.Space.toFun`: the function of an element for `s > 1/2`.
* `SobolevCircle.Space.ofFun`: the element of a real function of finite energy.

## Main results

* `SobolevCircle.Space.energy_toFun`: the energy is the square of the norm.
* `SobolevCircle.Space.toFun_ofFun`, `SobolevCircle.Space.toFun_injective`.
-/

open MeasureTheory AddCircle Filter
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section

namespace SobolevCircle

/-- The square-summable families with the symmetry of the coefficients of real functions. -/
def realFamilies : Submodule ℝ (lp (fun _ : ℤ => ℂ) 2) where
  carrier := {a | ∀ n, conj (a n) = a (-n)}
  add_mem' ha hb n := by simp [ha n, hb n]
  zero_mem' n := by simp
  smul_mem' c a ha n := by simp [ha n]

/-- The Fourier coefficient families of the real distributions of class `H^s`: families `c` with
`conj (c n) = c (-n)` for which `(1 + n²)^(s/2) c n` is square summable. -/
def sobolevFamilies (s : ℝ) : Submodule ℝ (ℤ → ℂ) where
  carrier := {c | (∀ n, conj (c n) = c (-n)) ∧ Memℓp (fun n => weight (s / 2) n • c n) 2}
  add_mem' {a b} ha hb := ⟨fun n => by simp [ha.1 n, hb.1 n], by
    convert ha.2.add hb.2 using 1
    funext n
    simp [smul_add]⟩
  zero_mem' := ⟨fun n => by simp, by
    convert zero_memℓp (E := fun _ : ℤ => ℂ) (p := 2) using 1
    funext n
    simp⟩
  smul_mem' r a ha := ⟨fun n => by simp [ha.1 n], by
    convert ha.2.const_smul r using 1
    funext n
    show weight (s / 2) n • r • a n = r • weight (s / 2) n • a n
    exact smul_comm _ _ _⟩

/-- The real Sobolev space of order `s` on the circle: its coefficient families. -/
def Space (s : ℝ) : Type :=
  sobolevFamilies s

namespace Space

variable {s : ℝ}

instance : AddCommGroup (Space s) :=
  inferInstanceAs (AddCommGroup (sobolevFamilies s))

instance : Module ℝ (Space s) :=
  inferInstanceAs (Module ℝ (sobolevFamilies s))

/-- The Fourier coefficients of an element of the Sobolev space. -/
def coeff (a : Space s) (n : ℤ) : ℂ :=
  a.1 n

/-- The weighted coefficients, a linear bijection onto the square-summable families. -/
def weighted : Space s ≃ₗ[ℝ] realFamilies where
  toFun a := ⟨⟨fun n => weight (s / 2) n • a.1 n, a.2.2⟩, fun n => by
    show conj (weight (s / 2) n • a.1 n) = weight (s / 2) (-n) • a.1 (-n)
    simp [a.2.1 n, weight]⟩
  invFun a := ⟨fun n => weight (-(s / 2)) n • a.1 n, fun n => by simp [a.2 n, weight], by
    convert lp.memℓp a.1 using 1
    funext n
    rw [smul_smul, ← weight_add, add_neg_cancel, weight_zero, one_smul]⟩
  map_add' a b := Subtype.ext (lp.ext (funext fun n => smul_add _ _ _))
  map_smul' c a := Subtype.ext (lp.ext (funext fun n =>
    (smul_comm (weight (s / 2) n) c (a.1 n) : _)))
  left_inv a := Subtype.ext (funext fun n => by
    show weight (-(s / 2)) n • weight (s / 2) n • a.1 n = a.1 n
    rw [smul_smul, ← weight_add, neg_add_cancel, weight_zero, one_smul])
  right_inv a := Subtype.ext (lp.ext (funext fun n => by
    show weight (s / 2) n • weight (-(s / 2)) n • a.1 n = a.1 n
    rw [smul_smul, ← weight_add, add_neg_cancel, weight_zero, one_smul]))

/-- The norm is that of the weighted coefficients. -/
instance : NormedAddCommGroup (Space s) :=
  NormedAddCommGroup.induced (Space s) realFamilies (weighted (s := s)).toLinearMap
    (weighted (s := s)).injective

instance : NormedSpace ℝ (Space s) :=
  NormedSpace.induced ℝ (Space s) realFamilies (weighted (s := s)).toLinearMap

/-- The norm of an element is that of its weighted coefficients. -/
theorem norm_weighted (a : Space s) : ‖weighted a‖ = ‖a‖ :=
  rfl

instance : CompleteSpace (Space s) := by
  have hcl : IsClosed (realFamilies : Set (lp (fun _ : ℤ => ℂ) 2)) := by
    rw [show (realFamilies : Set (lp (fun _ : ℤ => ℂ) 2)) =
        ⋂ n : ℤ, {a | conj (a n) = a (-n)} by
      ext a
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
      exact Iff.rfl]
    refine isClosed_iInter fun n => isClosed_eq ?_ ?_
    · exact Complex.continuous_conj.comp ((continuous_apply n).comp
        (lp.uniformContinuous_coe (E := fun _ : ℤ => ℂ) (p := 2)).continuous)
    · exact (continuous_apply (-n)).comp
        (lp.uniformContinuous_coe (E := fun _ : ℤ => ℂ) (p := 2)).continuous
  have : CompleteSpace realFamilies := hcl.completeSpace_coe
  exact (completeSpace_congr (e := (weighted (s := s)).toEquiv)
    (AddMonoidHomClass.isometry_of_norm (weighted (s := s)) norm_weighted).isUniformEmbedding).2
      ‹_›

/-- Coefficients are additive. -/
@[simp] theorem coeff_add (a b : Space s) (n : ℤ) : coeff (a + b) n = coeff a n + coeff b n :=
  rfl

/-- Coefficients are homogeneous. -/
@[simp] theorem coeff_smul (c : ℝ) (a : Space s) (n : ℤ) : coeff (c • a) n = c • coeff a n :=
  rfl

/-- The coefficients have the symmetry of those of a real function. -/
theorem conj_coeff (a : Space s) (n : ℤ) : conj (coeff a n) = coeff a (-n) :=
  a.2.1 n

/-- The coefficients determine the element. -/
theorem coeff_injective : Function.Injective (coeff (s := s)) := fun _ _ h =>
  Subtype.ext h

/-- The weighted squares of the coefficients sum to the square of the norm. -/
theorem tsum_weight_mul_enorm_sq_coeff (a : Space s) :
    ∑' n, ENNReal.ofReal (weight s n) * ‖coeff a n‖ₑ ^ 2 = ‖a‖ₑ ^ 2 := by
  have h : HasSum (fun n => ‖(weighted a).1 n‖ ^ 2) (‖(weighted a).1‖ ^ 2) := by
    have := lp.hasSum_norm (p := 2) (by simp) (weighted a).1
    simpa using this
  have hw : ∀ n, ENNReal.ofReal (weight s n) * ‖coeff a n‖ₑ ^ 2 =
      ENNReal.ofReal (‖(weighted a).1 n‖ ^ 2) := fun n => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (weight_pos _ _).le, coeff,
      show (weighted a).1 n = weight (s / 2) n • a.1 n by rfl, norm_smul,
      Real.norm_of_nonneg (weight_pos _ _).le, mul_pow, sq (weight _ n), ← weight_add, add_halves]
  rw [tsum_congr hw, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable,
    h.tsum_eq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

/-- The element with given coefficients of finite weighted square sum. -/
def ofCoeff (c : ℤ → ℂ) (hc : ∀ n, conj (c n) = c (-n))
    (hfin : ∑' n, ENNReal.ofReal (weight s n) * ‖c n‖ₑ ^ 2 ≠ ⊤) : Space s :=
  ⟨c, hc, by
    refine memℓp_gen ?_
    have h := ENNReal.summable_toReal hfin
    refine h.congr fun n => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (weight_pos _ _).le, ENNReal.toReal_pow,
      toReal_enorm, norm_smul, Real.norm_of_nonneg (weight_pos _ _).le]
    rw [show ((2 : ℝ≥0∞).toReal) = 2 by simp, Real.rpow_two, mul_pow, sq (weight _ n),
      ← weight_add, add_halves]⟩

/-- The coefficients of the element with given coefficients. -/
@[simp] theorem coeff_ofCoeff (c : ℤ → ℂ) (hc : ∀ n, conj (c n) = c (-n))
    (hfin : ∑' n, ENNReal.ofReal (weight s n) * ‖c n‖ₑ ^ 2 ≠ ⊤) (n : ℤ) :
    coeff (ofCoeff c hc hfin) n = c n :=
  rfl

variable {T : ℝ} [hT : Fact (0 < T)]

/-- The coefficients of an element of order more than one half are summable. -/
theorem summable_coeff (hs : 1 / 2 < s) (a : Space s) : Summable (coeff a) := by
  refine Summable.of_norm ?_
  have h : ∑' n, ‖coeff a n‖ₑ ≠ ⊤ := fun h => by
    have h2 := sq_tsum_le s fun n => ‖coeff a n‖ₑ
    rw [h, tsum_weight_mul_enorm_sq_coeff] at h2
    exact ENNReal.mul_ne_top (tsum_weight_neg_ne_top hs) (ENNReal.pow_ne_top enorm_ne_top)
      (top_le_iff.1 (by simpa using h2))
  simpa using ENNReal.summable_toReal h

/-- The complex function with the coefficients of an element. -/
def toComplexFun (hs : 1 / 2 < s) (a : Space s) : C(AddCircle T, ℂ) :=
  have := hs
  ∑' n, coeff a n • fourier n

/-- The series of an element converges. -/
theorem hasSum_toComplexFun (hs : 1 / 2 < s) (a : Space s) :
    HasSum (fun n => coeff a n • (fourier n : C(AddCircle T, ℂ))) (toComplexFun hs a) :=
  (Summable.of_norm (by simpa [norm_smul, fourier_norm] using (summable_coeff hs a).norm)).hasSum

/-- The Fourier coefficients of the function of an element are its coefficients. -/
theorem fourierCoeff_toComplexFun (hs : 1 / 2 < s) (a : Space s) (n : ℤ) :
    fourierCoeff (toComplexFun (T := T) hs a) n = coeff a n := by
  have h := tendsto_fourierCoeff (hasSum_toComplexFun (T := T) hs a) n
  refine tendsto_nhds_unique h (tendsto_atTop_of_eventually_const (i₀ := {n}) fun S hS => ?_)
  rw [ContinuousMap.coe_sum, fourierCoeff.sum _ _ fun i _ => (map_continuous _)
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), Finset.sum_apply]
  simp only [ContinuousMap.coe_smul, fourierCoeff.const_smul, fourierCoeff_fourier]
  rw [Finset.sum_eq_single_of_mem n (by simpa using hS)]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne (Ne.symm hk)]

/-- The function of an element is real. -/
theorem conj_toComplexFun (hs : 1 / 2 < s) (a : Space s) (x : AddCircle T) :
    conj (toComplexFun hs a x) = toComplexFun hs a x := by
  have h := (ContinuousMap.evalCLM ℂ x).hasSum (hasSum_toComplexFun (T := T) hs a)
  refine (Complex.conjCLE.hasSum'.2 h).unique ?_
  refine ((Equiv.neg ℤ).hasSum_iff.2 h).congr_fun fun n => ?_
  simp [map_mul, conj_coeff]

/-- The real function of an element of order more than one half. -/
def toFun (hs : 1 / 2 < s) : Space s →ₗ[ℝ] C(AddCircle T, ℝ) where
  toFun a := ⟨fun x => (toComplexFun hs a x).re,
    Complex.continuous_re.comp (map_continuous _)⟩
  map_add' a b := by
    ext x
    have : toComplexFun (T := T) hs (a + b) = toComplexFun hs a + toComplexFun hs b :=
      (hasSum_toComplexFun hs _).unique
        (by simpa [add_smul] using (hasSum_toComplexFun hs a).add (hasSum_toComplexFun hs b))
    simp [this]
  map_smul' c a := by
    ext x
    have : toComplexFun (T := T) hs (c • a) = c • toComplexFun hs a :=
      (hasSum_toComplexFun hs _).unique
        (((hasSum_toComplexFun (T := T) hs a).const_smul c).congr_fun fun n => by
          rw [coeff_smul, smul_assoc])
    simp [this]

/-- The real function, read as a complex one, is the complex function. -/
theorem ofReal_toFun (hs : 1 / 2 < s) (a : Space s) (x : AddCircle T) :
    ((toFun hs a x : ℝ) : ℂ) = toComplexFun hs a x :=
  Complex.conj_eq_iff_re.1 (conj_toComplexFun hs a x)

/-- The energy of the function of an element is the square of the norm. -/
theorem energy_toFun (hs : 1 / 2 < s) (a : Space s) :
    energy (T := T) s (fun x => ((toFun hs a x : ℝ) : ℂ)) = ‖a‖ₑ ^ 2 := by
  rw [show (fun x : AddCircle T => ((toFun hs a x : ℝ) : ℂ)) = toComplexFun hs a from
    funext (ofReal_toFun hs a), energy]
  simp only [fourierCoeff_toComplexFun, tsum_weight_mul_enorm_sq_coeff]

/-- The function determines the element. -/
theorem toFun_injective (hs : 1 / 2 < s) :
    Function.Injective (toFun (T := T) hs) := fun a b h => coeff_injective (funext fun n => by
  have h' : toComplexFun (T := T) hs a = toComplexFun hs b :=
    ContinuousMap.ext fun x => by rw [← ofReal_toFun, h, ofReal_toFun]
  rw [← fourierCoeff_toComplexFun (T := T) hs, h', fourierCoeff_toComplexFun])

/-- The symmetry of the coefficients of a real function. -/
theorem conj_fourierCoeff_ofReal (f : C(AddCircle T, ℝ)) (n : ℤ) :
    conj (fourierCoeff (fun x => (f x : ℂ)) n) = fourierCoeff (fun x => (f x : ℂ)) (-n) := by
  rw [fourierCoeff, fourierCoeff, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← fourier_neg, neg_neg])

/-- The element of a real function of finite energy. -/
def ofFun (f : C(AddCircle T, ℝ)) (hf : energy s (fun x => (f x : ℂ)) ≠ ⊤) : Space s :=
  ofCoeff (fourierCoeff fun x => (f x : ℂ)) (conj_fourierCoeff_ofReal f) hf

/-- A real function of finite energy is the function of its element. -/
theorem toFun_ofFun (hs : 1 / 2 < s) (f : C(AddCircle T, ℝ))
    (hf : energy s (fun x => (f x : ℂ)) ≠ ⊤) : toFun hs (ofFun f hf) = f := by
  ext x
  let g : C(AddCircle T, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp
    (map_continuous f)⟩
  have h := has_pointwise_sum_fourier_series_of_summable (f := g) (summable_fourierCoeff hs hf) x
  have h' := (ContinuousMap.evalCLM ℂ x).hasSum (hasSum_toComplexFun (T := T) hs (ofFun f hf))
  have : toComplexFun hs (ofFun f hf) x = g x := h'.unique (h.congr_fun fun n => by
    show coeff (ofFun f hf) n * fourier n x = fourierCoeff g n * fourier n x
    rw [show coeff (ofFun f hf) n = _ from coeff_ofCoeff _ _ _ n]; rfl)
  exact Complex.ofReal_injective (by rw [ofReal_toFun, this]; rfl)

end Space

end SobolevCircle
