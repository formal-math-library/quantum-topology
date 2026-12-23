/-
Tuples of Sobolev functions on the circle.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Smooth
import Canon.Lemmas.Analysis.SobolevCircle.SpaceSmooth

/-!
# Tuples of Sobolev functions

Composition of tuples of Sobolev functions with smooth maps between spaces of tuples is smooth,
the values of a tuple depend continuously on it, and constants are Sobolev functions of every
order.

## Main definitions

* `SobolevCircle.Space.compVec`: composition with a smooth map.
* `SobolevCircle.Space.constCLM`: the constant functions.
-/

open Set Filter Function Topology AddCircle
open scoped ContDiff ENNReal

noncomputable section

namespace SobolevCircle.Space

variable {T : ℝ} [hT : Fact (0 < T)] {s : ℝ} {ι κ : Type} [Fintype ι]

variable (T) in
/-- Composition with a smooth map between spaces of tuples. -/
def compVec [Fintype κ] (hs : 1 / 2 < s) {f : (ι → ℝ) → κ → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ι → Space s) : κ → Space s :=
  fun j => comp T hs (contDiff_pi.1 hf j) a

/-- The values of a composition. -/
@[simp] theorem tupleFun_compVec [Fintype κ] (hs : 1 / 2 < s) {f : (ι → ℝ) → κ → ℝ}
    (hf : ContDiff ℝ ∞ f) (a : ι → Space s) (x : AddCircle T) :
    tupleFun hs (compVec T hs hf a) x = f (tupleFun hs a x) :=
  funext fun j => toFun_comp hs (contDiff_pi.1 hf j) a x

/-- Composition with a smooth map is smooth. -/
theorem contDiff_compVec [Fintype κ] (hs : 1 / 2 < s) {f : (ι → ℝ) → κ → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (compVec T hs hf) :=
  contDiff_pi.2 fun j => contDiff_comp hs (contDiff_pi.1 hf j)

omit [Fintype ι] in
/-- The function of a juxtaposition of tuples. -/
@[simp] theorem tupleFun_sumElim (hs : 1 / 2 < s) (u : ι → Space s) (v : κ → Space s)
    (x : AddCircle T) :
    tupleFun hs (Sum.elim u v) x = Sum.elim (tupleFun hs u x) (tupleFun hs v x) :=
  funext fun j => by cases j <;> rfl

omit hT in
/-- Juxtaposition of tuples is smooth. -/
theorem contDiff_sumElim [Fintype κ] : ContDiff ℝ ∞
    fun p : (ι → Space s) × (κ → Space s) => Sum.elim p.1 p.2 :=
  contDiff_pi.2 fun j => by
    cases j
    · exact (contDiff_apply ℝ (Space s) _).comp contDiff_fst
    · exact (contDiff_apply ℝ (Space s) _).comp contDiff_snd

omit [Fintype ι] in
/-- The function determines the tuple. -/
theorem tupleFun_injective (hs : 1 / 2 < s) :
    Injective (tupleFun (T := T) (ι := ι) hs) := fun _ _ h => funext fun i =>
  toFun_injective (T := T) hs (ContinuousMap.ext fun x => congrFun (DFunLike.congr_fun h x) i)

/-- The function of a tuple depends continuously on it. -/
theorem continuous_tupleFun (hs : 1 / 2 < s) :
    Continuous (tupleFun (T := T) (ι := ι) hs (s := s)) := by
  obtain ⟨C, hC⟩ := exists_norm_le (T := T) hs 1
  have hbound : ∀ b : Space s, ‖toFun (T := T) hs b‖ ≤ C * ‖b‖ := fun b => by
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
    have h1 : ‖‖b‖⁻¹ • b‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb'.ne']
    have h := hC (toComplexFun (T := T) hs (‖b‖⁻¹ • b)) (le_of_eq (by
      rw [show (⇑(toComplexFun (T := T) hs (‖b‖⁻¹ • b))) = fun x =>
        ((toFun hs (‖b‖⁻¹ • b) x : ℝ) : ℂ) from funext fun x => (ofReal_toFun hs _ x).symm,
        energy_toFun, ← ofReal_norm, h1]
      simp))
    have h' : ‖toFun (T := T) hs (‖b‖⁻¹ • b)‖ ≤ C :=
      (ContinuousMap.norm_le _ C.coe_nonneg).2 fun x => by
        rw [← Complex.norm_real, ofReal_toFun]
        exact ((toComplexFun hs _).norm_coe_le_norm x).trans h
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hb', mul_comm] at h'
    exact h'
  let L : (ι → Space s) →L[ℝ] C(AddCircle T, ι → ℝ) := LinearMap.mkContinuous
    { toFun := tupleFun hs
      map_add' := fun a b => by ext x i; simp [tupleFun]
      map_smul' := fun r a => by ext x i; simp [tupleFun] } (C : ℝ) fun a =>
    (ContinuousMap.norm_le _ (mul_nonneg C.coe_nonneg (norm_nonneg a))).2 fun x =>
      (pi_norm_le_iff_of_nonneg (mul_nonneg C.coe_nonneg (norm_nonneg a))).2 fun i =>
        (((toFun hs (a i)).norm_coe_le_norm x).trans (hbound (a i))).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) C.coe_nonneg)
  exact L.continuous

/-- The tuples whose values lie in an open set form an open set. -/
theorem isOpen_setOf_forall_tupleFun_mem (hs : 1 / 2 < s) {O : Set (ι → ℝ)} (hO : IsOpen O) :
    IsOpen {a : ι → Space s | ∀ x : AddCircle T, tupleFun hs a x ∈ O} := by
  have hcont := continuous_tupleFun (T := T) (ι := ι) hs (s := s)
  convert! (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hO).preimage hcont using 1
  ext a
  simp [MapsTo]

/-- The constant function one has finite energy. -/
theorem energy_one_ne_top (s : ℝ) :
    energy (T := T) s (fun x => (((1 : C(AddCircle T, ℝ)) x : ℝ) : ℂ)) ≠ ⊤ := by
  have h : ContDiff ℝ ∞ fun y : ℝ => (1 : C(AddCircle T, ℂ)) y := contDiff_const
  refine ne_of_eq_of_ne (congrArg (energy s) ?_) (energy_ne_top_of_contDiff s _ h)
  funext x
  simp

variable (T s) in
/-- The constant functions, as elements of the Sobolev space. -/
def constCLM : ℝ →L[ℝ] Space s :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ofFun (1 : C(AddCircle T, ℝ)) (energy_one_ne_top s))

/-- The values of a constant element. -/
@[simp] theorem toFun_constCLM (hs : 1 / 2 < s) (r : ℝ) (x : AddCircle T) :
    toFun hs (constCLM T s r) x = r := by
  simp [constCLM, toFun_ofFun]

/-- The coefficients of a constant. -/
theorem coeff_constCLM (r : ℝ) (n : ℤ) :
    coeff (constCLM T s r) n = if n = 0 then (r : ℂ) else 0 := by
  have h : (fun x : AddCircle T => (((1 : C(AddCircle T, ℝ)) x : ℝ) : ℂ)) = fourier 0 := by
    funext x
    simp
  simp only [constCLM, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    coeff_smul, ofFun]
  erw [coeff_ofCoeff]
  rw [h, fourierCoeff_fourier, Pi.single_apply]
  split_ifs <;> simp

end SobolevCircle.Space
