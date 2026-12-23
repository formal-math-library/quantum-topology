/-
Closed forms on a half-plane that a translation keeps.
-/
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Invariant forms on a half-plane

Let `α` be a smooth form on the half-plane `y > c` that the translation `z ↦ z + 1` keeps.

## Main results

* `ComplementaryLemmas.CuspForms.exists_invariant_primitive_one`: if `α` is a closed `1`-form, then `α` is
  the sum of a constant multiple of `dx` and the derivative of an invariant function.
* `ComplementaryLemmas.CuspForms.exists_invariant_primitive_two`: a `2`-form is the derivative of an
  invariant `1`-form.
-/

noncomputable section

open Complex MeasureTheory Set
open scoped ContDiff

namespace ComplementaryLemmas.CuspForms

/-- The half-plane `y > c`. -/
def above (c : ℝ) : Set ℂ := {z | c < z.im}

theorem isOpen_above (c : ℝ) : IsOpen (above c) := isOpen_lt continuous_const continuous_im

theorem convex_above (c : ℝ) : Convex ℝ (above c) := convex_halfSpace_im_gt c

theorem add_one_mem_above {c : ℝ} {z : ℂ} : z + 1 ∈ above c ↔ z ∈ above c := by
  simp [above]

/-- A form of degree at least `3` on the plane is zero. -/
theorem eq_zero_of_three_le {i : ℕ} (hi : 3 ≤ i) (α : ℂ [⋀^Fin i]→L[ℝ] ℂ) : α = 0 := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    (basisOneI.ext_alternating fun v hv => ?_)
  have := Fintype.card_le_of_injective v hv
  simp only [Fintype.card_fin] at this
  omega

/-- A `2`-form on the plane is determined by its value at `1` and `I`. -/
theorem ext_two {α β : ℂ [⋀^Fin 2]→L[ℝ] ℂ} (h : α ![1, I] = β ![1, I]) : α = β := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    (basisOneI.ext_alternating fun v hv => ?_)
  have h01 : v 0 ≠ v 1 := fun e => zero_ne_one (hv e)
  have hcases : (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 1 ∧ v 1 = 0) := by omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have e : (fun k => basisOneI (v k)) = ![1, I] := by
      funext k
      fin_cases k <;> simp [h0, h1]
    rw [e]
    exact h
  · have e : (fun k => basisOneI (v k)) = ![1, I] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext k
      fin_cases k <;> simp [h0, h1]
    rw [e, AlternatingMap.map_swap _ _ zero_ne_one, AlternatingMap.map_swap _ _ zero_ne_one]
    exact congrArg Neg.neg h

/-- The form `dx`. -/
def dx : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ 0 (ofRealCLM ∘L reCLM)

theorem dx_apply (v : Fin 1 → ℂ) : dx v = (v 0).re := rfl

/-- A closed form of degree `0` on a half-plane is constant. -/
theorem exists_eq_of_extDeriv_eq_zero {c : ℝ} {α : ℂ → ℂ [⋀^Fin 0]→L[ℝ] ℂ}
    (h1 : ContDiffOn ℝ ∞ α (above c)) (h2 : ∀ z ∈ above c, extDeriv α z = 0) :
    ∃ a, ∀ z ∈ above c, α z = a := by
  have h3 : ∀ z ∈ above c, fderivWithin ℝ α (above c) z = 0 := fun z hz => by
    rw [fderivWithin_of_isOpen (isOpen_above c) hz]
    ext v w
    have h := congrArg (fun β => β ![v]) (h2 z hz)
    simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h
    rw [Subsingleton.elim w ((0 : Fin 1).removeNth ![v])]
    simpa using h
  obtain hp : (((c + 1 : ℝ) : ℂ) * I) ∈ above c := by simp [above]
  exact ⟨_, fun z hz => (convex_above c).is_const_of_fderivWithin_eq_zero
    (h1.differentiableOn (by simp)) h3 hz hp⟩

theorem extDeriv_fun_sub {i : ℕ} {α β : ℂ → ℂ [⋀^Fin i]→L[ℝ] ℂ} {z : ℂ}
    (hα : DifferentiableAt ℝ α z) (hβ : DifferentiableAt ℝ β z) :
    extDeriv (fun z => α z - β z) z = extDeriv α z - extDeriv β z := by
  rw [extDeriv, fderiv_fun_sub hα hβ]
  exact map_sub (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ ℂ ℂ) _ _

/-- The exterior derivative of the function `x` times a constant. -/
theorem extDeriv_re_smul (A : ℂ [⋀^Fin 0]→L[ℝ] ℂ) (z : ℂ) :
    extDeriv (fun z : ℂ => z.re • A) z = A ![] • dx := by
  have h : HasFDerivAt (fun z : ℂ => z.re • A) (reCLM.smulRight A) z :=
    reCLM.hasFDerivAt.smul_const A
  ext v
  rw [extDeriv, h.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [dx_apply, Subsingleton.elim ((0 : Fin 1).removeNth v) ![], mul_comm]

/-- A closed invariant `1`-form is the sum of a constant multiple of `dx` and the derivative of an
invariant function. -/
theorem exists_invariant_primitive_one {c : ℝ} {α : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℂ}
    (h0 : ∀ z, α (z + 1) = α z) (h1 : ContDiffOn ℝ ∞ α (above c))
    (h2 : ∀ z ∈ above c, extDeriv α z = 0) : ∃ (a : ℂ) (β : ℂ → ℂ [⋀^Fin 0]→L[ℝ] ℂ),
      (∀ z ∈ above c, β (z + 1) = β z) ∧ ContDiffOn ℝ ∞ β (above c) ∧
        ∀ z ∈ above c, α z - a • dx = extDeriv β z := by
  have hp : (((c + 1 : ℝ) : ℂ) * I) ∈ above c := by simp [above]
  obtain ⟨θ, hθ, hd⟩ := StarConvexPrimitive.exists_extDeriv_eq_of_starConvex (isOpen_above c)
    ((convex_above c).starConvex hp) h1 h2
  have hθ' : ContDiffOn ℝ ∞ (fun z => θ (z + 1)) (above c) :=
    hθ.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz => add_one_mem_above.2 hz
  have hdiff : ∀ z ∈ above c, DifferentiableAt ℝ θ z := fun z hz =>
    (hθ.contDiffAt ((isOpen_above c).mem_nhds hz)).differentiableAt (by simp)
  have hτ : ∀ z ∈ above c, extDeriv (fun z => θ (z + 1) - θ z) z = 0 := fun z hz => by
    have h : extDeriv (fun z => θ (z + 1)) z = extDeriv θ (z + 1) := by
      rw [extDeriv, extDeriv, fderiv_comp_add_right]
    rw [extDeriv_fun_sub ((hθ'.contDiffAt ((isOpen_above c).mem_nhds hz)).differentiableAt
      (by simp)) (hdiff z hz), h, hd _ (add_one_mem_above.2 hz), hd z hz, h0, sub_self]
  obtain ⟨A, hA⟩ := exists_eq_of_extDeriv_eq_zero (hθ'.sub hθ) hτ
  refine ⟨A ![], fun z => θ z - z.re • A, fun z hz => ?_, ?_, fun z hz => ?_⟩
  · have h : (z + 1).re • A = z.re • A + A := by
      ext v
      simp [add_mul]
    dsimp only
    rw [h, ← sub_sub, sub_right_comm, sub_eq_iff_eq_add.1 (hA z hz), add_sub_cancel_left]
  · exact hθ.sub (reCLM.contDiff.smul contDiff_const).contDiffOn
  · have h : DifferentiableAt ℝ (fun z : ℂ => z.re • A) z :=
      (reCLM.hasFDerivAt.smul_const A).differentiableAt
    rw [extDeriv_fun_sub (hdiff z hz) h, extDeriv_re_smul, hd z hz]

/-- The derivative of the integral over the vertical segment from the height `b`. -/
theorem hasDerivAt_vertical {c b : ℝ} (hb : c < b) {h : ℂ → ℂ} (hh : ContinuousOn h (above c))
    {z : ℂ} (hz : z ∈ above c) : HasDerivAt (fun s : ℝ => (s - b) • ∫ t in (0 : ℝ)..1,
      h (z.re + (b + t * (s - b) : ℝ) * I)) (h z) z.im := by
  have h1 : (fun s : ℝ => (s - b) • ∫ t in (0 : ℝ)..1, h (z.re + (b + t * (s - b) : ℝ) * I)) =
      fun s => ∫ u in b..s, h (z.re + (u : ℝ) * I) := by
    funext s
    have h2 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun u : ℝ => h (z.re + (u : ℝ) * I)) (s - b) b
    rw [mul_zero, add_zero, mul_one, add_sub_cancel] at h2
    rw [← h2]
    simp only [mul_comm]
  rw [h1]
  have hcont : ContinuousOn (fun u : ℝ => h (z.re + (u : ℝ) * I)) (Ioi c) :=
    hh.comp (by fun_prop) fun u hu => by simpa [above] using hu
  have hz' : c < z.im := hz
  have h3 : (z.re + (z.im : ℝ) * I : ℂ) = z := re_add_im z
  conv =>
    enter [2]
    rw [← h3]
  refine intervalIntegral.integral_hasDerivAt_right (f := fun u : ℝ => h (z.re + (u : ℝ) * I)) ?_ ?_
    (hcont.continuousAt (Ioi_mem_nhds hz'))
  · exact (hcont.mono fun u hu => (lt_min hb hz').trans_le hu.1).intervalIntegrable
  · exact ⟨Ioi c, Ioi_mem_nhds hz', hcont.aestronglyMeasurable measurableSet_Ioi⟩

/-- A `2`-form is the derivative of an invariant `1`-form. -/
theorem exists_invariant_primitive_two {c : ℝ} {α : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℂ}
    (h0 : ∀ z, α (z + 1) = α z) (h1 : ContDiffOn ℝ ∞ α (above c)) :
    ∃ β : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℂ, (∀ z, β (z + 1) = β z) ∧ ContDiffOn ℝ ∞ β (above c) ∧
      ∀ z ∈ above c, α z = extDeriv β z := by
  set h : ℂ → ℂ := fun z => α z ![1, I] with hdef
  set f : ℂ → ℂ := fun z => (z.im - (c + 1)) • ∫ t in (0 : ℝ)..1,
    h (z.re + (c + 1 + t * (z.im - (c + 1)) : ℝ) * I) with hf
  have hh : ContDiffOn ℝ ∞ h (above c) :=
    (ContinuousAlternatingMap.apply ℝ ℂ ℂ ![1, I]).contDiff.comp_contDiffOn h1
  have hfs : ContDiffOn ℝ ∞ f (above c) := by
    have hγ : ContDiff ℝ ∞ fun y : ℂ × ℝ =>
        (y.1.re + (c + 1 + y.2 * (y.1.im - (c + 1)) : ℝ) * I : ℂ) := by
      have h1 : ContDiff ℝ ∞ fun y : ℂ × ℝ => (y.1.re : ℂ) :=
        ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_fst)
      have h2 : ContDiff ℝ ∞ fun y : ℂ × ℝ => c + 1 + y.2 * (y.1.im - (c + 1)) :=
        contDiff_const.add (contDiff_snd.mul ((imCLM.contDiff.comp contDiff_fst).sub
          contDiff_const))
      exact h1.add ((ofRealCLM.contDiff.comp h2).mul contDiff_const)
    have h3 := StarConvexPrimitive.contDiffOn_parametric_intervalIntegral (isOpen_above c)
      ((isOpen_above c).preimage hγ.continuous) (fun z hz t ht => ?_)
      (hh.comp hγ.contDiffOn fun y hy => hy)
    · exact ((imCLM.contDiff.sub contDiff_const).contDiffOn).smul h3
    · have hz' : c < z.im := hz
      simp only [above, mem_preimage, mem_ofPred_eq, add_im, ofReal_im, mul_im, I_re, I_im,
        ofReal_re, mul_zero, mul_one, zero_add, add_zero]
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith
      · nlinarith [mul_pos h0 (sub_pos.2 hz'), ht.2]
  have hfd : ∀ z ∈ above c, DifferentiableAt ℝ f z := fun z hz =>
    (hfs.contDiffAt ((isOpen_above c).mem_nhds hz)).differentiableAt (by simp)
  have hfI : ∀ z ∈ above c, fderiv ℝ f z I = h z := fun z hz => by
    have h2 : HasDerivAt (fun s : ℝ => (z.re + (s : ℝ) * I : ℂ)) I z.im := by
      simpa using ((hasDerivAt_id z.im).ofReal_comp.mul_const I).const_add (z.re : ℂ)
    have h3 : HasFDerivAt f (fderiv ℝ f z) (z.re + (z.im : ℝ) * I : ℂ) := by
      rw [re_add_im]
      exact (hfd z hz).hasFDerivAt
    have h4 := h3.comp_hasDerivAt z.im h2
    refine h4.unique ((hasDerivAt_vertical (lt_add_one c) hh.continuousOn hz).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_))
    simp [hf]
  refine ⟨fun z => -f z • dx, fun z => ?_, ?_, fun z hz => ?_⟩
  · have h2 : f (z + 1) = f z := by
      simp only [hf, hdef]
      congr 2
      · simp
      · funext t
        rw [← h0 (z.re + _)]
        simp only [add_re, add_im, one_re, one_im, ofReal_add, ofReal_one, add_zero]
        congr 2
        ring
    exact congrArg (fun w : ℂ => -w • dx) h2
  · exact hfs.neg.smul contDiffOn_const
  · refine ext_two ?_
    have h2 : HasFDerivAt (fun z => -f z • dx) ((-fderiv ℝ f z).smulRight dx) z :=
      (hfd z hz).hasFDerivAt.neg.smul_const dx
    rw [extDeriv, h2.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      Fin.sum_univ_two]
    have h3 : (1 : Fin 2).removeNth ![(1 : ℂ), I] 0 = 1 := rfl
    simp [dx_apply, hfI z hz, h3, hdef]

/-- A multiple of `dx` that is the derivative of an invariant function is zero. -/
theorem eq_zero_of_smul_dx_eq {c : ℝ} {a : ℂ} {β : ℂ → ℂ [⋀^Fin 0]→L[ℝ] ℂ}
    (h0 : ∀ z, β (z + 1) = β z) (h1 : ContDiffOn ℝ ∞ β (above c))
    (h2 : ∀ z ∈ above c, a • dx = extDeriv β z) : a = 0 := by
  set A : ℂ [⋀^Fin 0]→L[ℝ] ℂ := ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) a with hA
  have hd : ∀ z ∈ above c, extDeriv (fun z => β z - z.re • A) z = 0 := fun z hz => by
    have h : DifferentiableAt ℝ (fun z : ℂ => z.re • A) z :=
      (reCLM.hasFDerivAt.smul_const A).differentiableAt
    rw [extDeriv_fun_sub ((h1.contDiffAt ((isOpen_above c).mem_nhds hz)).differentiableAt (by simp))
      h, extDeriv_re_smul, ← h2 z hz]
    exact sub_self _
  obtain ⟨b, hb⟩ := exists_eq_of_extDeriv_eq_zero
    (h1.sub (reCLM.contDiff.smul contDiff_const).contDiffOn) hd
  have hp : (((c + 1 : ℝ) : ℂ) * I) ∈ above c := by simp [above]
  have h3 := (hb _ (add_one_mem_above.2 hp)).trans (hb _ hp).symm
  have h4 := congrArg (fun γ => γ ![]) h3
  simpa [h0, hA] using h4

end ComplementaryLemmas.CuspForms
