/-
Alternating maps on a normed space: the wedge with a one-form, and one-forms with affine
coefficients.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The wedge with a one-form, and one-forms with affine coefficients

## The wedge of a one-form with a `k`-form

For a one-form `a`, a `k`-form `b` and a bilinear map `B` on their values, the alternatization
(`ContinuousAlternatingMap.alternatizeUncurryFin`) of `w ↦ B (a w) ∘ b` is the wedge product
`a ∧ b`, without factorial factors.  Its values are computed, in general and for `b` of degree
zero, one and two.

## One-forms with affine coefficients

Let `L : E →L[ℝ] V` and `T : E →L[ℝ] E →L[ℝ] V`.  The one-form on `E` whose value at `x` is the
linear map `v ↦ L v + T x v`, written as a map to alternating maps, is smooth, and its exterior
derivative (Mathlib's `extDeriv`) is the constant two-form `(u, v) ↦ T u v - T v u`.  The form
`x dy` on the plane `ℝ × ℝ` is treated separately: it is smooth and its exterior derivative is the
determinant `dx ∧ dy`.
-/

open scoped ContDiff

noncomputable section

namespace ContinuousAlternatingMap

section Wedge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  {k : ℕ}

/-- The alternatization of the map sending a vector `w` to the `k`-form `B (a w) ∘ b`, where `a`
is a one-form and `b` a `k`-form: on `v₀, …, vₖ` it is the sum over `i` of
`(-1) ^ i • B (a vᵢ) (b (v₀, …, vₖ without vᵢ))`. -/
theorem alternatizeUncurryFin_wedge_apply (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (a : E [⋀^Fin 1]→L[ℝ] V₁)
    (b : E [⋀^Fin k]→L[ℝ] V₂) (v : Fin (k + 1) → E) :
    alternatizeUncurryFin
        ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V₂ V₃ (Fin k)).flip b ∘L B ∘L
          (ofSubsingleton ℝ E V₁ (0 : Fin 1)).symm a) v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • B (a ![v i]) (b (Fin.removeNth i v)) := by
  simp only [alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun _ : Fin 1 => v i) = ![v i] := by
    funext j
    simp
  simp [h]

/-- The alternatization of `w ↦ B (a w) ∘ b` for a one-form `a` and a zero-form `b`: on `u` it
is `B (a u) b`. -/
theorem alternatizeUncurryFin_wedge_apply_zero (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (a : E [⋀^Fin 1]→L[ℝ] V₁) (b : E [⋀^Fin 0]→L[ℝ] V₂) (u : E) :
    alternatizeUncurryFin
        ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V₂ V₃ (Fin 0)).flip b ∘L B ∘L
          (ofSubsingleton ℝ E V₁ (0 : Fin 1)).symm a) ![u] =
      B (a ![u]) (b ![]) := by
  rw [alternatizeUncurryFin_wedge_apply]
  simp [Subsingleton.elim (Fin.removeNth 0 ![u]) ![]]

/-- The alternatization of `w ↦ B (a w) ∘ b` for two one-forms `a` and `b`: on `u, w` it is
`B (a u) (b w) - B (a w) (b u)`. -/
theorem alternatizeUncurryFin_wedge_apply_one (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (a : E [⋀^Fin 1]→L[ℝ] V₁) (b : E [⋀^Fin 1]→L[ℝ] V₂) (u w : E) :
    alternatizeUncurryFin
        ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V₂ V₃ (Fin 1)).flip b ∘L B ∘L
          (ofSubsingleton ℝ E V₁ (0 : Fin 1)).symm a) ![u, w] =
      B (a ![u]) (b ![w]) - B (a ![w]) (b ![u]) := by
  rw [alternatizeUncurryFin_wedge_apply]
  have h0 : Fin.removeNth (0 : Fin 2) ![u, w] = ![w] := by
    funext j
    fin_cases j
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u, w] = ![u] := by
    funext j
    fin_cases j
    rfl
  simp [Fin.sum_univ_two, h0, h1, sub_eq_add_neg]

/-- The alternatization of `w ↦ B (a w) ∘ b` for a one-form `a` and a two-form `b`: on
`u, v, w` it is `B (a u) (b (v, w)) - B (a v) (b (u, w)) + B (a w) (b (u, v))`. -/
theorem alternatizeUncurryFin_wedge_apply_two (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (a : E [⋀^Fin 1]→L[ℝ] V₁) (b : E [⋀^Fin 2]→L[ℝ] V₂) (u v w : E) :
    alternatizeUncurryFin
        ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V₂ V₃ (Fin 2)).flip b ∘L B ∘L
          (ofSubsingleton ℝ E V₁ (0 : Fin 1)).symm a) ![u, v, w] =
      B (a ![u]) (b ![v, w]) - B (a ![v]) (b ![u, w]) + B (a ![w]) (b ![u, v]) := by
  rw [alternatizeUncurryFin_wedge_apply]
  have h0 : Fin.removeNth (0 : Fin 3) ![u, v, w] = ![v, w] := by
    funext j
    fin_cases j <;> rfl
  have h1 : Fin.removeNth (1 : Fin 3) ![u, v, w] = ![u, w] := by
    funext j
    fin_cases j <;> rfl
  have h2 : Fin.removeNth (2 : Fin 3) ![u, v, w] = ![u, v] := by
    funext j
    fin_cases j <;> rfl
  simp [Fin.sum_univ_three, h0, h1, h2, sub_eq_add_neg]

end Wedge

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The one-form `x ↦ (v ↦ L v + T x v)` on a normed space, as a map to alternating maps, is
smooth. -/
theorem contDiff_ofSubsingleton_add_apply (L : E →L[ℝ] V) (T : E →L[ℝ] E →L[ℝ] V) :
    ContDiff ℝ ∞ (fun x : E => ofSubsingleton ℝ E V (0 : Fin 1) (L + T x)) :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V) (0 : Fin 1)).contDiff.comp
    (contDiff_const.add T.contDiff)

/-- The exterior derivative of the one-form `x ↦ (v ↦ L v + T x v)` on a normed space: on `u`,
`v` it is `T u v - T v u`. -/
theorem extDeriv_ofSubsingleton_add_apply (L : E →L[ℝ] V) (T : E →L[ℝ] E →L[ℝ] V) (x u v : E) :
    extDeriv (fun x : E => ofSubsingleton ℝ E V (0 : Fin 1) (L + T x)) x ![u, v] =
      T u v - T v u := by
  have hd : DifferentiableAt ℝ (fun x : E => ofSubsingleton ℝ E V (0 : Fin 1) (L + T x)) x :=
    ((contDiff_ofSubsingleton_add_apply L T).differentiable (by simp)).differentiableAt
  rw [extDeriv_apply hd]
  have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
    funext j
    fin_cases j
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    funext j
    fin_cases j
    rfl
  have hf : ∀ w : E, fderiv ℝ (fun x : E => (ofSubsingleton ℝ E V (0 : Fin 1) (L + T x)) ![w]) x =
      T.flip w := by
    intro w
    have : (fun x : E => (ofSubsingleton ℝ E V (0 : Fin 1) (L + T x)) ![w]) =
        fun x : E => L w + T.flip w x := by
      funext x
      simp
    rw [this]
    exact ((T.flip w).hasFDerivAt.const_add (L w)).fderiv
  rw [Fin.sum_univ_two, h0, h1, hf, hf]
  simp [sub_eq_add_neg]

end Affine

section Plane

/-- The one-form `x dy` on the plane, as a map to alternating maps, is smooth. -/
theorem contDiff_fst_smul_ofSubsingleton_snd :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => q.1 • ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
  contDiff_fst.smul contDiff_const

/-- The exterior derivative of the one-form `x dy` on the plane is the determinant: on `u`, `v`
it is `u.1 * v.2 - v.1 * u.2`. -/
theorem extDeriv_fst_smul_ofSubsingleton_snd (p u v : ℝ × ℝ) :
    extDeriv (fun q : ℝ × ℝ => q.1 • ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) p ![u, v] = u.1 * v.2 - v.1 * u.2 := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.1 • ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (contDiff_fst_smul_ofSubsingleton_snd.differentiable (by simp)).differentiableAt
  rw [extDeriv_apply hd]
  have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
    funext j
    fin_cases j
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    funext j
    fin_cases j
    rfl
  have hf : ∀ w : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => (q.1 • ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) ![w]) p = w.2 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    intro w
    have : (fun q : ℝ × ℝ => (q.1 • ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) ![w]) = fun q : ℝ × ℝ => w.2 * q.1 := by
      funext q
      simp [mul_comm]
    rw [this]
    have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).const_mul w.2
    exact h.fderiv
  rw [Fin.sum_univ_two, h0, h1, hf, hf]
  simp
  ring

end Plane

end ContinuousAlternatingMap
