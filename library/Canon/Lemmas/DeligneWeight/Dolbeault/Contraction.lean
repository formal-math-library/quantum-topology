/-
Contractions with antiholomorphic vectors and the exterior derivative.
-/
import Canon.Lemmas.DeligneWeight.Dolbeault.Types

/-!
# Contractions and the exterior derivative

For the contraction `ι` with a constant antiholomorphic vector, `dι + ιd` is the derivative `∂̄`
along this vector.

## Main definitions

* `FurtherNotions.DeligneWeight.dbarDeriv J v f`: the derivative of `f` along `v + i J v`.
* `FurtherNotions.DeligneWeight.barKer J v n`: the `n`-forms whose contraction with `v + i J v` is zero.

## Main results

* `FurtherNotions.DeligneWeight.barContract_extDeriv`: Cartan's formula on forms with zero contraction.
* `FurtherNotions.DeligneWeight.differentiableAt_of_mem_antiLT_one`: a closed form without
  antiholomorphic factors is complex differentiable.
-/

open Complex ContinuousAlternatingMap Topology
open scoped ComplexConjugate

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E →L[ℝ] E} {n : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The derivative of a function along the antiholomorphic vector `v + i J v`. -/
def dbarDeriv (J : E →L[ℝ] E) (v : E) (f : E → V) (x : E) : V :=
  fderiv ℝ f x v + I • fderiv ℝ f x (J v)

/-- The derivative commutes with complex linear maps. -/
theorem dbarDeriv_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (L : V →L[ℂ] W)
    {f : E → V} {x v : E} (hf : DifferentiableAt ℝ f x) :
    dbarDeriv J v (fun y => L (f y)) x = L (dbarDeriv J v f x) := by
  have h := (L.restrictScalars ℝ).hasFDerivAt.comp x hf.hasFDerivAt
  rw [dbarDeriv, dbarDeriv, show fderiv ℝ (fun y => L (f y)) x = _ from h.fderiv, map_add, map_smul]
  rfl

variable (J) in
/-- The forms of degree `n` whose contraction with `v + i J v` vanishes. -/
def barKer (v : E) : (n : ℕ) → Submodule ℂ (E [⋀^Fin n]→L[ℝ] ℂ)
  | 0 => ⊤
  | _ + 1 => (barContract J v).ker

theorem isClosed_barKer (v : E) (n : ℕ) :
    IsClosed (barKer J v n : Set (E [⋀^Fin n]→L[ℝ] ℂ)) := by
  cases n with
  | zero => exact isClosed_univ
  | succ n => exact (barContract J v).isClosed_ker

theorem antiLT_one_le_barKer (v : E) (n : ℕ) : antiLT J 1 n ≤ barKer J v n := by
  cases n with
  | zero => exact le_top
  | succ n => exact fun η h => mem_antiLT_zero.1 (mem_antiLT_succ.1 h v)

theorem barContract_barContract (u v : E) (η : E [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    barContract J u (barContract J v η) = -barContract J v (barContract J u η) := by
  conv_rhs => rw [barContract_apply u, map_add, map_smul, barContract_curryLeft,
    barContract_curryLeft, smul_neg, ← neg_add, neg_neg]
  rfl

/-- Contractions keep the vanishing of another contraction. -/
theorem barContract_mem_barKer {u v : E} {η : E [⋀^Fin (n + 1)]→L[ℝ] ℂ}
    (h : u = v ∨ η ∈ barKer J u (n + 1)) : barContract J v η ∈ barKer J u n := by
  cases n with
  | zero => trivial
  | succ n =>
    refine LinearMap.mem_ker.2 ?_
    rcases h with rfl | h
    · refine (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1 ?_
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 (barContract_barContract u u η)
    · exact (barContract_barContract u v η).trans (neg_eq_zero.2 <|
        (congrArg (barContract J v) (show barContract J u η = 0 from h)).trans (_root_.map_zero _))

/-- **Cartan's formula**, for a form whose contraction vanishes. -/
theorem barContract_extDeriv {w : E → E [⋀^Fin n]→L[ℝ] ℂ} {x v : E}
    (hw : ∀ᶠ y in 𝓝 x, w y ∈ barKer J v n) :
    barContract J v (extDeriv w x) = dbarDeriv J v w x := by
  have h := fderiv_mem_of_isClosed (isClosed_barKer v n) hw
  cases n with
  | zero =>
    ext u
    simp [barContract_apply, extDeriv, dbarDeriv, alternatizeUncurryFin_apply]
  | succ n =>
    rw [extDeriv, barContract_alternatizeUncurryFin, alternatizeUncurryFin_eq_zero, sub_zero]
    · rfl
    · exact h

section Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {x : F}

/-- A function with zero derivative along all antiholomorphic vectors is complex differentiable. -/
theorem differentiableAt_of_dbarDeriv_eq_zero {f : F → V} (hf : DifferentiableAt ℝ f x)
    (h : ∀ v, dbarDeriv (.lsmul ℝ ℂ I) v f x = 0) : DifferentiableAt ℂ f x := by
  have hI : ∀ v, fderiv ℝ f x (I • v) = I • fderiv ℝ f x v := fun v => by
    rw [eq_neg_of_add_eq_zero_left (h v), smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg,
      ContinuousLinearMap.lsmul_apply]
  refine (differentiableAt_iff_restrictScalars ℝ hf).2 ⟨
    { toFun := fderiv ℝ f x
      map_add' := map_add _
      map_smul' := fun c v => ?_
      cont := (fderiv ℝ f x).continuous }, rfl⟩
  have hv : c • v = c.re • v + c.im • I • v := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im]
  rw [hv, map_add, map_smul, map_smul, hI, RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul,
    smul_smul, ← add_smul, re_add_im]

/-- A form without antiholomorphic factors whose exterior derivative has none is complex
differentiable. -/
theorem differentiableAt_of_mem_antiLT_one {w : F → F [⋀^Fin n]→L[ℝ] ℂ}
    (hw : DifferentiableAt ℝ w x) (h : ∀ᶠ y in 𝓝 x, w y ∈ antiLT (.lsmul ℝ ℂ I) 1 n)
    (hd : extDeriv w x ∈ antiLT (.lsmul ℝ ℂ I) 1 (n + 1)) : DifferentiableAt ℂ w x :=
  differentiableAt_of_dbarDeriv_eq_zero hw fun v =>
    (barContract_extDeriv (h.mono fun _ hy => antiLT_one_le_barKer v n hy)).symm.trans
      (antiLT_one_le_barKer v (n + 1) hd)

/-- The contraction is antilinear in the vector. -/
theorem barContract_smul (c : ℂ) (v : F) (η : F [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    barContract (.lsmul ℝ ℂ I) (c • v) η = conj c • barContract (.lsmul ℝ ℂ I) v η := by
  have hv : c • v = c.re • v + c.im • I • v := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im]
  have hc : conj c = c.re - c.im * I := by apply Complex.ext <;> simp
  ext w
  have hI : η (Matrix.vecCons (I • I • v) w) = -η (Matrix.vecCons v w) := by
    rw [smul_smul, I_mul_I, neg_smul, one_smul]
    exact DFunLike.congr_fun (η.curryLeft.map_neg v) w
  simp only [barContract_apply, ContinuousLinearMap.lsmul_apply, hv, map_add, map_smul]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    curryLeft_apply_apply, hI, hc, real_smul, smul_eq_mul]
  linear_combination (c.im * η (Matrix.vecCons (I • v) w)) * I_mul_I

end Complex

end FurtherNotions.DeligneWeight

end
