/-
The symplectic form of a cotangent bundle, with complex values.
-/
import Canon.Geometry.Manifold.ChernSimons.WKB.SmoothDensity
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The cotangent bundle of a Euclidean space

The points of the cotangent bundle of a Euclidean space `V` are pairs `(q, p)` of vectors. This file
has the forms `θ = p dq` and `dθ = dp ∧ dq` on it, with complex values, as the phase spaces of
semi-classical wave functions need them, and two remarks on the zero density.

## Main results

* `ComplementaryLemmas.WKB.extDeriv_cotangentOne`: the exterior derivative of `p dq` is `dp ∧ dq`.
* `ComplementaryLemmas.WKB.eq_zero_of_cotangentTwo`: the form `dp ∧ dq` is nondegenerate.
* `ComplementaryLemmas.WKB.hamiltonian_momentum`: the Hamiltonian vector field of the momentum `p` on the
  line `p = 0` of `T*ℝ`.
-/

open ContinuousLinearMap
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace ComplementaryLemmas.WKB

section Forms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The form `θ = p dq` at the point `z = (q, p)`. -/
def cotangentOne (z : V × V) : (V × V) [⋀^Fin 1]→L[ℝ] ℂ :=
  .ofSubsingleton ℝ _ ℂ 0 (Complex.ofRealCLM ∘L innerSL ℝ z.2 ∘L fst ℝ V V)

theorem cotangentOne_apply (z : V × V) (v : Fin 1 → V × V) :
    cotangentOne z v = ((⟪z.2, (v 0).1⟫ : ℝ) : ℂ) := rfl

variable (V) in
/-- The form `dp ∧ dq`. -/
def cotangentTwo : (V × V) [⋀^Fin 2]→L[ℝ] ℂ := extDeriv (cotangentOne : V × V → _) 0

variable [FiniteDimensional ℝ V]

variable (V) in
/-- The form `p dq` depends linearly on the point. -/
def cotangentOneCLM : (V × V) →L[ℝ] (V × V) [⋀^Fin 1]→L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := cotangentOne
      map_add' := fun x y ↦ by ext v; simp [cotangentOne_apply, inner_add_left]
      map_smul' := fun c x ↦ by ext v; simp [cotangentOne_apply, inner_smul_left] }

theorem contDiff_cotangentOne : ContDiff ℝ ∞ (cotangentOne : V × V → _) := by
  have : ContDiff ℝ ∞ fun z ↦ cotangentOneCLM V z := by fun_prop
  exact this

theorem extDeriv_cotangentOne (z : V × V) :
    extDeriv (cotangentOne : V × V → _) z = cotangentTwo V := by
  have e : (cotangentOne : V × V → _) = ⇑(cotangentOneCLM V) := rfl
  rw [cotangentTwo, e, extDeriv, extDeriv, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]

theorem cotangentTwo_apply (v w : V × V) :
    cotangentTwo V ![v, w] = ((⟪v.2, w.1⟫ - ⟪w.2, v.1⟫ : ℝ) : ℂ) := by
  have e : (cotangentOne : V × V → _) = ⇑(cotangentOneCLM V) := rfl
  rw [cotangentTwo, e, extDeriv, ContinuousLinearMap.fderiv]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, Fin.removeNth, ← e,
    cotangentOne_apply]
  ring

/-- The form `dp ∧ dq` is nondegenerate. -/
theorem eq_zero_of_cotangentTwo (v : V × V) (hv : ∀ w, cotangentTwo V ![v, w] = 0) : v = 0 := by
  have h1 := (cotangentTwo_apply v (v.2, 0)).symm.trans (hv _)
  have h2 := (cotangentTwo_apply v (0, v.1)).symm.trans (hv _)
  simp only [inner_zero_left, inner_zero_right, sub_zero, zero_sub, Complex.ofReal_eq_zero,
    neg_eq_zero, inner_self_eq_zero] at h1 h2
  exact Prod.ext h2 h1

end Forms

section Line

theorem cotangentTwo_real_apply (v w : ℝ × ℝ) :
    cotangentTwo ℝ ![v, w] = ((v.2 * w.1 - w.2 * v.1 : ℝ) : ℂ) := by
  rw [cotangentTwo_apply]
  simp [mul_comm]

/-- The position map `(q, p) ↦ q` of `T*ℝ` is smooth. -/
theorem contMDiff_fst_real : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) :=
  contMDiff_iff_contDiff.2 contDiff_fst

/-- The fibres of the position map `(q, p) ↦ q` of `T*ℝ` are isotropic. -/
theorem isotropic_fst_real (z v w : ℝ × ℝ)
    (hv : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) z v = 0)
    (hw : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) z w = 0) :
    cotangentTwo ℝ ![v, w] = 0 := by
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) z =
      ContinuousLinearMap.fst ℝ ℝ ℝ := by
    rw [mfderiv_eq_fderiv]; exact hasFDerivAt_fst.fderiv
  rw [hd] at hv hw
  have hv' : v.1 = 0 := hv
  have hw' : w.1 = 0 := hw
  simp [cotangentTwo_real_apply, hv', hw']

/-- The line `p = 0` of `T*ℝ`, with its points moved by `c`. -/
def zeroLine (c : ℝ) (q : ℝ) : ℝ × ℝ := (q + c, 0)

theorem contDiff_zeroLine (c : ℝ) : ContDiff ℝ ∞ (zeroLine c) :=
  (contDiff_id.add contDiff_const).prodMk contDiff_const

theorem mfderiv_zeroLine (c q : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (zeroLine c) q = ContinuousLinearMap.inl ℝ ℝ ℝ := by
  rw [mfderiv_eq_fderiv]
  exact (((hasFDerivAt_id q).add_const c).prodMk (hasFDerivAt_const 0 q)).fderiv

theorem injective_mfderiv_zeroLine (c q : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (zeroLine c) q) := by
  rw [mfderiv_zeroLine]
  exact fun a b h ↦ congrArg Prod.fst h

theorem isotropic_zeroLine (c q v w : ℝ) : cotangentTwo ℝ
    ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (zeroLine c) q v,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (zeroLine c) q w] = 0 := by
  rw [mfderiv_zeroLine]
  exact (cotangentTwo_real_apply (v, 0) (w, 0)).trans (by simp)

/-- The form `p dq` vanishes on the line `p = 0`. -/
theorem cotangentOne_zeroLine (c q : ℝ) : cotangentOne (zeroLine c q) = 0 := by
  ext v
  simp [cotangentOne_apply, zeroLine]

/-- The momentum `p`, the equation of the line `p = 0`. -/
def momentum : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM ∘L snd ℝ ℝ ℝ

/-- A vector on which the differential of `p` vanishes is tangent to the line `p = 0`. -/
theorem mem_range_mfderiv_zeroLine (c q : ℝ) (v : ℝ × ℝ)
    (hv : fderiv ℝ momentum (zeroLine c q) v = 0) :
    v ∈ Set.range (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (zeroLine c) q) := by
  rw [momentum.fderiv] at hv
  rw [mfderiv_zeroLine]
  exact ⟨v.1, Prod.ext rfl (Complex.ofReal_injective hv).symm⟩

/-- The Hamiltonian vector field of `p` on the line `p = 0` is the constant field `-1`. -/
theorem hamiltonian_momentum (c q : ℝ) (w : ℝ × ℝ) :
    cotangentTwo ℝ ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (zeroLine c) q (-1 : ℝ), w] =
      fderiv ℝ momentum (zeroLine c q) w := by
  rw [momentum.fderiv, mfderiv_zeroLine]
  exact (cotangentTwo_real_apply (-1, 0) w).trans (by simp [momentum])

end Line

section ZeroDensity

open Bundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} (h : Module.finrank ℝ E = n)

/-- The zero density is smooth. -/
theorem isSmoothDensity_zero (r : ℝ) : Manifold.IsSmoothDensity (M := M) I h r 0 :=
  ⟨Submodule.zero_mem _, fun _ _ _ _ ↦ contMDiffOn_const⟩

/-- The zero density is invariant under every vector field. -/
theorem isInvariantDensity_zero (Y : (x : M) → TangentSpace I x) :
    Manifold.IsInvariantDensity (h := h) (0 : C(_, ℂ)) Y := fun _ _ _ _ _ x _ ↦ by
  have : mfderiv I 𝓘(ℝ, ℂ) (fun _ : M ↦ (0 : ℂ)) x = 0 := mfderiv_const
  exact congrArg (fun D ↦ D (Y x)) this

end ZeroDensity

end ComplementaryLemmas.WKB
