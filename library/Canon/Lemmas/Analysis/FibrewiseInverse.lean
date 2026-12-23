/-
Inverting smooth maps that keep a parameter and change a real coordinate.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fibrewise inverses

A smooth function of a parameter and a real variable, which in the latter has positive derivative
and takes every value, has a smooth inverse in that variable.

## Main results

* `Real.exists_contDiff_fibrewise_inverse`: the inverse.
-/

open scoped ContDiff
open Set Function

namespace Real

/-- **Fibrewise inverses.**  Let `f` be smooth on the product of a finite-dimensional space and
the line, with positive derivative in the second variable and taking every value in it.  Then the
solution `u` of `f (t, u) = w` depends smoothly on `t` and `w`. -/
theorem exists_contDiff_fibrewise_inverse {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {f : P × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ t u, 0 < deriv (fun u => f (t, u)) u) (hsurj : ∀ t, Surjective fun u => f (t, u)) :
    ∃ G : P × ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t u, G (t, f (t, u)) = u) ∧
      ∀ t w, f (t, G (t, w)) = w := by
  have : CompleteSpace (P × ℝ) := FiniteDimensional.complete ℝ _
  set Φ : P × ℝ → P × ℝ := fun p => (p.1, f p) with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk hf
  have hmono : ∀ t, StrictMono fun u => f (t, u) := fun t => strictMono_of_deriv_pos (hd t)
  have hbij : Bijective Φ := by
    constructor
    · rintro ⟨t, u⟩ ⟨t', u'⟩ h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      exact Prod.ext rfl ((hmono _).injective h2)
    · rintro ⟨t, w⟩
      obtain ⟨u, hu⟩ := hsurj t w
      exact ⟨(t, u), Prod.ext rfl hu⟩
  have hinj : ∀ p, Injective (fderiv ℝ Φ p) := by
    rintro ⟨t, u⟩
    have hD := (hf.differentiable (by simp) (t, u)).hasFDerivAt
    have hfd : fderiv ℝ Φ (t, u) =
        (ContinuousLinearMap.fst ℝ P ℝ).prod (fderiv ℝ f (t, u)) :=
      (hasFDerivAt_fst.prodMk hD).fderiv
    have hγ : HasDerivAt (fun u : ℝ => ((t, u) : P × ℝ)) ((0 : P), (1 : ℝ)) u :=
      (hasDerivAt_const u t).prodMk (hasDerivAt_id u)
    have h01 : fderiv ℝ f (t, u) (0, 1) = deriv (fun u => f (t, u)) u :=
      (hD.comp_hasDerivAt u hγ).deriv.symm
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hw
    rw [hfd] at hw
    obtain ⟨h1, h2⟩ := Prod.mk.inj hw
    have ha : a = 0 := h1
    subst ha
    replace h2 : fderiv ℝ f (t, u) (b • ((0 : P), (1 : ℝ))) = 0 := by
      simpa using h2
    rw [map_smul, h01, smul_eq_zero] at h2
    rcases h2 with rfl | h2
    · rfl
    · exact absurd h2 (hd t u).ne'
  let e : P × ℝ → (P × ℝ) ≃L[ℝ] (P × ℝ) := fun p =>
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ Φ p : P × ℝ →ₗ[ℝ] P × ℝ)
      (hinj p)).toContinuousLinearEquiv
  have he : ∀ p, ((e p : (P × ℝ) ≃L[ℝ] (P × ℝ)) : P × ℝ →L[ℝ] P × ℝ) = fderiv ℝ Φ p :=
    fun p => ContinuousLinearMap.ext fun w => rfl
  have hopen : IsOpenMap Φ := isOpenMap_of_hasStrictFDerivAt_equiv (f' := e) fun p => by
    rw [he p]
    exact hΦs.hasStrictFDerivAt (by simp)
  let H : P × ℝ ≃ₜ P × ℝ := (Equiv.ofBijective Φ hbij).toHomeomorphOfContinuousOpen
    hΦs.continuous hopen
  have hsymm : ContDiff ℝ ∞ (H.symm : P × ℝ → P × ℝ) :=
    Homeomorph.contDiff_symm H (f₀' := e) (fun p => by
      rw [he p]
      exact (hΦs.differentiable (by simp) p).hasFDerivAt) hΦs
  refine ⟨fun q => (H.symm q).2, contDiff_snd.comp hsymm, fun t u => ?_, fun t w => ?_⟩
  · exact congrArg Prod.snd (H.symm_apply_apply (t, u))
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (H.apply_symm_apply (t, w))
    have h1' : (H.symm (t, w)).1 = t := h1
    show f (t, (H.symm (t, w)).2) = w
    rw [show (t, (H.symm (t, w)).2) = H.symm (t, w) from Prod.ext h1'.symm rfl]
    exact h2

end Real
