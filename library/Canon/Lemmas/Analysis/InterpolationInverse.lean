/-
A smooth family of inverses for the straight path from the identity to an increasing
diffeomorphism of the line.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inverting the straight path from the identity to an increasing diffeomorphism

Let `L` be a smooth function on the line with positive derivative which is the identity outside
a bounded interval, and let `ρ` be a smooth function with values in `[0, 1]`.  The functions
`u ↦ u + ρ t * (L u - u)` interpolate between the identity (`ρ t = 0`) and `L` (`ρ t = 1`); each
of them is an increasing bijection of the line, and their inverses depend smoothly on `t` and on
the value.

## Main results

* `Real.exists_contDiff_inverse_interpolation`: a jointly smooth family of inverses.
-/

open scoped ContDiff
open Set Function

namespace Real

variable {L ρ : ℝ → ℝ}

/-- The derivative of `u ↦ u + r * (L u - u)`. -/
theorem hasDerivAt_interpolation (hL : ContDiff ℝ ∞ L) (r u : ℝ) :
    HasDerivAt (fun u => u + r * (L u - u)) (1 + r * (deriv L u - 1)) u :=
  (hasDerivAt_id u).add
    ((((hL.differentiable (by simp)) u).hasDerivAt.sub (hasDerivAt_id u)).const_mul r)

/-- The derivative of `u ↦ u + r * (L u - u)` is positive when `0 ≤ r ≤ 1` and the derivative of
`L` is positive. -/
theorem interpolation_deriv_pos (hL' : ∀ u, 0 < deriv L u) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (u : ℝ) : 0 < 1 + r * (deriv L u - 1) := by
  rcases h1.lt_or_eq with h | h
  · nlinarith [mul_nonneg h0 (hL' u).le]
  · rw [h]
    linarith [hL' u]

/-- The function `u ↦ u + r * (L u - u)` is strictly increasing when `0 ≤ r ≤ 1` and the
derivative of `L` is positive. -/
theorem strictMono_interpolation (hL : ContDiff ℝ ∞ L) (hL' : ∀ u, 0 < deriv L u) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) : StrictMono fun u => u + r * (L u - u) :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_interpolation hL r u).deriv]
    exact interpolation_deriv_pos hL' h0 h1 u

/-- The function `u ↦ u + r * (L u - u)` is onto when `L` is the identity outside `[a, b]`. -/
theorem surjective_interpolation (hL : ContDiff ℝ ∞ L) {a b : ℝ} (ha : ∀ u, u ≤ a → L u = u)
    (hb : ∀ u, b ≤ u → L u = u) (r : ℝ) : Surjective fun u => u + r * (L u - u) := by
  intro v
  rcases le_or_gt v a with hva | hva
  · exact ⟨v, by simp [ha v hva]⟩
  rcases le_or_gt b v with hbv | hbv
  · exact ⟨v, by simp [hb v hbv]⟩
  have hab : a ≤ b := (hva.trans hbv).le
  have hc : ContinuousOn (fun u => u + r * (L u - u)) (Icc a b) := by
    have := hL.continuous
    fun_prop
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc hab hc
    (show v ∈ Icc (a + r * (L a - a)) (b + r * (L b - b)) by
      rw [ha a le_rfl, hb b le_rfl]
      simpa using ⟨hva.le, hbv.le⟩)
  exact ⟨u, hu⟩

/-- **A smooth family of inverses.**  Let `L` be smooth with positive derivative and the identity
outside `[a, b]`, and let `ρ` be smooth with values in `[0, 1]`.  Then the functions
`u ↦ u + ρ t * (L u - u)` have inverses which depend smoothly on `t` and the value. -/
theorem exists_contDiff_inverse_interpolation (hL : ContDiff ℝ ∞ L) (hρ : ContDiff ℝ ∞ ρ)
    (hL' : ∀ u, 0 < deriv L u) (hρ0 : ∀ t, 0 ≤ ρ t) (hρ1 : ∀ t, ρ t ≤ 1) {a b : ℝ}
    (ha : ∀ u, u ≤ a → L u = u) (hb : ∀ u, b ≤ u → L u = u) :
    ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t u, G (t, u + ρ t * (L u - u)) = u) ∧
      ∀ t v, G (t, v) + ρ t * (L (G (t, v)) - G (t, v)) = v := by
  -- the map `(t, u) ↦ (t, u + ρ t * (L u - u))` of the plane
  set Ξ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + ρ p.1 * (L p.2 - p.2)) with hΞdef
  have hΞ : ContDiff ℝ ∞ Ξ := by
    refine contDiff_fst.prodMk ?_
    fun_prop
  have hmono : ∀ t, StrictMono fun u => u + ρ t * (L u - u) := fun t =>
    strictMono_interpolation hL hL' (hρ0 t) (hρ1 t)
  have hbij : Bijective Ξ := by
    constructor
    · rintro ⟨t, u⟩ ⟨t', u'⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h1' : t = t' := h1
      subst h1'
      exact Prod.ext rfl ((hmono t).injective h2)
    · rintro ⟨t, v⟩
      obtain ⟨u, hu⟩ := surjective_interpolation hL ha hb (ρ t) v
      exact ⟨(t, u), Prod.ext rfl hu⟩
  have hstrict : ∀ p, HasStrictFDerivAt Ξ (fderiv ℝ Ξ p) p := fun p =>
    hΞ.hasStrictFDerivAt (by simp)
  -- the differential is injective
  have hinj : ∀ p, Injective (fderiv ℝ Ξ p) := by
    rintro ⟨t, u⟩
    have hD := (hstrict (t, u)).hasFDerivAt
    -- its first component is the first projection
    have h1 : ∀ w, (fderiv ℝ Ξ (t, u) w).1 = w.1 := by
      have hcomp : HasFDerivAt (fun q : ℝ × ℝ => (Ξ q).1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ Ξ (t, u))) (t, u) := hD.fst
      have hfst : HasFDerivAt (fun q : ℝ × ℝ => (Ξ q).1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, u) :=
        hasFDerivAt_fst
      intro w
      exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A w) (hcomp.unique hfst)
    -- its value on the second basis vector
    have h2 : fderiv ℝ Ξ (t, u) (0, 1) = (0, 1 + ρ t * (deriv L u - 1)) := by
      have hγ : HasDerivAt (fun s : ℝ => ((t, s) : ℝ × ℝ)) (0, 1) u :=
        (hasDerivAt_const u t).prodMk (hasDerivAt_id u)
      have hcomp : HasDerivAt (fun s : ℝ => Ξ (t, s)) (fderiv ℝ Ξ (t, u) (0, 1)) u :=
        hD.comp_hasDerivAt u hγ
      have hdirect : HasDerivAt (fun s : ℝ => Ξ (t, s)) (0, 1 + ρ t * (deriv L u - 1)) u :=
        (hasDerivAt_const u t).prodMk (hasDerivAt_interpolation hL (ρ t) u)
      exact hcomp.unique hdirect
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw1 : w.1 = 0 := by
      rw [← h1 w, hw]
      rfl
    have hw' : w = w.2 • ((0, 1) : ℝ × ℝ) := by
      refine Prod.ext ?_ ?_
      · simp [hw1]
      · simp
    rw [hw', map_smul, h2] at hw
    have hw2 : w.2 * (1 + ρ t * (deriv L u - 1)) = 0 := by
      simpa using congrArg Prod.snd hw
    have hpos := interpolation_deriv_pos hL' (hρ0 t) (hρ1 t) u
    have hw20 : w.2 = 0 := by
      rcases mul_eq_zero.1 hw2 with h | h
      · exact h
      · exact absurd h hpos.ne'
    exact Prod.ext hw1 hw20
  -- the differentials, as continuous linear equivalences
  let e : ℝ × ℝ → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun p =>
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ Ξ p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
      (hinj p)).toContinuousLinearEquiv
  have he : ∀ p, ((e p : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ Ξ p := fun p =>
    ContinuousLinearMap.ext fun w => rfl
  have hopen : IsOpenMap Ξ :=
    isOpenMap_of_hasStrictFDerivAt_equiv (f' := e) fun p => by
      rw [he p]
      exact hstrict p
  -- the map is a homeomorphism of the plane, with smooth inverse
  let Φ : ℝ × ℝ ≃ₜ ℝ × ℝ := (Equiv.ofBijective Ξ hbij).toHomeomorphOfContinuousOpen
    hΞ.continuous hopen
  have hΦ : ∀ p, Φ p = Ξ p := fun p => rfl
  have hsymm : ContDiff ℝ ∞ (Φ.symm : ℝ × ℝ → ℝ × ℝ) :=
    Homeomorph.contDiff_symm Φ (f₀' := e) (fun p => by
      rw [he p]
      exact (hstrict p).hasFDerivAt) hΞ
  refine ⟨fun q => (Φ.symm q).2, contDiff_snd.comp hsymm, fun t u => ?_, fun t v => ?_⟩
  · have h : Φ.symm (Φ (t, u)) = (t, u) := Φ.symm_apply_apply (t, u)
    rw [hΦ] at h
    exact congrArg Prod.snd h
  · have h : Φ (Φ.symm (t, v)) = (t, v) := Φ.apply_symm_apply (t, v)
    rw [hΦ] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h1' : (Φ.symm (t, v)).1 = t := h1
    have h2' : (Φ.symm (t, v)).2 + ρ (Φ.symm (t, v)).1 *
        (L (Φ.symm (t, v)).2 - (Φ.symm (t, v)).2) = v := h2
    rw [h1'] at h2'
    exact h2'

end Real
