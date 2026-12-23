/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.Seeley.Sequence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Seeley's extension theorem: the half-space

A map that is smooth on a closed half-space, in the sense that it is smooth within it up to the
boundary, extends to a smooth map on the whole space (Seeley 1964). The extension above the
boundary `t = 0` is the series `∑ c k • h (p, -2 ^ k * t)` of reflected and rescaled copies of
the map, cut off far below the boundary, with coefficients a sequence all of whose moments
against the nodes `-2 ^ k` are `1` (`SeeleyExtension.IsSeeleySeq`): the moments of order `0`
and `1` make the series and its first derivatives fit the map along the boundary, and the
derivative of the series is again such a series, for the partial derivatives of the map and the
shifted sequence, so that the series is smooth by induction on the order.

The theorem is proved with parameters: the map is defined on `P × ℝ`, smooth on `S × (-∞, 0]`
for a closed convex set `S` with nonempty interior of the finite-dimensional space `P`, and the
extension is smooth on `S × ℝ`. This form extends maps across the sides of a rectangle, up to
the corners.

## Main definitions and results

* `SeeleyExtension.seeley`: Seeley's operator.
* `SeeleyExtension.hasFDerivWithinAt_seeley`: its derivative.
* `SeeleyExtension.exists_contDiffOn_extension_halfSpace`: the extension theorem.
-/

open Set Filter
open scoped Topology ContDiff

universe u

namespace SeeleyExtension

section Operator

variable {P V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- Seeley's operator: below `t = 0` the function itself, above it the series of its values at
the reflected points `(p, -2 ^ k * t)` with coefficients `c k`. -/
noncomputable def seeley (c : ℕ → ℝ) (h : P × ℝ → V) (x : P × ℝ) : V :=
  if x.2 ≤ 0 then h x else ∑' k : ℕ, c k • h (x.1, -(2 : ℝ) ^ k * x.2)

/-- Below `t = 0`, and on it, Seeley's operator does not change the function. -/
theorem seeley_of_nonpos (c : ℕ → ℝ) (h : P × ℝ → V) {x : P × ℝ} (hx : x.2 ≤ 0) :
    seeley c h x = h x :=
  if_pos hx

/-- Above `t = 0` Seeley's operator is the series. -/
theorem seeley_of_pos (c : ℕ → ℝ) (h : P × ℝ → V) {x : P × ℝ} (hx : 0 < x.2) :
    seeley c h x = ∑' k : ℕ, c k • h (x.1, -(2 : ℝ) ^ k * x.2) :=
  if_neg (not_le.2 hx)

/-- At a point above `t = 0` Seeley's series, for a function that vanishes below `t = -2`, is a
finite sum: the terms of index `k` with `2 < 2 ^ k * t` vanish. -/
theorem seeley_eq_sum {c : ℕ → ℝ} {S : Set P} {h : P × ℝ → V}
    (h0 : ∀ p ∈ S, ∀ t < -2, h (p, t) = 0) {K : ℕ} {y : P × ℝ} (hy : y.1 ∈ S)
    (hK : 2 < (2 : ℝ) ^ K * y.2) :
    seeley c h y = ∑ k ∈ Finset.range K, c k • h (y.1, -(2 : ℝ) ^ k * y.2) := by
  have hK0 : (0 : ℝ) < 2 ^ K := by positivity
  have hy0 : 0 < y.2 := by
    by_contra hneg
    nlinarith [not_lt.1 hneg]
  rw [seeley_of_pos c h hy0]
  refine tsum_eq_sum fun k hk => ?_
  have hKk : K ≤ k := by simpa using hk
  have hpow : (2 : ℝ) ^ K ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hKk
  rw [h0 _ hy _ (by nlinarith), smul_zero]

end Operator

variable {P V : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

section Continuity

variable [FiniteDimensional ℝ P] [CompleteSpace V]

/-- The series of Seeley's operator, for a continuous function on `S × (-∞, 0]` that vanishes
below `t = -2` and an absolutely summable sequence, is continuous on `S × [0, ∞)`: the series
converges uniformly near every point, the function being bounded on compact sets. -/
theorem continuousOn_tsum_seeley {c : ℕ → ℝ} (hc : Summable fun k : ℕ => |c k|) {S : Set P}
    (hSc : IsClosed S) {h : P × ℝ → V} (hh : ContinuousOn h (S ×ˢ Iic (0 : ℝ)))
    (h0 : ∀ p ∈ S, ∀ t < -2, h (p, t) = 0) :
    ContinuousOn (fun y : P × ℝ => ∑' k : ℕ, c k • h (y.1, -(2 : ℝ) ^ k * y.2))
      (S ×ˢ Ici (0 : ℝ)) := by
  intro x hx
  have hmaps : ∀ k : ℕ, ∀ y ∈ S ×ˢ Ici (0 : ℝ),
      ((y.1, -(2 : ℝ) ^ k * y.2) : P × ℝ) ∈ S ×ˢ Iic (0 : ℝ) := by
    intro k y hy
    refine ⟨hy.1, ?_⟩
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have hy2 : (0 : ℝ) ≤ y.2 := hy.2
    simp only [mem_Iic]
    nlinarith
  have hK : IsCompact ((Metric.closedBall x.1 1 ∩ S) ×ˢ Icc (-2 : ℝ) 0) :=
    ((isCompact_closedBall x.1 1).inter_right hSc).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hh.mono (prod_mono inter_subset_right Icc_subset_Iic_self))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM (x.1, 0) ⟨⟨Metric.mem_closedBall_self zero_le_one, hx.1⟩, by simp⟩)
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => |c k| * M) (hc.mul_right M)
    (fun k => ?_) ?_
  · have hcont : Continuous fun y : P × ℝ => ((y.1, -(2 : ℝ) ^ k * y.2) : P × ℝ) := by fun_prop
    exact (ContinuousWithinAt.comp (g := h) (f := fun y : P × ℝ => (y.1, -(2 : ℝ) ^ k * y.2))
      (hh _ (hmaps k x hx)) hcont.continuousWithinAt (hmaps k)).const_smul (c k)
  · filter_upwards [inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds x one_pos)] with y hy k
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hy1 : y.1 ∈ Metric.closedBall x.1 1 := by
      have := hy.2
      rw [Metric.mem_closedBall] at this ⊢
      exact (le_max_left _ _).trans this
    rcases lt_or_ge (-(2 : ℝ) ^ k * y.2) (-2) with hlt | hge
    · rw [h0 _ hy.1.1 _ hlt, norm_zero]
      exact hM0
    · exact hM _ ⟨⟨hy1, hy.1.1⟩, hge, (hmaps k y hy.1).2⟩

/-- Seeley's operator, for a sequence of sum `1`, maps a continuous function on `S × (-∞, 0]`
that vanishes below `t = -2` to a continuous function on `S × ℝ`. -/
theorem continuousOn_seeley {c : ℕ → ℝ} (hc : Summable fun k : ℕ => |c k|)
    (hc1 : ∑' k : ℕ, c k = 1) {S : Set P} (hSc : IsClosed S) {h : P × ℝ → V}
    (hh : ContinuousOn h (S ×ˢ Iic (0 : ℝ))) (h0 : ∀ p ∈ S, ∀ t < -2, h (p, t) = 0) :
    ContinuousOn (seeley c h) (S ×ˢ (univ : Set ℝ)) := by
  have hu : S ×ˢ (univ : Set ℝ) = S ×ˢ Iic (0 : ℝ) ∪ S ×ˢ Ici (0 : ℝ) := by
    rw [← prod_union, Iic_union_Ici]
  rw [hu]
  refine ContinuousOn.union_of_isClosed (hh.congr fun y hy => seeley_of_nonpos c h hy.2)
    ((continuousOn_tsum_seeley hc hSc hh h0).congr fun y hy => ?_)
    (hSc.prod isClosed_Iic) (hSc.prod isClosed_Ici)
  rcases (show (0 : ℝ) ≤ y.2 from hy.2).eq_or_lt with hy0 | hy0
  · rw [seeley_of_nonpos c h hy0.symm.le]
    simp only [← hy0, mul_zero]
    rw [hc.of_abs.tsum_smul_const, hc1, one_smul]
    rw [hy0]
  · exact seeley_of_pos c h hy0

end Continuity

section Derivative

/-- The linear map `(p, t) ↦ (p, a * t)`. -/
def scaleSnd (a : ℝ) : P × ℝ →L[ℝ] P × ℝ :=
  (ContinuousLinearMap.fst ℝ P ℝ).prod (a • ContinuousLinearMap.snd ℝ P ℝ)

/-- The values of `scaleSnd`. -/
theorem scaleSnd_apply (a : ℝ) (x : P × ℝ) : scaleSnd a x = (x.1, a * x.2) :=
  rfl

/-- For `a = 1` the map `scaleSnd a` is the identity. -/
theorem scaleSnd_one : scaleSnd (P := P) 1 = ContinuousLinearMap.id ℝ (P × ℝ) :=
  ContinuousLinearMap.ext fun x => by simp [scaleSnd_apply]

/-- The map `scaleSnd a` is the projection to the parameters plus `a` times the projection to
the last variable. -/
theorem scaleSnd_eq (a : ℝ) :
    scaleSnd (P := P) a = scaleSnd 0 + a • (scaleSnd 1 - scaleSnd 0) :=
  ContinuousLinearMap.ext fun x => Prod.ext (by simp [scaleSnd_apply]) (by simp [scaleSnd_apply])

/-- The class of the functions Seeley's operator is applied to: smooth on `S × (-∞, 0]` and
zero below `t = -2`. -/
structure IsSeeleyData (S : Set P) (h : P × ℝ → V) : Prop where
  /-- The function is smooth on `S × (-∞, 0]`. -/
  contDiffOn : ContDiffOn ℝ ∞ h (S ×ˢ Iic (0 : ℝ))
  /-- The function vanishes below `t = -2`. -/
  eq_zero : ∀ p ∈ S, ∀ t < -2, h (p, t) = 0

/-- The product of a convex set with nonempty interior and a closed half-line has unique
differentials. -/
theorem uniqueDiffOn_prod_Iic {S : Set P} (hS : Convex ℝ S) (hSi : (interior S).Nonempty) :
    UniqueDiffOn ℝ (S ×ˢ Iic (0 : ℝ)) :=
  (uniqueDiffOn_convex hS hSi).prod (uniqueDiffOn_Iic 0)

/-- A function of the class is differentiable within `S × (-∞, 0]`. -/
theorem IsSeeleyData.hasFDerivWithinAt {S : Set P} {h : P × ℝ → V} (hh : IsSeeleyData S h)
    {x : P × ℝ} (hx : x ∈ S ×ˢ Iic (0 : ℝ)) :
    HasFDerivWithinAt h (fderivWithin ℝ h (S ×ˢ Iic (0 : ℝ)) x) (S ×ˢ Iic (0 : ℝ)) x :=
  (hh.contDiffOn.differentiableOn (by simp) x hx).hasFDerivWithinAt

/-- The derivative of a function of the class within `S × (-∞, 0]`, composed with a fixed linear
map, is a function of the class. -/
theorem IsSeeleyData.fderivWithin_comp {S : Set P} (hS : Convex ℝ S)
    (hSi : (interior S).Nonempty) {h : P × ℝ → V} (hh : IsSeeleyData S h)
    (A : P × ℝ →L[ℝ] P × ℝ) :
    IsSeeleyData S fun y => (fderivWithin ℝ h (S ×ˢ Iic (0 : ℝ)) y).comp A := by
  refine ⟨(hh.contDiffOn.fderivWithin (uniqueDiffOn_prod_Iic hS hSi) (by simp)).clm_comp
    contDiffOn_const, fun p hp t ht => ?_⟩
  have hev : h =ᶠ[𝓝[S ×ˢ Iic (0 : ℝ)] (p, t)] fun _ => (0 : V) := by
    have ho : {y : P × ℝ | y.2 < -2} ∈ 𝓝 ((p, t) : P × ℝ) :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds ht
    filter_upwards [inter_mem_nhdsWithin _ ho] with y hy
    exact hh.eq_zero y.1 hy.1.1 y.2 hy.2
  rw [hev.fderivWithin_eq (hh.eq_zero p hp t ht), fderivWithin_fun_const]
  simp

/-- The derivative of Seeley's operator applied to `h`: the operator applied to the partial
derivative of `h` along the parameters, plus the operator of the shifted sequence
`c k * (-2 ^ k)` applied to the partial derivative of `h` along the last variable. -/
noncomputable def seeleyDeriv (S : Set P) (c : ℕ → ℝ) (h : P × ℝ → V) (x : P × ℝ) :
    P × ℝ →L[ℝ] V :=
  seeley c (fun y => (fderivWithin ℝ h (S ×ˢ Iic (0 : ℝ)) y).comp (scaleSnd 0)) x +
    seeley (fun k => c k * (-(2 : ℝ) ^ k))
      (fun y => (fderivWithin ℝ h (S ×ˢ Iic (0 : ℝ)) y).comp (scaleSnd 1 - scaleSnd 0)) x

/-- Below `t = 0`, and on it, `seeleyDeriv` is the derivative of the function. -/
theorem seeleyDeriv_of_nonpos (S : Set P) (c : ℕ → ℝ) (h : P × ℝ → V) {x : P × ℝ}
    (hx : x.2 ≤ 0) : seeleyDeriv S c h x = fderivWithin ℝ h (S ×ˢ Iic (0 : ℝ)) x := by
  rw [seeleyDeriv, seeley_of_nonpos _ _ hx, seeley_of_nonpos _ _ hx,
    ← ContinuousLinearMap.comp_add, add_sub_cancel, scaleSnd_one, ContinuousLinearMap.comp_id]

/-- Above `t = 0` Seeley's operator is differentiable with derivative `seeleyDeriv`: near the
point the series is a finite sum of compositions of the function with linear maps. -/
theorem hasFDerivWithinAt_seeley_of_pos {c : ℕ → ℝ} {S : Set P} (hS : Convex ℝ S)
    (hSi : (interior S).Nonempty) {h : P × ℝ → V} (hh : IsSeeleyData S h) {x : P × ℝ}
    (hx : x.1 ∈ S) (hx0 : 0 < x.2) :
    HasFDerivWithinAt (seeley c h) (seeleyDeriv S c h x) (S ×ˢ (univ : Set ℝ)) x := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (4 / x.2) one_lt_two
  have hK' : 4 < (2 : ℝ) ^ K * x.2 := by rwa [div_lt_iff₀ hx0] at hK
  set U : Set (P × ℝ) := S ×ˢ (univ : Set ℝ) ∩ {y | x.2 / 2 < y.2} with hU
  have hUK : ∀ y ∈ U, 2 < (2 : ℝ) ^ K * y.2 := by
    intro y hy
    have h1 : x.2 / 2 < y.2 := hy.2
    have h2 : (0 : ℝ) < 2 ^ K := by positivity
    nlinarith
  have hxU : x ∈ U := ⟨⟨hx, mem_univ _⟩, show x.2 / 2 < x.2 by linarith⟩
  have hUmem : U ∈ 𝓝[S ×ˢ (univ : Set ℝ)] x :=
    inter_mem_nhdsWithin _ ((isOpen_lt continuous_const continuous_snd).mem_nhds
      (show x.2 / 2 < x.2 by linarith))
  have hmaps : ∀ k : ℕ, MapsTo (fun y : P × ℝ => scaleSnd (-(2 : ℝ) ^ k) y) U
      (S ×ˢ Iic (0 : ℝ)) := by
    intro k y hy
    have h1 : x.2 / 2 < y.2 := hy.2
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have h3 : 0 < (2 : ℝ) ^ k * y.2 := mul_pos h2 (by linarith)
    exact ⟨hy.1.1, by simp only [scaleSnd_apply, mem_Iic]; linarith⟩
  have hterm : ∀ k ∈ Finset.range K, HasFDerivWithinAt
      (fun y : P × ℝ => c k • h (y.1, -(2 : ℝ) ^ k * y.2))
      (c k • (fderivWithin ℝ h (S ×ˢ Iic (0 : ℝ)) (x.1, -(2 : ℝ) ^ k * x.2)).comp
        (scaleSnd (-(2 : ℝ) ^ k))) U x := fun k _ =>
    ((hh.hasFDerivWithinAt (hmaps k hxU)).comp x
      (scaleSnd (P := P) (-(2 : ℝ) ^ k)).hasFDerivWithinAt (hmaps k)).const_smul (c k)
  have hsum := HasFDerivWithinAt.fun_sum hterm
  have hD : seeleyDeriv S c h x = ∑ k ∈ Finset.range K,
      c k • (fderivWithin ℝ h (S ×ˢ Iic (0 : ℝ)) (x.1, -(2 : ℝ) ^ k * x.2)).comp
        (scaleSnd (-(2 : ℝ) ^ k)) := by
    rw [seeleyDeriv, seeley_eq_sum (hh.fderivWithin_comp hS hSi _).eq_zero hx (hUK x hxU),
      seeley_eq_sum (hh.fderivWithin_comp hS hSi _).eq_zero hx (hUK x hxU),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [scaleSnd_eq (-(2 : ℝ) ^ k), ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_smul, smul_add, mul_smul]
  rw [hD]
  exact (hsum.congr (fun y hy => seeley_eq_sum hh.eq_zero hy.1.1 (hUK y hy))
    (seeley_eq_sum hh.eq_zero hx (hUK x hxU))).mono_of_mem_nhdsWithin hUmem

/-- Below `t = 0`, and on it, Seeley's operator is differentiable within `S × (-∞, 0]` with
derivative `seeleyDeriv`. -/
theorem hasFDerivWithinAt_seeley_of_nonpos {c : ℕ → ℝ} {S : Set P} {h : P × ℝ → V}
    (hh : IsSeeleyData S h) {x : P × ℝ} (hx : x.1 ∈ S) (hx0 : x.2 ≤ 0) :
    HasFDerivWithinAt (seeley c h) (seeleyDeriv S c h x) (S ×ˢ Iic (0 : ℝ)) x := by
  rw [seeleyDeriv_of_nonpos S c h hx0]
  exact (hh.hasFDerivWithinAt ⟨hx, hx0⟩).congr (fun y hy => seeley_of_nonpos c h hy.2)
    (seeley_of_nonpos c h hx0)

variable [FiniteDimensional ℝ P] [CompleteSpace V]

/-- The map `seeleyDeriv` is continuous on `S × ℝ`. -/
theorem continuousOn_seeleyDeriv {c : ℕ → ℝ} (hc : IsSeeleySeq c) {S : Set P}
    (hS : Convex ℝ S) (hSi : (interior S).Nonempty) (hSc : IsClosed S) {h : P × ℝ → V}
    (hh : IsSeeleyData S h) : ContinuousOn (seeleyDeriv S c h) (S ×ˢ (univ : Set ℝ)) := by
  have h1 := hh.fderivWithin_comp hS hSi (scaleSnd 0)
  have h2 := hh.fderivWithin_comp hS hSi (scaleSnd 1 - scaleSnd 0)
  exact (continuousOn_seeley hc.summable_abs hc.tsum_eq_one hSc h1.contDiffOn.continuousOn
    h1.eq_zero).add (continuousOn_seeley hc.shift.summable_abs hc.shift.tsum_eq_one hSc
    h2.contDiffOn.continuousOn h2.eq_zero)

/-- Seeley's operator maps a function of the class to a function that is differentiable within
`S × ℝ` with derivative `seeleyDeriv`. At a point of the boundary `t = 0` the derivative from
above exists because the function is continuous and its derivative above the boundary, which
is `seeleyDeriv`, has a limit: here the moments of order `0` and `1` of the sequence are used. -/
theorem hasFDerivWithinAt_seeley {c : ℕ → ℝ} (hc : IsSeeleySeq c) {S : Set P}
    (hS : Convex ℝ S) (hSi : (interior S).Nonempty) (hSc : IsClosed S) {h : P × ℝ → V}
    (hh : IsSeeleyData S h) {x : P × ℝ} (hx : x.1 ∈ S) :
    HasFDerivWithinAt (seeley c h) (seeleyDeriv S c h x) (S ×ˢ (univ : Set ℝ)) x := by
  rcases lt_trichotomy x.2 0 with hx0 | hx0 | hx0
  · refine (hasFDerivWithinAt_seeley_of_nonpos hh hx hx0.le).mono_of_mem_nhdsWithin ?_
    have ho : {y : P × ℝ | y.2 < 0} ∈ 𝓝 x :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds hx0
    filter_upwards [inter_mem_nhdsWithin (S ×ˢ (univ : Set ℝ)) ho] with y hy
    exact ⟨hy.1.1, (show y.2 < 0 from hy.2).le⟩
  · have hup : HasFDerivWithinAt (seeley c h) (seeleyDeriv S c h x) (S ×ˢ Ici (0 : ℝ)) x := by
      have hcl : closure (interior S ×ˢ Ioi (0 : ℝ)) = S ×ˢ Ici (0 : ℝ) := by
        rw [closure_prod_eq, closure_Ioi,
          hS.closure_interior_eq_closure_of_nonempty_interior hSi, hSc.closure_eq]
      have hsub : interior S ×ˢ Ioi (0 : ℝ) ⊆ S ×ˢ (univ : Set ℝ) :=
        prod_mono interior_subset (subset_univ _)
      have hderiv : ∀ y ∈ interior S ×ˢ Ioi (0 : ℝ),
          HasFDerivAt (seeley c h) (seeleyDeriv S c h y) y := fun y hy =>
        (hasFDerivWithinAt_seeley_of_pos hS hSi hh (interior_subset hy.1) hy.2).hasFDerivAt
          (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hy.1) univ_mem)
      have hcont := continuousOn_seeley hc.summable_abs hc.tsum_eq_one hSc
        hh.contDiffOn.continuousOn hh.eq_zero
      rw [← hcl]
      refine hasFDerivWithinAt_closure_of_tendsto_fderiv
        (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt)
        (hS.interior.prod (convex_Ioi 0)) (isOpen_interior.prod isOpen_Ioi)
        (fun y hy => (hcont y ⟨(hcl ▸ hy : y ∈ S ×ˢ Ici (0 : ℝ)).1, mem_univ _⟩).mono hsub) ?_
      have hD := continuousOn_seeleyDeriv hc hS hSi hSc hh x ⟨hx, mem_univ _⟩
      refine (hD.mono hsub).tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hderiv y hy).fderiv.symm
    have hun := (hasFDerivWithinAt_seeley_of_nonpos (c := c) hh hx hx0.le).union hup
    rwa [← prod_union, Iic_union_Ici] at hun
  · exact hasFDerivWithinAt_seeley_of_pos hS hSi hh hx hx0

end Derivative

section Smooth

variable [FiniteDimensional ℝ P]

/-- Seeley's operator maps the class to functions of class `C^n` on `S × ℝ`, for every `n`: by
induction on `n`, for all target spaces, sequences and functions at once. -/
theorem contDiffOn_seeley_nat {S : Set P} (hS : Convex ℝ S) (hSi : (interior S).Nonempty)
    (hSc : IsClosed S) (n : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {c : ℕ → ℝ}
      {h : P × ℝ → W}, IsSeeleySeq c → IsSeeleyData S h →
      ContDiffOn ℝ n (seeley c h) (S ×ˢ (univ : Set ℝ)) := by
  induction n with
  | zero =>
    intro W _ _ _ c h hc hh
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_seeley hc.summable_abs hc.tsum_eq_one hSc hh.contDiffOn.continuousOn
      hh.eq_zero
  | succ n ih =>
    intro W _ _ _ c h hc hh
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      ((uniqueDiffOn_convex hS hSi).prod uniqueDiffOn_univ)]
    exact ⟨fun hn => absurd hn (by simp), seeleyDeriv S c h,
      (ih hc (hh.fderivWithin_comp hS hSi _)).add (ih hc.shift (hh.fderivWithin_comp hS hSi _)),
      fun x hx => hasFDerivWithinAt_seeley hc hS hSi hSc hh hx.1⟩

variable [CompleteSpace V]

/-- **Seeley's extension theorem**, half-space form with parameters: a smooth map on the product
of a closed convex set with nonempty interior and the half-line `(-∞, 0]` extends to a smooth
map on the product of the set with the line. -/
theorem exists_contDiffOn_extension_halfSpace {S : Set P} (hS : Convex ℝ S)
    (hSi : (interior S).Nonempty) (hSc : IsClosed S) {f : P × ℝ → V}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Iic (0 : ℝ))) :
    ∃ g : P × ℝ → V, ContDiffOn ℝ ∞ g (S ×ˢ univ) ∧ ∀ p ∈ S, ∀ t ≤ 0, g (p, t) = f (p, t) := by
  obtain ⟨c, hc⟩ := exists_isSeeleySeq
  set h : P × ℝ → V := fun x => Real.smoothTransition (x.2 + 2) • f x with hh_def
  have hh : IsSeeleyData S h := by
    refine ⟨?_, fun p hp t ht => ?_⟩
    · have hφ : ContDiff ℝ ∞ fun x : P × ℝ => Real.smoothTransition (x.2 + 2) :=
        Real.smoothTransition.contDiff.comp (contDiff_snd.add contDiff_const)
      exact hφ.contDiffOn.smul hf
    · simp only [hh_def]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  have hmid : ∀ x : P × ℝ, -1 ≤ x.2 → h x = f x := fun x hx => by
    simp only [hh_def]
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  have hsm : ContDiffOn ℝ ∞ (seeley c h) (S ×ˢ (univ : Set ℝ)) :=
    contDiffOn_infty.2 fun n => contDiffOn_seeley_nat hS hSi hSc n hc hh
  refine ⟨fun x => if x.2 ≤ 0 then f x else seeley c h x, ?_, fun p _ t ht => if_pos ht⟩
  refine contDiffOn_of_locally_contDiffOn fun x _ => ?_
  rcases lt_or_ge x.2 0 with hx0 | hx0
  · refine ⟨{y | y.2 < 0}, isOpen_lt continuous_snd continuous_const, hx0, ?_⟩
    exact (hf.mono fun y hy => ⟨hy.1.1, (show y.2 < 0 from hy.2).le⟩).congr fun y hy =>
      if_pos (show y.2 < 0 from hy.2).le
  · refine ⟨{y | -1 < y.2}, isOpen_lt continuous_const continuous_snd,
      show -1 < x.2 by linarith, ?_⟩
    refine (hsm.mono inter_subset_left).congr fun y hy => ?_
    by_cases hy0 : y.2 ≤ 0
    · rw [if_pos hy0, seeley_of_nonpos c h hy0, hmid y hy.2.le]
    · rw [if_neg hy0]

end Smooth

end SeeleyExtension
