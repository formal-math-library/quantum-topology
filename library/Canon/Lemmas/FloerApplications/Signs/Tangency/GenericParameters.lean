/-
Parameters for which an affine system of equations has no solution.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Generic parameters of an affine family of equations

Let `L x a = b x` be equations in a parameter `a`, affine in `a` and depending on `x` in an open
set of a space of smaller dimension than the number of equations, with `L x` onto at every `x`.
The parameters for which some `x` solves them form a set of Hausdorff dimension less than that of
the parameter space: near `x₀` they are the values of a `C¹` map of `x` and of the kernel of
`L x₀`.  So countably many such conditions leave a dense set of parameters.

## Main results

* `FarFloer.Signs.dimH_setOf_exists_apply_eq_le`: the dimension of the bad parameters.
* `FarFloer.Signs.dense_iInter_compl`: countably many such sets leave a dense set.
-/

open Set Filter Module
open scoped ENNReal Topology

namespace FarFloer.Signs

variable {E P C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

/-- **The bad parameters of an affine family of equations.**  If there are more equations than
variables, their dimension is less than that of the parameters. -/
theorem dimH_setOf_exists_apply_eq_le {U : Set E} (hU : IsOpen U) {L : E → P →L[ℝ] C} {b : E → C}
    (hL : ContDiffOn ℝ 1 L U) (hb : ContDiffOn ℝ 1 b U) (hsurj : ∀ x ∈ U, Function.Surjective (L x))
    (hdim : finrank ℝ E < finrank ℝ C) :
    dimH {a : P | ∃ x ∈ U, L x a = b x} ≤ ((finrank ℝ P - 1 : ℕ) : ℝ≥0∞) := by
  choose! R hR using fun x hx => ContinuousLinearMap.exists_rightInverse_of_surjective (L x)
    (LinearMap.range_eq_top.2 (hsurj x hx))
  let V : E → Set E := fun x₀ => U ∩ {x | IsUnit ((L x).comp (R x₀))}
  have hVo : ∀ x₀, IsOpen (V x₀) := fun x₀ =>
    (((ContinuousLinearMap.compL ℝ C P C).flip (R x₀)).continuous.comp_continuousOn
      hL.continuousOn).isOpen_inter_preimage hU Units.isOpen
  have hVmem : ∀ x₀ ∈ U, x₀ ∈ V x₀ := fun x₀ hx₀ => ⟨hx₀, by
    show IsUnit ((L x₀).comp (R x₀))
    rw [hR x₀ hx₀]
    exact isUnit_one⟩
  obtain ⟨t, htU, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := V) (s := U) fun x₀ hx₀ => mem_nhdsWithin_of_mem_nhds ((hVo x₀).mem_nhds (hVmem x₀ hx₀))
  -- near `x₀` the solutions are read from `x` and the kernel of `L x₀`
  let F : ∀ x₀ : E, E × LinearMap.ker (L x₀).toLinearMap → P := fun x₀ w =>
    R x₀ (Ring.inverse ((L w.1).comp (R x₀)) (b w.1 - L w.1 w.2)) + w.2
  have himg : {a : P | ∃ x ∈ U, L x a = b x} ⊆ ⋃ x₀ ∈ t, F x₀ '' (V x₀ ×ˢ univ) := by
    rintro a ⟨x, hx, ha⟩
    obtain ⟨x₀, hx₀, hxV⟩ := mem_iUnion₂.1 (hcov hx)
    have hk : a - R x₀ (L x₀ a) ∈ LinearMap.ker (L x₀).toLinearMap := by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
      exact (DFunLike.congr_fun (hR x₀ (htU hx₀)) (L x₀ a)).symm
    refine mem_iUnion₂.2 ⟨x₀, hx₀, (x, ⟨_, hk⟩), ⟨hxV, mem_univ _⟩, ?_⟩
    have h := DFunLike.congr_fun
      (Ring.inverse_mul_cancel ((L x).comp (R x₀)) hxV.2) (L x₀ a)
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      one_apply_eq_self] at h
    simp only [F, map_sub, ha, sub_sub_cancel]
    rw [h]
    abel
  refine (dimH_mono himg).trans ?_
  rw [dimH_bUnion htc]
  refine iSup₂_le fun x₀ hx₀ => ?_
  have hF : ∀ w ∈ V x₀ ×ˢ (univ : Set (LinearMap.ker (L x₀).toLinearMap)),
      ContDiffAt ℝ 1 (F x₀) w := by
    rintro w ⟨⟨hwU, u, hu⟩, -⟩
    have hL' : ContDiffAt ℝ 1 (fun z : E × LinearMap.ker (L x₀).toLinearMap => L z.1) w :=
      (hL.contDiffAt (hU.mem_nhds hwU)).comp w contDiffAt_fst
    have hb' : ContDiffAt ℝ 1 (fun z : E × LinearMap.ker (L x₀).toLinearMap => b z.1) w :=
      (hb.contDiffAt (hU.mem_nhds hwU)).comp w contDiffAt_fst
    have hk : ContDiffAt ℝ 1 (fun z : E × LinearMap.ker (L x₀).toLinearMap => (z.2 : P)) w :=
      ((LinearMap.ker (L x₀).toLinearMap).subtypeL.contDiff.comp contDiff_snd).contDiffAt
    have hi : ContDiffAt ℝ 1 (fun z : E × LinearMap.ker (L x₀).toLinearMap =>
        Ring.inverse ((L z.1).comp (R x₀))) w := by
      have hg : ContDiffAt ℝ 1 Ring.inverse ((L w.1).comp (R x₀)) := hu ▸ u.contDiffAt_ringInverse
      exact hg.comp w (hL'.clm_comp contDiffAt_const)
    exact ((R x₀).contDiff.contDiffAt.comp w (hi.clm_apply (hb'.sub (hL'.clm_apply hk)))).add hk
  refine (dimH_image_le_of_locally_lipschitzOn fun w hw => ?_).trans
    ((dimH_mono (subset_univ _)).trans ?_)
  · obtain ⟨c, u, hu, hlip⟩ := (hF w hw).exists_lipschitzOnWith
    exact ⟨c, u, mem_nhdsWithin_of_mem_nhds hu, hlip⟩
  · rw [Real.dimH_univ_eq_finrank]
    refine Nat.cast_le.2 ?_
    have h := LinearMap.finrank_range_add_finrank_ker (L x₀).toLinearMap
    rw [LinearMap.range_eq_top.2 (hsurj x₀ (htU hx₀)), finrank_top] at h
    rw [finrank_prod]
    omega

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ C] in
/-- Countably many sets of dimension less than that of the space leave a dense set. -/
theorem dense_iInter_compl [Nontrivial P] {ι : Sort*} [Countable ι] {B : ι → Set P}
    (hB : ∀ i, dimH (B i) ≤ ((finrank ℝ P - 1 : ℕ) : ℝ≥0∞)) : Dense (⋂ i, (B i)ᶜ) := by
  rw [← compl_iUnion]
  refine dense_compl_of_dimH_lt_finrank ?_
  rw [dimH_iUnion]
  exact (iSup_le hB).trans_lt (Nat.cast_lt.2 (Nat.sub_lt finrank_pos one_pos))

end FarFloer.Signs
