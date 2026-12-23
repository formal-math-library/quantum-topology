/-
Smooth displacements which are contractions in one variable.
-/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Contracting displacements

## Main results

* `Topology.exists_contDiff_inverse_add`: added to the identity, a smooth displacement which is a
  contraction in the last variable has a smooth inverse in that variable.
-/

open Set Filter Function
open scoped NNReal Topology

namespace Topology

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A smooth displacement which is a contraction in the last variable has, added to the identity,
a smooth inverse in that variable. -/
theorem exists_contDiff_inverse_add {δ : P × F → F} (hδ : ContDiff ℝ (⊤ : ℕ∞) δ)
    (hlip : ∀ p, LipschitzWith (1 / 2) fun q => δ (p, q)) :
    ∃ g : P × F → F, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ p r, g (p, r) + δ (p, g (p, r)) = r) ∧
      ∀ p q, g (p, q + δ (p, q)) = q := by
  have hc : ∀ z : P × F, ContractingWith (1 / 2) fun q => z.2 - δ (z.1, q) := fun z =>
    ⟨NNReal.half_lt_self one_ne_zero, LipschitzWith.of_dist_le_mul fun q q' => by
      rw [dist_sub_left]; exact (hlip z.1).dist_le_mul q q'⟩
  let g : P × F → F := fun z => (hc z).fixedPoint
  have hg : ∀ z, g z + δ (z.1, g z) = z.2 := fun z =>
    eq_sub_iff_add_eq.1 ((hc z).fixedPoint_isFixedPt : _ = g z).symm
  have hg' : ∀ p q, g (p, q + δ (p, q)) = q := fun p q =>
    ((hc (p, q + δ (p, q))).fixedPoint_unique (x := q) (by simp [IsFixedPt])).symm
  let G : P × F → P × F := fun z => (z.1, z.2 + δ z)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_fst.prodMk (contDiff_snd.add hδ)
  refine ⟨g, contDiff_iff_contDiffAt.2 fun w => ?_, fun p r => hg (p, r), hg'⟩
  set z : P × F := (w.1, g w)
  have hzw : G z = w := Prod.ext rfl (hg w)
  have hδz := ((hδ.differentiable (by simp)) z).hasFDerivAt
  set D := fderiv ℝ δ z
  have hGz : HasFDerivAt G ((ContinuousLinearMap.fst ℝ P F).prod
      (ContinuousLinearMap.snd ℝ P F + D)) z :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hδz)
  set L := (ContinuousLinearMap.fst ℝ P F).prod (ContinuousLinearMap.snd ℝ P F + D)
  have hslice : HasFDerivAt (fun q => δ (z.1, q)) (D.comp (ContinuousLinearMap.inr ℝ P F)) z.2 :=
    hδz.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have hinj : Injective L.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ : v.1 = 0 ∧ v.2 + D v = 0 := by
      simpa [L, Prod.ext_iff] using hv
    have hv' : v = (0, v.2) := Prod.ext h1 rfl
    have hle : ‖D v‖ ≤ (1 / 2 : ℝ≥0) * ‖v.2‖ := by
      rw [hv']
      refine le_trans (le_of_eq ?_) ((D.comp (ContinuousLinearMap.inr ℝ P F)).le_of_opNorm_le
        (hslice.fderiv ▸ norm_fderiv_le_of_lipschitz ℝ (hlip z.1)) v.2)
      simp
    rw [eq_neg_of_add_eq_zero_right h2, norm_neg] at hle
    have : ‖v.2‖ ≤ 0 := by norm_num at hle; linarith
    exact Prod.ext h1 (norm_le_zero_iff.1 this)
  let A : (P × F) ≃L[ℝ] (P × F) :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
  have hGA : HasFDerivAt G (A : P × F →L[ℝ] P × F) z := by
    convert hGz using 1
    exact ContinuousLinearMap.ext fun v => rfl
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (hG.contDiffAt.localInverse hGA (by simp)) (G z) :=
    hG.contDiffAt.to_localInverse hGA (by simp)
  rw [← hzw]
  refine hcd.snd.congr_of_eventuallyEq ?_
  filter_upwards [(hG.contDiffAt.hasStrictFDerivAt' hGA (by simp)).eventually_right_inverse]
    with u hu
  rw [show g u = g (G (hG.contDiffAt.localInverse hGA (by simp) u)) from congrArg g hu.symm]
  exact hg' _ _

end Topology
