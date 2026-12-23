import Canon.Lemmas.Checks.SmoothTriangulation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Functions that are smooth over a cube extend near every point

## Main results

* `Checks.exists_contDiff_extension_cube`
-/

open Set Filter Topology
open scoped ContDiff

namespace Checks

/-- Near a point a function that is smooth on the points over a cube agrees there with a smooth
function on the whole space. -/
theorem exists_contDiff_extension_cube {E V ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : E × (ι → ℝ) → V} {O : Set (E × (ι → ℝ))} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f (O ∩ {z | ∀ i, z.2 i ∈ Icc 0 1})) {z : E × (ι → ℝ)} (hz : z ∈ O) :
    ∃ g : E × (ι → ℝ) → V, ContDiff ℝ ∞ g ∧ ∀ᶠ w in 𝓝 z, (∀ i, w.2 i ∈ Icc 0 1) → g w = f w := by
  classical
  by_cases hzC : ∀ i, z.2 i ∈ Icc (0 : ℝ) 1
  swap
  · have hC : IsClosed {w : E × (ι → ℝ) | ∀ i, w.2 i ∈ Icc (0 : ℝ) 1} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)
    refine ⟨0, contDiff_const, ?_⟩
    filter_upwards [hC.isOpen_compl.mem_nhds hzC] with w hw h using absurd h hw
  -- a neighbourhood that meets only the faces through the point
  let N : Set (E × (ι → ℝ)) :=
    O ∩ ⋂ i, {w | (z.2 i = 0 ∨ 0 < w.2 i) ∧ (z.2 i = 1 ∨ w.2 i < 1)}
  have hN : IsOpen N := by
    refine hO.inter (isOpen_iInter_of_finite fun i => ?_)
    have hc : Continuous fun w : E × (ι → ℝ) => w.2 i := by fun_prop
    exact (isOpen_const.union (isOpen_lt continuous_const hc)).inter
      (isOpen_const.union (isOpen_lt hc continuous_const))
  have hzN : z ∈ N := ⟨hz, mem_iInter.2 fun i =>
    ⟨(eq_or_lt_of_le (hzC i).1).imp_left Eq.symm, eq_or_lt_of_le (hzC i).2⟩⟩
  obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hN.mem_nhds hzN)
  let b : ContDiffBump z := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  -- coordinates that are not negative over the cube
  let e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E)
    (F := Fin (Module.finrank ℝ E) → ℝ) (by simp)
  let κ := Fin (Module.finrank ℝ E) ⊕ ι
  let A : E × (ι → ℝ) → κ → ℝ := fun w =>
    Sum.elim (e w.1) fun i => if z.2 i = 1 then 1 - w.2 i else w.2 i
  let A' : (κ → ℝ) → E × (ι → ℝ) := fun c =>
    (e.symm fun k => c (.inl k), fun i => if z.2 i = 1 then 1 - c (.inr i) else c (.inr i))
  have hA : ContDiff ℝ ∞ A := contDiff_pi.2 fun k => by
    rcases k with k | i
    · exact (contDiff_apply ℝ ℝ k).comp (e.contDiff.comp contDiff_fst)
    · simp only [A, Sum.elim_inr]
      split_ifs <;> fun_prop
  have hA' : ContDiff ℝ ∞ A' := by
    refine (e.symm.contDiff.comp (contDiff_pi.2 fun k => contDiff_apply ℝ ℝ _)).prodMk
      (contDiff_pi.2 fun i => ?_)
    split_ifs <;> fun_prop
  have hAA' : ∀ w, A' (A w) = w := fun w => by
    refine Prod.ext (e.symm_apply_apply w.1) (funext fun i => ?_)
    simp only [A, A', Sum.elim_inr]
    split_ifs
    exacts [sub_sub_cancel 1 _, rfl]
  let B : Finset κ := Finset.univ.filter fun k => ∃ i, k = .inr i ∧ (z.2 i = 0 ∨ z.2 i = 1)
  have hB : ∀ c : κ → ℝ, (∀ k ∈ B, 0 ≤ c k) → A' c ∈ N → ∀ i, (A' c).2 i ∈ Icc (0 : ℝ) 1 :=
    fun c hc hcN i => by
      have hi := mem_iInter.1 hcN.2 i
      have hci : z.2 i = 0 ∨ z.2 i = 1 → 0 ≤ c (.inr i) := fun h =>
        hc _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, rfl, h⟩)
      by_cases h1 : z.2 i = 1
      · have h2 : (A' c).2 i = 1 - c (.inr i) := if_pos h1
        exact ⟨(hi.1.resolve_left (by rw [h1]; exact one_ne_zero)).le,
          h2.trans_le (by linarith [hci (.inr h1)])⟩
      · have h2 : (A' c).2 i = c (.inr i) := if_neg h1
        refine ⟨?_, (hi.2.resolve_left h1).le⟩
        rcases hi.1 with h0 | h0
        exacts [(hci (.inl h0)).trans_eq h2.symm, h0.le]
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_extension_orthant B (fun c => b (A' c) • f (A' c)) <| by
    refine contDiffOn_of_locally_contDiffOn fun c hc => ?_
    by_cases hcN : A' c ∈ N
    · refine ⟨A' ⁻¹' N, hN.preimage hA'.continuous, hcN, ?_⟩
      exact (b.contDiff.comp hA').contDiffOn.smul (hf.comp hA'.contDiffOn fun d hd =>
        ⟨hd.2.1, hB d hd.1 hd.2⟩)
    · refine ⟨A' ⁻¹' (Metric.closedBall z r)ᶜ,
        Metric.isClosed_closedBall.isOpen_compl.preimage hA'.continuous, fun h => hcN (hrN h),
        (contDiffOn_const (c := (0 : V))).congr fun d hd => ?_⟩
      rw [b.zero_of_le_dist (not_le.1 fun h => hd.2 h).le, zero_smul]
  refine ⟨g ∘ A, hg.comp hA, ?_⟩
  filter_upwards [b.eventuallyEq_one] with w hw hwC
  refine (hgf (A w) fun k hk => ?_).trans ?_
  · obtain ⟨-, i, rfl, -⟩ := Finset.mem_filter.1 hk
    simp only [A, Sum.elim_inr]
    split_ifs
    exacts [sub_nonneg.2 (hwC i).2, (hwC i).1]
  · rw [hAA', hw]
    exact one_smul ℝ _

end Checks
