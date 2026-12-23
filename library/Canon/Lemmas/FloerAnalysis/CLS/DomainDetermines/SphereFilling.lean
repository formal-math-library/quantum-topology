/-
Disks with constant boundary in a space without two-dimensional homotopy.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Basic

/-!
# Disks with constant boundary

When every map of a two-sphere into a space is homotopic to a constant, every map of the closed
disk with constant boundary is homotopic to the constant relative to the boundary: the sphere is
the surface of a cylinder, and a null homotopy fills the cylinder.

## Main results

* `FloerAnalysis.DomainDetermines.homotopicRel_const_of_sphere`: the statement.
-/

open Set Metric
open scoped unitInterval

noncomputable section

namespace FloerAnalysis.DomainDetermines

/-- When every map of the sphere is homotopic to a constant, a map of the closed disk with
constant boundary is homotopic to the constant relative to the boundary. -/
theorem homotopicRel_const_of_sphere {Y : Type*} [TopologicalSpace Y]
    (h : ∀ f : C(sphere (0 : ℂ × ℝ) 1, Y), ∃ c, f.Homotopic (ContinuousMap.const _ c))
    (g : C(closedBall (0 : ℂ) 1, Y)) {y : Y}
    (hg : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = y) :
    g.HomotopicRel (ContinuousMap.const _ y) {z | ‖(z : ℂ)‖ = 1} := by
  classical
  have hfst : ∀ p : sphere (0 : ℂ × ℝ) 1, p.1.1 ∈ closedBall (0 : ℂ) 1 := fun p =>
    mem_closedBall_zero_iff.2 ((norm_fst_le p.1).trans (mem_sphere_zero_iff_norm.1 p.2).le)
  -- `g` on the upper face of the cylinder and `y` on the rest
  let fFun : sphere (0 : ℂ × ℝ) 1 → Y := fun p => if p.1.2 = 1 then g ⟨p.1.1, hfst p⟩ else y
  have hf : Continuous fFun := by
    have hA : IsClosed {p : sphere (0 : ℂ × ℝ) 1 | p.1.2 = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have hB : IsClosed {p : sphere (0 : ℂ × ℝ) 1 | ‖p.1.1‖ = 1 ∨ p.1.2 = -1} :=
      (isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_eq (by fun_prop) continuous_const)
    rw [← continuousOn_univ, show (univ : Set (sphere (0 : ℂ × ℝ) 1)) =
      {p | p.1.2 = 1} ∪ {p | ‖p.1.1‖ = 1 ∨ p.1.2 = -1} from
      (eq_univ_of_forall (s := _ ∪ _) fun p => ?_).symm]
    · refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
      · exact (g.continuous.comp (Continuous.subtype_mk (by fun_prop) hfst)).continuousOn.congr
          fun p hp => if_pos hp
      · refine (continuousOn_const (c := y)).congr fun p hp => ?_
        by_cases h1 : p.1.2 = 1
        · rcases hp with hp | hp
          · simp only [fFun, if_pos h1]
            exact hg _ hp
          · linarith
        · exact if_neg h1
    · rcases max_cases ‖p.1.1‖ ‖p.1.2‖ with ⟨e, -⟩ | ⟨e, -⟩
      · exact Or.inr (Or.inl (e.symm.trans (mem_sphere_zero_iff_norm.1 p.2)))
      · have h2 : |p.1.2| = 1 := e.symm.trans (mem_sphere_zero_iff_norm.1 p.2)
        rcases (abs_eq zero_le_one).1 h2 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inr h2)
  obtain ⟨c, ⟨G⟩⟩ := h ⟨fFun, hf⟩
  -- the null homotopy fills the cylinder
  let q : C(I × sphere (0 : ℂ × ℝ) 1, closedBall (0 : ℂ × ℝ) 1) :=
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) • p.2.1, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2.2, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [p.1.2.1, p.1.2.2])⟩, by fun_prop⟩
  have hq : Topology.IsQuotientMap q := by
    refine q.continuous.isClosedMap.isQuotientMap q.continuous fun v => ?_
    by_cases hv : (v : ℂ × ℝ) = 0
    · exact ⟨(1, ⟨(1, 0), by simp⟩), Subtype.ext (by simp [q, hv])⟩
    · have hn : ‖(v : ℂ × ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
      have h0 : 0 < ‖(v : ℂ × ℝ)‖ := norm_pos_iff.2 hv
      exact ⟨(⟨1 - ‖(v : ℂ × ℝ)‖, by linarith, by linarith⟩,
        ⟨‖(v : ℂ × ℝ)‖⁻¹ • (v : ℂ × ℝ), mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])⟩),
        Subtype.ext (by simp [q, smul_smul, h0.ne'])⟩
  have hfac : Function.FactorsThrough G.toContinuousMap q := by
    rintro ⟨s, k⟩ ⟨s', k'⟩ he
    have he' : (1 - (s : ℝ)) • k.1 = (1 - (s' : ℝ)) • k'.1 := congrArg Subtype.val he
    have hs : s = s' := by
      have := congrArg norm he'
      rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 k.2, mem_sphere_zero_iff_norm.1 k'.2,
        Real.norm_of_nonneg (by linarith [s.2.2]), Real.norm_of_nonneg (by linarith [s'.2.2]),
        mul_one, mul_one] at this
      exact Subtype.ext (by linarith)
    subst hs
    rcases eq_or_ne s 1 with rfl | hs
    · exact (G.apply_one k).trans (G.apply_one k').symm
    · have h1 : 1 - (s : ℝ) ≠ 0 := sub_ne_zero.2 fun h => hs (Subtype.ext h.symm)
      rw [Subtype.ext (smul_right_injective (ℂ × ℝ) h1 he') (a1 := k) (a2 := k')]
  let F : C(closedBall (0 : ℂ × ℝ) 1, Y) := hq.lift G.toContinuousMap hfac
  have hF : ∀ k : sphere (0 : ℂ × ℝ) 1, F ⟨k.1, sphere_subset_closedBall k.2⟩ = fFun k := fun k => by
    have h1 := DFunLike.congr_fun (hq.lift_comp G.toContinuousMap hfac) ((0 : I), k)
    refine (Eq.trans (congrArg F (Subtype.ext ?_)) h1).trans (G.apply_zero k)
    simp [q]
  let line : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ × ℝ) 1) :=
    ⟨fun p => ⟨((p.2 : ℂ), 1 - 2 * (p.1 : ℝ)), mem_closedBall_zero_iff.2 (max_le
      (mem_closedBall_zero_iff.1 p.2.2) (by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [p.1.2.1, p.1.2.2]))⟩, by fun_prop⟩
  have hedge : ∀ (r : I) (z : closedBall (0 : ℂ) 1), (r = 0 ∨ r = 1 ∨ ‖(z : ℂ)‖ = 1) →
      F (line (r, z)) = if r = 0 then g z else y := fun r z hr => by
    have hk : ((z : ℂ), 1 - 2 * (r : ℝ)) ∈ sphere (0 : ℂ × ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs]
      rcases hr with rfl | rfl | hz
      · norm_num [mem_closedBall_zero_iff.1 z.2]
      · norm_num [mem_closedBall_zero_iff.1 z.2]
      · rw [hz, max_eq_left]
        rw [abs_le]
        constructor <;> linarith [r.2.1, r.2.2]
    refine (hF ⟨_, hk⟩).trans ?_
    simp only [fFun]
    by_cases h0 : r = 0
    · subst h0
      simp
    · have : ¬1 - 2 * (r : ℝ) = 1 := fun e => h0 (Subtype.ext (by simp only [Icc.coe_zero]; linarith))
      rw [if_neg this, if_neg h0]
  refine ⟨{ toContinuousMap := F.comp line
            map_zero_left := fun z => by simpa using! hedge 0 z (Or.inl rfl)
            map_one_left := fun z => by simpa using! hedge 1 z (Or.inr (Or.inl rfl))
            prop' := fun r z hz => ?_ }⟩
  refine (hedge r z (Or.inr (Or.inr hz))).trans ?_
  split_ifs
  · rfl
  · exact (hg z hz).symm

end FloerAnalysis.DomainDetermines
