/-
Fields along curves from local ones with values in convex cones.
-/
import Canon.Lemmas.DefectTQFT.Manifold.CurveLift
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Fields along curves from local ones

Fields of tangent vectors along a curve over `[0, 1]` with values in given convex cones exist when
they exist near every parameter.

## Main results

* `Manifold.exists_curveField_of_local`
-/

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Fields with values in convex cones along a curve are glued from local ones.** -/
theorem exists_curveField_of_local {T : ℝ → M} (hT : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ T (Icc 0 1))
    {P : ℝ → Set E} (hadd : ∀ s, ∀ v ∈ P s, ∀ w ∈ P s, v + w ∈ P s)
    (hsmul : ∀ s, ∀ a > (0 : ℝ), ∀ v ∈ P s, a • v ∈ P s)
    (hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 s, ∃ ν : ℝ → E,
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t => (⟨T t, ν t⟩ : TangentBundle I M))
        (U ∩ Icc 0 1) ∧
      ∀ t ∈ U ∩ Icc 0 1, ν t ∈ P t) :
    ∃ ν : ℝ → E, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t => (⟨T t, ν t⟩ : TangentBundle I M)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ν t ∈ P t := by
  classical
  choose! U hU ν hν hmem using hloc
  choose! r hr hball using fun s hs => Metric.mem_nhds_iff.1 (hU s hs)
  obtain ⟨F, hFsub, hF, hcover⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_finite_subcover_image
      (b := Icc (0 : ℝ) 1) (c := fun x => Metric.ball x (r x / 2)) (fun x _ => Metric.isOpen_ball)
      fun s hs => mem_iUnion₂.2 ⟨s, hs, Metric.mem_ball_self (half_pos (hr s hs))⟩
  choose ρ hsupp hρ hrange using fun x : ℝ =>
    (Metric.isOpen_ball (x := x) (ε := r x / 2)).exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hpos : ∀ x t, t ∈ Metric.ball x (r x / 2) → 0 < ρ x t := fun x t ht =>
    (hrange x (mem_range_self t)).1.lt_of_ne' (hsupp x ▸ ht : t ∈ support (ρ x))
  have hzero : ∀ x t, t ∉ Metric.ball x (r x / 2) → ρ x t = 0 := fun x t ht =>
    notMem_support.1 (by rw [hsupp x]; exact ht)
  have hsection : ∀ s ∈ Icc (0 : ℝ) 1, ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨T t, 0⟩ : TangentBundle I M)) (Icc 0 1) s := fun s hs =>
    (Bundle.contMDiff_zeroSection (IB := I) ℝ (TangentSpace I : M → Type _)
      (n := ∞)).contMDiffAt.comp_contMDiffWithinAt s (hT s hs)
  have hterm : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : ℝ → E,
      ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun t => (⟨T t, w t⟩ : TangentBundle I M))
        (Icc 0 1) s →
      ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t => (⟨T t, ρ x t • ν x t + w t⟩ : TangentBundle I M)) (Icc 0 1) s := by
    intro x hx s hs w hw
    by_cases hsx : dist s x < r x
    · exact contMDiffWithinAt_vector_smul_add hs (hρ x).contMDiff.contMDiffAt.contMDiffWithinAt
        (((hν x hx).mono (fun t ht => ⟨hball x hx ht.1, ht.2⟩ :
          Metric.ball x (r x) ∩ Icc 0 1 ⊆ U x ∩ Icc 0 1)) s ⟨hsx, hs⟩ |>.mono_of_mem_nhdsWithin
          (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hsx))
            self_mem_nhdsWithin)) hw
    · refine hw.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
            (show s ∉ Metric.closedBall x (r x / 2) from fun h => hsx
              ((Metric.mem_closedBall.1 h).trans_lt (half_lt_self (hr x hx)))))] with t ht
        have : ρ x t = 0 := hzero x t fun h => ht (Metric.ball_subset_closedBall h)
        simp [this]
      · have : ρ x s = 0 := hzero x s fun h => hsx
          ((Metric.mem_ball.1 h).trans (half_lt_self (hr x hx)))
        simp [this]
  have hall : ∀ G : Finset ℝ, (∀ x ∈ G, x ∈ Icc (0 : ℝ) 1) → ∀ s ∈ Icc (0 : ℝ) 1,
      ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t => (⟨T t, (fun t => ∑ x ∈ G, ρ x t • ν x t : ℝ → E) t⟩ : TangentBundle I M))
          (Icc 0 1) s ∧
        ((∀ x ∈ G, ρ x s = 0) ∨ ∑ x ∈ G, ρ x s • ν x s ∈ P s) := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      have key : ∀ t, ∑ x ∈ (∅ : Finset ℝ), ρ x t • ν x t = (0 : E) := fun t => Finset.sum_empty
      exact fun _ s hs => ⟨(hsection s hs).congr_of_eventuallyEq
        (Eventually.of_forall fun t => TotalSpace.ext rfl (heq_of_eq (key t)))
        (TotalSpace.ext rfl (heq_of_eq (key s))), Or.inl (by simp)⟩
    | insert x G hx ih =>
      intro hG s hs
      obtain ⟨h1, h2⟩ := ih (fun y hy => hG y (Finset.mem_insert_of_mem hy)) s hs
      have hxI := hG x (Finset.mem_insert_self x G)
      refine ⟨?_, ?_⟩
      · have key : ∀ t, (∑ y ∈ insert x G, ρ y t • ν y t : E) =
            ρ x t • ν x t + ∑ y ∈ G, ρ y t • ν y t := fun t => Finset.sum_insert hx
        exact (hterm x hxI s hs _ h1).congr_of_eventuallyEq
          (Eventually.of_forall fun t => TotalSpace.ext rfl (heq_of_eq (key t)))
          (TotalSpace.ext rfl (heq_of_eq (key s)))
      rw [Finset.sum_insert hx]
      by_cases hsx : s ∈ Metric.ball x (r x / 2)
      · have hv : ρ x s • ν x s ∈ P s := hsmul s _ (hpos x s hsx) _ (hmem x hxI s
          ⟨hball x hxI (Metric.ball_subset_ball (half_le_self (hr x hxI).le) hsx), hs⟩)
        rcases h2 with h2 | h2
        · right
          rwa [Finset.sum_eq_zero fun y hy => by rw [h2 y hy, zero_smul], add_zero]
        · exact Or.inr (hadd s _ hv _ h2)
      · have h0 := hzero x s hsx
        rcases h2 with h2 | h2
        · exact Or.inl fun y hy => (Finset.mem_insert.1 hy).elim (fun h => h ▸ h0) (h2 y)
        · exact Or.inr (by rwa [h0, zero_smul, zero_add])
  have hG : ∀ x ∈ hF.toFinset, x ∈ Icc (0 : ℝ) 1 := fun x hx => hFsub (hF.mem_toFinset.1 hx)
  refine ⟨fun t => ∑ x ∈ hF.toFinset, ρ x t • ν x t, fun s hs => (hall _ hG s hs).1,
    fun s hs => (hall _ hG s hs).2.resolve_left fun h => ?_⟩
  obtain ⟨x, hx, hsx⟩ := mem_iUnion₂.1 (hcover hs)
  exact (hpos x s hsx).ne' (h x (hF.mem_toFinset.2 hx))

end Manifold

end
