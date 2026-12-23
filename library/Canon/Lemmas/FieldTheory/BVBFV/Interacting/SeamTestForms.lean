/-
Test forms supported in charts, and their products in coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm

/-!
# Test forms

A function with compact support in the target of a chart times a constant form is, read back on
the manifold and extended by zero, a smooth form.  Products of lists with scaled factors scale by
the product of the factors.

## Main results

* `BVBFV.exists_isSmoothForm_chart`: the test forms.
* `BVBFV.wedgeValue_map_smul`: scaled factors.
* `BVBFV.configurationSign_ne_zero`

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Manifold Manifold.LocalCohomology
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- **Test forms**: a smooth function with compact support in the target of a chart times a
constant form is the reading of a smooth form vanishing off the domain of the chart. -/
theorem exists_isSmoothForm_chart {n q : ℕ} {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S] (c : S)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ (extChartAt (𝓡 n) c).target)
    (a : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) :
    ∃ θ : (x : S) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) θ ∧
      (∀ x ∉ (extChartAt (𝓡 n) c).source, θ x = 0) ∧
      ∀ u ∈ (extChartAt (𝓡 n) c).target,
        (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
          θ ((extChartAt (𝓡 n) c).symm u)).compContinuousLinearMap
            (tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm u)
              ((extChartAt (𝓡 n) c).symm u)) = φ u • a := by
  classical
  set e := extChartAt (𝓡 n) c
  set θ : (x : S) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ := fun x =>
    if x ∈ e.source then chartForm (𝓡 n) c (fun z => φ z • a) x else 0
  have hK : IsCompact (e.symm '' tsupport φ) :=
    hc.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hsub)
  have h0 : ∀ x ∉ e.symm '' tsupport φ, θ x = 0 := fun x hx => by
    show (if x ∈ e.source then chartForm (𝓡 n) c (fun z => φ z • a) x else 0) = 0
    split_ifs with hs
    · have hφx : φ (e x) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx ⟨_, h, e.left_inv hs⟩
      refine ContinuousAlternatingMap.ext fun v => ?_
      show φ (e x) • a _ = 0
      rw [hφx, zero_smul]
    · rfl
  refine ⟨θ, isSmoothForm_of_forall_contDiffWithinAt fun x => ?_, fun x hx => if_neg hx, ?_⟩
  · by_cases hx : x ∈ e.source
    · have heq := formInChart_eventuallyEq_of_eventuallyEq (η := θ)
        (η' := chartForm (𝓡 n) c fun z => φ z • a) x (mem_extChartAt_target x) (by
          rw [extChartAt_to_inv]
          exact eventually_of_mem ((isOpen_extChartAt_source c).mem_nhds hx) fun y hy => if_pos hy)
      refine ContDiffWithinAt.congr_of_eventuallyEq (contDiffWithinAt_chartForm hx ?_) heq
        (heq.self_of_nhdsWithin (mem_range_self _))
      exact (hφ.smul contDiff_const).contDiffWithinAt
    · have hxK : x ∉ e.symm '' tsupport φ := fun h => hx (by
        obtain ⟨z, hz, rfl⟩ := h
        exact e.map_target (hsub hz))
      have heq := formInChart_eventuallyEq_of_eventuallyEq (η := θ)
        (η' := (0 : (x : S) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ)) x (mem_extChartAt_target x)
        (by
          rw [extChartAt_to_inv]
          exact eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) h0)
      refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq
        (heq.self_of_nhdsWithin (mem_range_self _))
      rw [formInChart_zero]
      exact contDiffWithinAt_const
  · intro u hu
    set x := e.symm u
    have hx : x ∈ e.source := e.map_target hu
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [show θ x = chartForm (𝓡 n) c (fun z => φ z • a) x from if_pos hx]
    show φ (e x) • a _ = φ u • a v
    rw [e.right_inv hu]
    refine congrArg (φ u • ·) (congrArg a (funext fun i => ?_))
    show tangentCoordChange (𝓡 n) x c x (tangentCoordChange (𝓡 n) c x x (v i)) = v i
    rw [tangentCoordChange_comp (I := 𝓡 n) ⟨⟨hx, mem_extChartAt_source (I := 𝓡 n) _⟩, hx⟩,
      tangentCoordChange_self (I := 𝓡 n) hx]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Scaled factors scale the product by the product of the scalars. -/
theorem wedgeValue_map_smul {ι : Type*} (L : List ι) {d : ι → ℕ} (s : ι → ℝ)
    (a : ∀ i, V [⋀^Fin (d i)]→L[ℝ] ℝ) (tail : List (HomForm V)) {N : ℕ} (w : Fin N → V) :
    wedgeValue (L.map (fun i => (⟨d i, s i • a i⟩ : HomForm V)) ++ tail) w =
      (L.map s).prod * wedgeValue (L.map (fun i => (⟨d i, a i⟩ : HomForm V)) ++ tail) w := by
  induction L generalizing N with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.cons_append, List.prod_cons]
    have h := wedgeValue_smul [] (L.map (fun i => (⟨d i, s i • a i⟩ : HomForm V)) ++ tail) (s i)
      (a i) w
    simp only [List.nil_append] at h
    rw [h, wedgeValue_cons_congr _ ?_ (fun M v => ih v) w, mul_assoc]
    simp [degreeSum_append, degreeSum_map_mk]

variable {n k m : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The sign of a coordinate frame is not zero. -/
theorem configurationSign_ne_zero (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) (c x : Fin k → M) (e y : Fin m → N) :
    configurationSign oM oN c x e y ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => ?_)
    (Finset.prod_ne_zero_iff.2 fun v _ => ?_) <;>
  · unfold Manifold.frameSign
    split_ifs <;> norm_num

end BVBFV
