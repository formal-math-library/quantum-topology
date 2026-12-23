/-
The integral of some fields at one point of a closed manifold.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.TestFunctional.FieldTuples
import Canon.Lemmas.Manifold.LocalCohomology.BumpForm
import Canon.Lemmas.FieldTheoryResults.BVBFV.WordValue
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral

/-!
# Fields at one point

## Main definitions

* `FieldTheoryResults.BVBFV.TestFunctional.pointOrientation`: the point as an oriented manifold.

## Main results

* `FieldTheoryResults.BVBFV.TestFunctional.exists_value_onePoint_ne_zero`: the integral of some fields at one
  point is not zero.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.TestFunctional

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- The product of a top form with functions that are one. -/
theorem wedgeValue_top_ones {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {D m : ℕ}
    (h : D = m) (δ : V [⋀^Fin D]→L[ℝ] ℝ) (w : Fin m → V) (L : List (HomForm V))
    (hL : ∀ x ∈ L, x = ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1⟩) :
    wedgeValue (⟨D, δ⟩ :: L) w = δ fun j => w (Fin.cast h j) := by
  subst h
  induction L with
  | nil => exact wedgeValue_singleton_apply δ w
  | cons x L ih =>
    rw [List.forall_mem_cons] at hL
    rw [hL.1, wedgeValue_swap, Nat.mul_zero, pow_zero, one_mul, wedgeValue_cons_scalar, ih hL.2]
    exact one_mul _

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {k : ℕ}

/-- The integral of some fields at one point is not zero. -/
theorem exists_value_onePoint_ne_zero [Nonempty N] (oN : Manifold.Orientation (𝓡 n) N)
    (c : Fin (k + 1) → WordKind ι) (hc : ∀ a, (c a).1 = true) : ∃ (q : Fin (k + 1) → ℕ)
      (β : ∀ a, KindForms n N Set.univ ((c a).inDegree (q a))),
      (fieldsAt fun _ : Fin (k + 1) => (0 : Fin 1)).value oN c q β ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty N›
  obtain ⟨θ, -, hθ, -, -, -, -, h⟩ := Manifold.LocalCohomology.exists_integral_ne_zero oN
    finrank_euclideanSpace_fin.symm isOpen_univ (Set.mem_univ x)
    (by rw [(isOpen_extChartAt_target (I := 𝓡 n) x).interior_eq]; exact mem_extChartAt_target x)
  have h1 : Manifold.IsSmoothForm (𝓡 n) fun y : N => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 n) y) (Fin 0) (1 : ℝ) :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff fun _ => 1).2 contMDiff_const
  have hs : ∀ a, ∀ y ∉ (bif (c a).1 then Set.univ else (Set.univ : Set N)ᶜ), False :=
    fun a y hy => hy (by rw [hc]; trivial)
  refine ⟨Fin.cons n fun _ => 0, Fin.cases ⟨θ, hθ, fun y hy => (hs _ y hy).elim⟩
    fun _ => ⟨_, h1, fun y hy => (hs _ y hy).elim⟩, ?_⟩
  rw [ConfigurationTerm.value]
  refine mul_ne_zero (mul_ne_zero one_ne_zero ?_) ?_
  · exact Int.cast_ne_zero.2 (Units.ne_zero _)
  · have key := configurationIntegral_onlyPoint (emptyOrientation n) oN (0 : Fin 1) rfl rfl
      hθ.continuousInCharts
    refine (Eq.trans (congrArg _ (funext fun x => funext fun y => funext fun w =>
      congrArg Complex.ofReal ?_)) key).trans_ne (Complex.ofReal_ne_zero.2 h)
    rw [List.ofFn_succ]
    refine (wedgeValue_cons_scalar _ _ _).trans ((one_mul _).trans
      (wedgeValue_top_ones (by simp [fieldsAt]) _ _ _ fun x hx => ?_))
    obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    rfl

/-- The point as an oriented manifold. -/
def pointOrientation : Manifold.Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0)) :=
  .ofModel _ (Module.finBasis ℝ _).orientation

/-- It is compact. -/
instance : CompactSpace (EuclideanSpace ℝ (Fin 0)) :=
  Subsingleton.compactSpace

end FieldTheoryResults.BVBFV.TestFunctional
