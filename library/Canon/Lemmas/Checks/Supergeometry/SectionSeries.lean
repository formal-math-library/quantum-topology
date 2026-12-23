/-
Convergence of series of sections of a family over a supermanifold.
-/
import Canon.Supergeometry.ModuleSheaf
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Series of sections of a family over a supermanifold

In a family of topological vector spaces over a supermanifold a bounded sequence of sections can be
summed with absolutely summable coefficients, and the sum is unique.  Sums of sections can be
computed on the members of an open cover, and so can the product with a function.  A bilinear map
of families carries two odd sections to an even one.

## Main results

* `Checks.SectionSeries.existsUnique_hasSum`: sums of bounded sequences.
* `Checks.SectionSeries.hasSum_iff_restrict`: sums on the members of a cover.
-/

open TopologicalSpace Set

universe u

namespace Checks.SectionSeries

open Supermanifold ModuleSheaf

variable {S : Supermanifold.{u}} {V V' W : ModuleSheaf S} {U : Opens S.space}

/-- **A bounded sequence of sections can be summed** with absolutely summable coefficients, and the
sum is unique. -/
theorem existsUnique_hasSum {x : ℕ → V.sections U} (hx : Bornology.IsVonNBounded ℝ (range x))
    {c : ℕ → ℝ} (hc : Summable fun n => |c n|) : ∃! y, HasSum (fun n => c n • x n) y := by
  have hp := with_gaugeSeminormFamily (𝕜 := ℝ) (E := V.sections U)
  have hs : Summable fun n => c n • x n := by
    refine summable_iff_vanishing.2 fun e he => ?_
    obtain ⟨⟨I, r⟩, hr, hI⟩ := hp.hasBasis_zero_ball.mem_iff.1 he
    obtain ⟨C, hC, hCx⟩ := hp.isVonNBounded_iff_finset_seminorm_bounded.1 hx I
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 (hc.mul_right C) r hr
    refine ⟨s, fun t ht => hI ?_⟩
    rw [Seminorm.mem_ball_zero]
    let q : Seminorm ℝ (V.sections U) := I.sup (gaugeSeminormFamily ℝ (V.sections U))
    calc q (∑ n ∈ t, c n • x n)
        ≤ ∑ n ∈ t, q (c n • x n) :=
          Finset.le_sum_of_subadditive _ (map_zero q).le (map_add_le_add q) _ _
      _ ≤ ∑ n ∈ t, |c n| * C := Finset.sum_le_sum fun n _ => by
        rw [map_smul_eq_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hCx _ (mem_range_self n)).le (abs_nonneg _)
      _ ≤ ‖∑ n ∈ t, |c n| * C‖ := le_abs_self _
      _ < r := hs t ht
  exact ⟨_, hs.hasSum, fun y hy => hy.unique hs.hasSum⟩

/-- **Sums of sections are local**: a family of sections over a union has a given sum if and only
if this is so over each member of the cover. -/
theorem hasSum_iff_restrict {ι : Type u} {O : ι → Opens S.space} {α : Type*}
    {f : α → V.sections (iSup O)} {y : V.sections (iSup O)} :
    HasSum f y ↔ ∀ i, HasSum (fun a => V.restrict (le_iSup O i) (f a))
      (V.restrict (le_iSup O i) y) := by
  simp only [HasSum, (V.isInducing_restrict O).tendsto_nhds_iff, tendsto_pi_nhds, map_sum,
    Function.comp_def]

/-- **The product with a function is local**: it depends over a smaller open set on the values of
the function there. -/
theorem restrict_smul_congr {U' : Opens S.space} (h : U ≤ U') {a b : S.functions U'}
    (hab : S.restrict h a = S.restrict h b) (x : V.sections U') :
    V.restrict h (a • x) = V.restrict h (b • x) := by
  rw [V.restrict_smul, hab, V.restrict_smul]

/-- A bilinear map of families carries two odd sections to an even one. -/
theorem parity_app_of_odd (m : Bilinear V V' W) {x : V.sections U} {y : V'.sections U}
    (hx : V.parity U x = -x) (hy : V'.parity U y = -y) :
    W.parity U (m.app U x y) = m.app U x y := by
  rw [m.app_parity, hx, hy, map_neg, map_neg, LinearMap.neg_apply, neg_neg]

end Checks.SectionSeries
