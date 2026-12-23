import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Combination

/-!
# Gluing smooth maps given near closed sets

Smooth maps given with finitely many closed sets, each pair equal on one of the sets near the
points of the other, are glued to one smooth map equal to each of them on its set. At such a point
the derivative of the glued map is a convex combination of derivatives of the maps that agree there
on the set, so every convex condition that these satisfy passes to it.

## Main results

* `RibbonSkein.OtherBridge.exists_glue`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

variable {ι : Type*} [Finite ι] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Gluing.** Maps that agree near their closed sets on these sets are glued to one map, whose
derivative on a set is a convex combination of the derivatives of maps equal on it nearby. -/
theorem exists_glue (K : ι → Set E) (hK : ∀ i, IsClosed (K i)) (δ : ι → E → F)
    (hδ : ∀ i, ContDiff ℝ ∞ (δ i))
    (h : ∀ i j, ∀ q ∈ K i, ∀ᶠ p in 𝓝 q, p ∈ K j → δ i p = δ j p) :
    ∃ D : E → F, ContDiff ℝ ∞ D ∧ (∀ i, EqOn D (δ i) (K i)) ∧
      ∀ i, ∀ q ∈ K i, ∀ S : Set (E →L[ℝ] F), Convex ℝ S →
        (∀ j, (∀ᶠ p in 𝓝 q, p ∈ K i → δ j p = δ i p) → fderiv ℝ (δ j) q ∈ S) →
          fderiv ℝ D q ∈ S := by
  classical
  have := Fintype.ofFinite ι
  set O : ι → Set E := fun i => interior {p | ∀ j, p ∈ K j → δ i p = δ j p}
  have hKO : ∀ i, K i ⊆ O i := fun i q hq =>
    mem_interior_iff_mem_nhds.2 (eventually_all.2 fun j => h i j q hq)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    (isClosed_iUnion_of_finite hK) O (fun i => isOpen_interior)
    (iUnion_mono fun i => hKO i)
  have hρs : ∀ j, ContDiff ℝ ∞ (ρ j) := fun j => contMDiff_iff_contDiff.1 (ρ.toFun j).contMDiff
  have heq : ∀ i, ∀ q ∈ K i, ∀ j, q ∈ tsupport (ρ j) →
      ∀ᶠ p in 𝓝 q, p ∈ K i → δ j p = δ i p := fun i q _ j hq =>
    Filter.Eventually.mono (mem_interior_iff_mem_nhds.1 (hρ j hq)) fun p hp => hp i
  refine ⟨fun x => ∑ j, ρ j x • δ j x, ContDiff.sum fun j _ => (hρs j).smul (hδ j),
    fun i q hq => ?_, fun i q hq S hS hj => ?_⟩
  · have hm := ρ.finsum_smul_mem_convex (g := δ) (t := {δ i q}) (mem_iUnion.2 ⟨i, hq⟩)
      (fun j hne => (heq i q hq j (subset_tsupport _ hne)).self_of_nhds hq) (convex_singleton _)
    rwa [finsum_eq_sum_of_fintype] at hm
  have hone : ∑ j, ρ j q = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_iUnion.2 ⟨i, hq⟩)
  have hzero : ∑ j, fderiv ℝ (ρ j) q = 0 := by
    have hmax : IsLocalMax (fun x => ∑ j, ρ j x) q := Eventually.of_forall fun x => by
      simpa only [hone, finsum_eq_sum_of_fintype] using ρ.sum_le_one x
    rw [← fderiv_fun_sum fun j _ => (hρs j).differentiable (by simp) q]
    exact hmax.fderiv_eq_zero
  have hD : fderiv ℝ (fun x => ∑ j, ρ j x • δ j x) q = ∑ j, ρ j q • fderiv ℝ (δ j) q := by
    rw [fderiv_fun_sum (A := fun j x => ρ j x • δ j x) fun j _ =>
      ((hρs j).differentiable (by simp) q).smul ((hδ j).differentiable (by simp) q)]
    calc ∑ j, fderiv ℝ (fun x => ρ j x • δ j x) q
        = ∑ j, (ρ j q • fderiv ℝ (δ j) q + (fderiv ℝ (ρ j) q).smulRight (δ i q)) :=
          Finset.sum_congr rfl fun j _ => by
            rw [fderiv_fun_smul ((hρs j).differentiable (by simp) q)
              ((hδ j).differentiable (by simp) q)]
            refine congrArg (fun L : E →L[ℝ] F => ρ j q • fderiv ℝ (δ j) q + L) ?_
            by_cases hs : q ∈ tsupport (ρ j)
            · rw [(heq i q hq j hs).self_of_nhds hq]
            · rw [fderiv_of_notMem_tsupport ℝ hs]
              ext w
              simp
      _ = _ := by
        rw [Finset.sum_add_distrib]
        refine (congrArg (fun L : E →L[ℝ] F => _ + L) ?_).trans (add_zero _)
        ext w
        simpa [← Finset.sum_smul] using
          congrArg (fun L : E →L[ℝ] ℝ => L w • δ i q) hzero
  rw [hD, ← finsum_eq_sum_of_fintype]
  exact ρ.finsum_smul_mem_convex (g := fun j x => fderiv ℝ (δ j) x) (mem_iUnion.2 ⟨i, hq⟩)
    (fun j hne => hj j (heq i q hq j (subset_tsupport _ hne))) hS

end RibbonSkein.OtherBridge
