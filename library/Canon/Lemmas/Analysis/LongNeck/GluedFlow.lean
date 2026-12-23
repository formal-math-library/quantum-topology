/-
The spectral flow of a glued family of operators.
-/
import Canon.Lemmas.Analysis.LongNeck.GluedWindow
import Canon.Lemmas.SpectralFlow.SpectralGap.Flow
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The flow of a glued family

A family of self-adjoint operators with discrete spectrum in a gap along a segment is compared
with families on the pieces of a long neck.  Along a partition each piece has windows about zero whose ends stay off
the spectrum, and windows from a small negative level at the nodes.  For small errors the flow of
the glued family is the sum over the pieces of the changes of their windows, so the parities
multiply.  The parity relative to another base differs by a factor which does not depend on the
end point.

## Main definitions and results

* `LongNeck.pieceFlow`: the changes of the windows of one piece.
* `LongNeck.segmentFlow_glued`: the flows add.
* `LongNeck.negOnePow_segmentFlow_glued`: the parities multiply.
* `LongNeck.negOnePow_segmentFlow_glued_base`: another base point.
-/

open Module Set AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace LongNeck

open SpectralFlow (GapResolvent)

/-- The changes of the windows `W₀ m` at the left and `W₁ m` at the right node of the steps. -/
def pieceFlow {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (n : ℕ) (W₀ W₁ : ℕ → Submodule ℝ Z) : ℤ :=
  ∑ m ∈ Finset.range n, ((finrank ℝ (W₁ m) : ℤ) - finrank ℝ (W₀ m))

variable {X 𝓗 Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j : X →L[ℝ] 𝓗} {S : Y → X →L[ℝ] 𝓗} {C : Set Y}
  {ι : Type*} [Fintype ι] {Z M : ι → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module ℝ (Z i)]
  [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℝ (M i)]
  {k : ∀ i, Z i →ₗ[ℝ] M i} {t : ℝ → ∀ i, Z i →ₗ[ℝ] M i}
  {glue : ∀ i, Z i →ₗ[ℝ] X} {cut : ∀ i, X →ₗ[ℝ] Z i} {neck : X →ₗ[ℝ] X}
  {x y : Y} {n : ℕ} {u a : ℕ → ℝ} {δ η ε g : ℝ}
  {W₀ W₁ : ℕ → ∀ i, Submodule ℝ (Z i)}
  (hC : Convex ℝ C) (hS : ContinuousOn S C)
  (hcr : ∀ p ∈ C, GapResolvent j (S p) g) (hx : x ∈ C) (hy : y ∈ C)
  (hδ : 0 < δ) (hδg : δ < g) (hag : ∀ m < n, a m < g) (hu0 : u 0 = 0) (hun : u n = 1) (hmono : ∀ m < n, u m ≤ u (m + 1))
  (ha : ∀ m < n, 0 < a m)
  (hpiece : ∀ m < n, ∀ s ∈ Icc (u m) (u (m + 1)), ∃ W : ∀ i, Submodule ℝ (Z i),
    IsGluedWindow j (S (lineMap x y s)) k (t s) glue cut neck 0 (a m) η ε W)
  (hleft : ∀ m < n, IsGluedWindow j (S (lineMap x y (u m))) k (t (u m)) glue cut neck
    ((a m - δ) / 2) ((a m + δ) / 2) η ε (W₀ m))
  (hright : ∀ m < n, IsGluedWindow j (S (lineMap x y (u (m + 1)))) k (t (u (m + 1))) glue cut neck
    ((a m - δ) / 2) ((a m + δ) / 2) η ε (W₁ m))
  (hfst : IsGluedWindow j (S x) k (t 0) glue cut neck 0 δ η ε fun _ => ⊥)
  (hlast : IsGluedWindow j (S y) k (t 1) glue cut neck 0 δ η ε fun _ => ⊥)

include hC hS hcr hx hy hδ hδg hag hu0 hun hmono ha hpiece hleft hright hfst hlast in
/-- **The flow of a glued family** is the sum of those of the pieces. -/
theorem segmentFlow_glued :
    SpectralFlow.segmentFlow j S x y =
      ∑ i, pieceFlow n (fun m => W₀ m i) fun m => W₁ m i := by
  have hle : ∀ l ≤ n, ∀ i ≤ l, u i ≤ u l := by
    intro l
    induction l with
    | zero =>
      intro _ i hi
      rw [Nat.le_zero.1 hi]
    | succ l ih =>
      intro hl i hi
      rcases Nat.lt_or_eq_of_le hi with h | h
      · exact (ih (Nat.le_of_succ_le hl) i (Nat.le_of_lt_succ h)).trans (hmono l hl)
      · rw [h]
  have hu : ∀ i ≤ n, u i ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨hu0 ▸ hle i hi 0 i.zero_le, hun ▸ hle n le_rfl i hi⟩
  have hcrl : ∀ i ≤ n, GapResolvent j (S (lineMap x y (u i))) g := fun i hi =>
    hcr _ (hC.lineMap_mem hx hy (hu i hi))
  have hend : ∀ {z : Y} {tz : ∀ i, Z i →ₗ[ℝ] M i}, GapResolvent j (S z) g →
      IsGluedWindow j (S z) k tz glue cut neck 0 δ η ε (fun _ => ⊥) →
      SpectralFlow.eigenCount (SpectralFlow.CompactResolvent.toPMap j (S z)) (Ico (-δ) 0) = 0 := by
    intro z tz hz h
    have h0 := h.eigenCount_eq hz (by simpa using hδg)
    rw [zero_sub, zero_add] at h0
    simp only [finrank_bot, Finset.sum_const_zero] at h0
    have := hz.finiteDimensional_spectralSubspace (x := -δ) (y := δ) (by linarith) hδg
    exact Nat.eq_zero_of_le_zero (h0 ▸ Submodule.finrank_mono
      (SpectralFlow.spectralSubspace_mono _ fun μ hμ => ⟨hμ.1, by linarith [hμ.2]⟩))
  rw [SpectralFlow.GapResolvent.segmentFlow_eq_sum_eigenCount hC hS hcr hx hy hδ.le hδg hu0 hun
    hmono ha hag (fun m hm s hs => ?_) ((hend (hcr y hy) hlast).trans (hend (hcr x hx) hfst).symm)]
  · simp only [pieceFlow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have hwin : Icc ((a m - δ) / 2 - (a m + δ) / 2) ((a m - δ) / 2 + (a m + δ) / 2) =
        Icc (-δ) (a m) := by
      congr 1 <;> ring
    have hgw : |(a m - δ) / 2| + (a m + δ) / 2 < g := by
      rcases abs_cases ((a m - δ) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [hag m hm']
    have h1 := (hright m hm').eigenCount_eq (hcrl (m + 1) hm') hgw
    have h0 := (hleft m hm').eigenCount_eq (hcrl m hm'.le) hgw
    rw [hwin] at h0 h1
    rw [h0, h1, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_sum]
  · obtain ⟨W, hW⟩ := hpiece m hm s hs
    have h := hW.injective_sub_smul (hcr _ (hC.lineMap_mem hx hy
      (Icc_subset_Icc (hu m hm.le).1 (hu (m + 1) hm).2 hs))) (by simpa using hag m hm)
    rw [zero_sub, zero_add] at h
    exact ⟨h.2, h.1⟩

/-- The sign of a sum is the product of the signs. -/
theorem negOnePow_sum (f : ι → ℤ) : (∑ i, f i).negOnePow = ∏ i, (f i).negOnePow := by
  classical
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Int.negOnePow_add, ih]

include hC hS hcr hx hy hδ hδg hag hu0 hun hmono ha hpiece hleft hright hfst hlast in
/-- **The parities of a glued family multiply.** -/
theorem negOnePow_segmentFlow_glued :
    (SpectralFlow.segmentFlow j S x y).negOnePow =
      ∏ i, (pieceFlow n (fun m => W₀ m i) fun m => W₁ m i).negOnePow := by
  rw [segmentFlow_glued hC hS hcr hx hy hδ hδg hag hu0 hun hmono ha hpiece hleft hright hfst hlast,
    negOnePow_sum]

include hC hS hcr hx hy hδ hδg hag hu0 hun hmono ha hpiece hleft hright hfst hlast in
/-- **The parity from another base** differs by a factor which depends only on the two bases. -/
theorem negOnePow_segmentFlow_glued_base {z : Y} (hz : z ∈ C) :
    (SpectralFlow.segmentFlow j S z y).negOnePow =
      (SpectralFlow.segmentFlow j S z x).negOnePow *
        ∏ i, (pieceFlow n (fun m => W₀ m i) fun m => W₁ m i).negOnePow := by
  rw [← SpectralFlow.GapResolvent.segmentFlow_add hC hS (hδ.trans hδg) hcr hz hx hy, Int.negOnePow_add,
    negOnePow_segmentFlow_glued hC hS hcr hx hy hδ hδg hag hu0 hun hmono ha hpiece hleft hright hfst hlast]

end LongNeck

end
