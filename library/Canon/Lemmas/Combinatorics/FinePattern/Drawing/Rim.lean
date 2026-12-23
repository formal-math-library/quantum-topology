/-
The drawn boundary edges.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Basic
import Canon.Lemmas.Combinatorics.FinePattern.Boundary

/-!
# The rim of a drawing

The rim of a drawing with boundary is the union of the drawn boundary edges.  A boundary edge is
the two halves at its middle, so subdividing loses nothing of the rim, and an open cell that is
part of no boundary edge misses it.

## Main definitions and results

* `FinePattern.Drawing.rim`.
* `FinePattern.Drawing.rim_subset_rim_subdivide`: the rim survives a subdivision.
* `FinePattern.Drawing.disjoint_openCell_rim`: the open cells off it.
-/

universe u w

noncomputable section

open Set

namespace FinePattern.Drawing

variable {V : Type u} [DecidableEq V] {W : Type*} [TopologicalSpace W] {K : Set (Finset V)}
  (D : Drawing K W) {X : Type w} {b : X → V} {σ : Equiv.Perm X}

/-- The drawn boundary edges. -/
def rim (b : X → V) (σ : Equiv.Perm X) : Set W := ⋃ x, D.cell {b x, b (σ x)}

/-- **The rim survives a subdivision.** -/
theorem rim_subset_rim_subdivide (h : IsBoundary K b σ) :
    D.rim b σ ⊆ D.subdivide.rim (fineBoundary h) (doublePerm σ) := by
  refine iUnion_subset fun x => ?_
  rintro _ ⟨y, hy, rfl⟩
  have hne : b x ≠ b (σ x) := fun e => h.apply_ne x (h.injective e).symm
  have hsum := hy.2.2
  rw [Finset.sum_pair hne] at hsum
  have h0 := hy.1 (b x)
  have h1 := hy.1 (b (σ x))
  -- a point of a half edge
  have key : ∀ (i : Bool) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      (∀ v, y v = (1 - r) * nodeWeight (fineBoundary h (x, i)).1 v +
        r * nodeWeight (fineBoundary h (doublePerm σ (x, i))).1 v) →
      D.map y ∈ D.subdivide.rim (fineBoundary h) (doublePerm σ) := by
    intro i r hr hv
    set c := fineBoundary h (x, i)
    set d := fineBoundary h (doublePerm σ (x, i))
    have hcd : c ≠ d := fun e =>
      doublePerm_apply_ne (x, i) (fineBoundary_injective h e).symm
    let z : FineVertex K → ℝ := fun n => if n = c then 1 - r else if n = d then r else 0
    have hz : z ∈ weights ({c, d} : Finset (FineVertex K)) := by
      refine ⟨fun n => ?_, fun n hn => ?_, ?_⟩
      · simp only [z]
        split_ifs
        exacts [sub_nonneg.2 hr.2, hr.1, le_rfl]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [z, hn.1, hn.2]
      · rw [Finset.sum_pair hcd]
        simp [z, hcd.symm]
    refine mem_iUnion.2 ⟨(x, i), z, hz, congrArg D.map (funext fun v => ?_)⟩
    rw [fineWeights_eq_sum hz]
    show ∑ n ∈ ({c, d} : Finset (FineVertex K)), z n * nodeWeight n.1 v = y v
    rw [Finset.sum_pair hcd, hv v]
    simp [z, hcd.symm]
  have hval : ∀ v, y v = (if v = b x then y (b x) else 0) +
      (if v = b (σ x) then y (b (σ x)) else 0) := fun v => by
    by_cases hv₁ : v = b x
    · simp [hv₁, hne]
    by_cases hv₂ : v = b (σ x)
    · simp [hv₂, hne.symm]
    · simp [hv₁, hv₂, hy.2.1 v (by simp [hv₁, hv₂])]
  rcases le_total (y (b (σ x))) (1 / 2) with hle | hle
  · refine key false (2 * y (b (σ x))) ⟨by linarith, by linarith⟩ fun v => ?_
    rw [hval v]
    simp only [fineBoundary, doublePerm_false, nodeWeight, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hv₁ : v = b x
    · subst hv₁
      simp [hne]
      linarith
    by_cases hv₂ : v = b (σ x)
    · subst hv₂
      simp [hne.symm]
      ring
    · simp [hv₁, hv₂]
  · refine key true (2 * y (b (σ x)) - 1) ⟨by linarith, by linarith⟩ fun v => ?_
    rw [hval v]
    simp only [fineBoundary, doublePerm_true, nodeWeight, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hv₁ : v = b x
    · subst hv₁
      simp [hne]
      linarith
    by_cases hv₂ : v = b (σ x)
    · subst hv₂
      simp [hne.symm]
      linarith
    · simp [hv₁, hv₂]

/-- **An open cell that is part of no boundary edge misses the rim.** -/
theorem disjoint_openCell_rim (h : IsBoundary K b σ) {s : Finset V} (hs : s ∈ simplices K)
    (hne : ∀ x, ¬ s ⊆ {b x, b (σ x)}) : Disjoint (D.openCell s) (D.rim b σ) :=
  disjoint_left.2 fun _ hw hwr =>
    let ⟨x, hx⟩ := mem_iUnion.1 hwr
    hne x (D.subset_of_openCell_inter_cell hs (.inl (h.edge_mem x)) hw hx)

end FinePattern.Drawing

end
