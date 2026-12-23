/-
Boundary edges and levels of a drawn subdivision.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Cover
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Basic
import Canon.Lemmas.Combinatorics.FinePattern.Levels

/-!
# Boundary edges and levels of a drawn subdivision

A drawn boundary edge is an arc with a parameter from the unit interval, and after a subdivision
each of its two halves carries half of that parameter.  If each drawn cell lies in the set of the
value of a function at each of its vertices, so does each small cell for the refined function.

## Main definitions and results

* `FinePattern.Drawing.edgePoint`: the point of a boundary edge at a time.
* `FinePattern.Drawing.edgePoint_subdivide`: the halves of an edge.
* `FinePattern.Drawing.injOn_edgePoint`, `FinePattern.Drawing.image_edgePoint`.
* `FinePattern.Drawing.cell_subdivide_subset`: small cells keep their level.
-/

universe u w

noncomputable section

open Set

namespace FinePattern.Drawing

variable {V : Type u} [DecidableEq V] {W : Type*} [TopologicalSpace W] {K : Set (Finset V)}
  (D : Drawing K W) {X : Type w} {b : X → V} {σ : Equiv.Perm X}

/-- The point of a boundary edge at a time. -/
def edgePoint (b : X → V) (σ : Equiv.Perm X) (x : X) (s : ℝ) : W :=
  D.map ((1 - s) • Pi.single (b x) 1 + s • Pi.single (b (σ x)) 1)

/-- An edge starts at its first end. -/
theorem edgePoint_zero (x : X) : D.edgePoint b σ x 0 = D.point (b x) := by
  simp [edgePoint, point]

/-- It ends at its second end. -/
theorem edgePoint_one (x : X) : D.edgePoint b σ x 1 = D.point (b (σ x)) := by
  simp [edgePoint, point]

omit [TopologicalSpace W] in
/-- The weights of an edge. -/
theorem edgeWeight_mem (x : X) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • Pi.single (b x) (1 : ℝ) + s • Pi.single (b (σ x)) 1 ∈
      weights ({b x, b (σ x)} : Finset V) :=
  convex_weights _ (single_mem_weights (by simp)) (single_mem_weights (by simp))
    (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)

/-- An edge is continuous. -/
theorem continuousOn_edgePoint (h : IsBoundary K b σ) (x : X) :
    ContinuousOn (D.edgePoint b σ x) (Icc 0 1) :=
  (D.continuousOn _ (.inl (h.edge_mem x))).comp
    (Continuous.continuousOn (by fun_prop)) fun _ hs => edgeWeight_mem x hs

/-- It is one to one. -/
theorem injOn_edgePoint (h : IsBoundary K b σ) (x : X) :
    InjOn (D.edgePoint b σ x) (Icc 0 1) := fun s hs t ht e => by
  have hne : b (σ x) ≠ b x := fun e => h.apply_ne x (h.injective e)
  have := congrFun (D.injOn (weights_subset_body (.inl (h.edge_mem x)) (edgeWeight_mem x hs))
    (weights_subset_body (.inl (h.edge_mem x)) (edgeWeight_mem x ht)) e) (b (σ x))
  simpa [hne] using this

/-- It fills the drawn edge. -/
theorem image_edgePoint (h : IsBoundary K b σ) (x : X) :
    D.edgePoint b σ x '' Icc 0 1 = D.cell {b x, b (σ x)} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact mem_image_of_mem _ (edgeWeight_mem x hs)
  rintro _ ⟨y, hy, rfl⟩
  have hne : b x ≠ b (σ x) := fun e => h.apply_ne x (h.injective e).symm
  have hsum := hy.2.2
  rw [Finset.sum_pair hne] at hsum
  refine ⟨y (b (σ x)), ⟨hy.1 _, by linarith [hy.1 (b x)]⟩, congrArg D.map (funext fun v => ?_)⟩
  by_cases h₁ : v = b x
  · subst h₁
    simp [hne]
    linarith
  by_cases h₂ : v = b (σ x)
  · subst h₂
    simp [hne.symm]
  · simp [h₁, h₂, hy.2.1 v (by simp [h₁, h₂])]

/-- **A half of an edge carries half of its parameter.** -/
theorem edgePoint_subdivide (h : IsBoundary K b σ) (x : X) (i : Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    D.subdivide.edgePoint (fineBoundary h) (doublePerm σ) (x, i) s =
      D.edgePoint b σ x ((cond i 1 0 + s) / 2) := by
  have hne : b x ≠ b (σ x) := fun e => h.apply_ne x (h.injective e).symm
  have hcd : fineBoundary h (x, i) ≠ fineBoundary h (doublePerm σ (x, i)) := fun e =>
    doublePerm_apply_ne (x, i) (fineBoundary_injective h e).symm
  refine congrArg D.map (funext fun v => ?_)
  rw [fineWeights_eq_sum (edgeWeight_mem (x, i) hs)]
  simp only [Finset.sum_pair hcd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne hcd, Pi.single_eq_of_ne hcd.symm, mul_zero, mul_one, add_zero, zero_add]
  cases i <;> by_cases h₁ : v = b x <;> by_cases h₂ : v = b (σ x) <;>
    first
      | exact absurd (h₁.symm.trans h₂) hne
      | (simp [fineBoundary, nodeWeight, h₁, h₂, hne, hne.symm] <;> ring)

/-- **Small cells keep their level.** -/
theorem cell_subdivide_subset {A : Type*} {f : V → A} {P : A → Set W}
    (h : ∀ t ∈ simplices K, ∀ a ∈ t, D.cell t ⊆ P (f a)) :
    ∀ τ ∈ simplices (cliques (fineGraph K)), ∀ n ∈ τ, D.subdivide.cell τ ⊆ P (fineLevel f n) := by
  intro τ hτ n hn
  obtain ⟨t, ht, hsub, hm⟩ := D.exists_cell_subdivide hτ ⟨n, hn⟩
  obtain ⟨m, hv⟩ := n
  cases m with
  | old a => exact hsub.trans (h t ht a (hm _ hn a (by simp [nodeWeight])))
  | mid e =>
    refine hsub.trans (h t ht _ (hm _ hn _ ?_))
    have := (Finset.card_pos.1 (show 0 < e.card by have := hv.2; omega)).choose_spec
    simp [nodeWeight, this]
  | inner s a => exact hsub.trans (h t ht a (hm _ hn a (by simp [nodeWeight])))

end FinePattern.Drawing

end
