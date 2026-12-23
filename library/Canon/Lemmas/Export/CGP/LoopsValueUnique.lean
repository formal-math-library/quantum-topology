/-
The value of a graph with coloured loops is unique and additive in the colour of a loop.
-/
import Canon.Export.CGP.LoopsValue
import Canon.Lemmas.CGP.RenormalizedUnique
import Canon.Lemmas.Export.CGP.Recolouring

/-!
# Uniqueness and additivity of values with coloured loops

The figure of a recoloured union of a graph and a framed link depends on the graph, the link and the
new colours only.  So the value of the renormalised invariant on the graph with coloured loops does
not depend on the union, and it is additive in the formal combination that colours one loop.

## Main results

* `Export.IsValueWithLoops.unique`: uniqueness of the value.
* `Export.IsValueWithLoops.add`, `Export.IsValueWithLoops.sum`: additivity in one colour.
-/

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2 RibbonGraphB Set
open scoped Real

noncomputable section

namespace Export

variable {r : ℕ} [NeZero r] {n : ℕ} {T : Diagram (∅ : Boundary (WeightModuleB r)) ∅}
  {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {Ω : Fin n → WeightModuleB r →₀ ℂ} {x y : ℂ}

/-- The value in terms of the figures of the coloured unions. -/
theorem isValueWithLoops_iff :
    IsValueWithLoops r T L Ω x ↔ 2 ≤ r ∧ (∃ c Λ κ, IsWithLoops T L c Λ κ) ∧
      ∃ v : (Fin n → WeightModuleB r) → ℂ,
        (∀ V ∈ Fintype.piFinset fun i => (Ω i).support, ∃ Λ₁ : Diagram (∅ : Boundary _) ∅,
          Λ₁.figure = (T.figure.1 ∪ loopFigures L V, T.figure.2) ∧
            CGP.IsRenormalizedValue r Λ₁ (v V)) ∧
        x = ∑ V ∈ Fintype.piFinset fun i => (Ω i).support, (∏ i, Ω i (V i)) * v V := by
  constructor
  · rintro ⟨c, Λ, κ, h, hr, v, hv, hx⟩
    exact ⟨hr, ⟨c, Λ, κ, h⟩, v, fun V hV => (hv V hV).imp fun Λ₁ h₁ =>
      ⟨h.isRecolouring_iff.1 h₁.1, h₁.2⟩, hx⟩
  · rintro ⟨hr, ⟨c, Λ, κ, h⟩, v, hv, hx⟩
    exact ⟨c, Λ, κ, h, hr, v, fun V hV => (hv V hV).imp fun Λ₁ h₁ =>
      ⟨h.isRecolouring_iff.2 h₁.1, h₁.2⟩, hx⟩

/-- **The value is unique.** -/
theorem IsValueWithLoops.unique (h : IsValueWithLoops r T L Ω x)
    (h' : IsValueWithLoops r T L Ω y) : x = y := by
  obtain ⟨-, -, v, hv, rfl⟩ := isValueWithLoops_iff.1 h
  obtain ⟨-, -, v', hv', rfl⟩ := isValueWithLoops_iff.1 h'
  refine Finset.sum_congr rfl fun V hV => congrArg _ ?_
  obtain ⟨Λ₁, hf, hx⟩ := hv V hV
  obtain ⟨Λ₂, hf', hx'⟩ := hv' V hV
  exact hx.eq_of_isDeformableTo (Diagram.isDeformableTo_of_figure_eq (hf.trans hf'.symm)) hx'

/-- **The value is additive in the colour of a loop.** -/
theorem IsValueWithLoops.add (i : Fin n) {a b : WeightModuleB r →₀ ℂ}
    (ha : IsValueWithLoops r T L (Function.update Ω i a) x)
    (hb : IsValueWithLoops r T L (Function.update Ω i b) y) :
    IsValueWithLoops r T L (Function.update Ω i (a + b)) (x + y) := by
  classical
  obtain ⟨hr, hW, v, hv, rfl⟩ := isValueWithLoops_iff.1 ha
  obtain ⟨-, -, w, hw, rfl⟩ := isValueWithLoops_iff.1 hb
  have hmem : ∀ (d : WeightModuleB r →₀ ℂ) (V : Fin n → WeightModuleB r),
      (V ∈ Fintype.piFinset fun j => (Function.update Ω i d j).support) ↔
        V i ∈ d.support ∧ ∀ j, j ≠ i → V j ∈ (Ω j).support := fun d V => by
    rw [Fintype.mem_piFinset]
    refine ⟨fun h => ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩, fun h j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · simpa using h.1
    · simpa [hj] using h.2 j hj
  have hprod : ∀ (d : WeightModuleB r →₀ ℂ) (V : Fin n → WeightModuleB r),
      ∏ j, Function.update Ω i d j (V j) = d (V i) * ∏ j ∈ Finset.univ.erase i, Ω j (V j) :=
    fun d V => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  -- the values of the unions in the colours of the two combinations
  let u : (Fin n → WeightModuleB r) → ℂ := fun V => if V i ∈ a.support then v V else w V
  have hub : ∀ V, (V ∈ Fintype.piFinset fun j => (Function.update Ω i b j).support) →
      u V = w V := fun V hV => by
    by_cases h : V i ∈ a.support
    · obtain ⟨Λ₁, hf, hx⟩ := hv V ((hmem a V).2 ⟨h, ((hmem b V).1 hV).2⟩)
      obtain ⟨Λ₂, hf', hx'⟩ := hw V hV
      exact (if_pos h).trans
        (hx.eq_of_isDeformableTo (Diagram.isDeformableTo_of_figure_eq (hf.trans hf'.symm)) hx')
    · exact if_neg h
  -- the sums over the families in either support
  let S : Finset (Fin n → WeightModuleB r) :=
    (Fintype.piFinset fun j => (Function.update Ω i a j).support) ∪
      Fintype.piFinset fun j => (Function.update Ω i b j).support
  have hsum : ∀ (d : WeightModuleB r →₀ ℂ),
      (Fintype.piFinset fun j => (Function.update Ω i d j).support) ⊆ S →
      ∑ V ∈ Fintype.piFinset fun j => (Function.update Ω i d j).support,
        (∏ j, Function.update Ω i d j (V j)) * u V =
        ∑ V ∈ S, (∏ j, Function.update Ω i d j (V j)) * u V := fun d hd =>
    Finset.sum_subset hd fun V _ hV => by
      rw [Fintype.mem_piFinset] at hV
      push Not at hV
      obtain ⟨j, hj⟩ := hV
      have h0 : ∏ j, Function.update Ω i d j (V j) = 0 :=
        Finset.prod_eq_zero (f := fun j => Function.update Ω i d j (V j)) (Finset.mem_univ j)
          (Finsupp.notMem_support_iff.1 hj)
      rw [h0, zero_mul]
  have hab : (Fintype.piFinset fun j => (Function.update Ω i (a + b) j).support) ⊆ S :=
    fun V hV => by
      obtain ⟨h1, h2⟩ := (hmem _ V).1 hV
      exact Finset.mem_union.2 ((Finset.mem_union.1 (Finsupp.support_add h1)).imp
        (fun h => (hmem a V).2 ⟨h, h2⟩) fun h => (hmem b V).2 ⟨h, h2⟩)
  refine isValueWithLoops_iff.2 ⟨hr, hW, u, fun V hV => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (hmem _ V).1 hV
    by_cases h : V i ∈ a.support
    · rw [show u V = v V from if_pos h]
      exact hv V ((hmem a V).2 ⟨h, h2⟩)
    · rw [show u V = w V from if_neg h]
      exact hw V ((hmem b V).2
        ⟨(Finset.mem_union.1 (Finsupp.support_add h1)).resolve_left h, h2⟩)
  · have h1 := hsum a Finset.subset_union_left
    have h2 := hsum b Finset.subset_union_right
    rw [Finset.sum_congr rfl fun V hV => by rw [show u V = v V from if_pos ((hmem a V).1 hV).1]]
      at h1
    rw [Finset.sum_congr rfl fun V hV => by rw [hub V hV]] at h2
    rw [h1, h2, hsum (a + b) hab, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [hprod, hprod, hprod, Finsupp.add_apply]
    ring

/-- The value for a sum of formal combinations, such as a Kirby colour, on one loop. -/
theorem IsValueWithLoops.sum (i : Fin n) {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → WeightModuleB r →₀ ℂ} {x : ι → ℂ}
    (h : ∀ k ∈ s, IsValueWithLoops r T L (Function.update Ω i (a k)) (x k)) :
    IsValueWithLoops r T L (Function.update Ω i (∑ k ∈ s, a k)) (∑ k ∈ s, x k) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simpa using h k (Finset.mem_singleton_self k)
  | cons k s hk _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h k (Finset.mem_cons_self k s)).add i
      (ih fun j hj => h j (Finset.mem_cons.2 (Or.inr hj)))

end Export

end
