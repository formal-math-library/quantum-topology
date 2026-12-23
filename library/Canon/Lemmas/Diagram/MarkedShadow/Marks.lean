/-
Marked diagrams with prescribed signs of the vertices.
-/
import Canon.Diagram.Marked
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Marks with prescribed signs

The curves of a marked diagram can be marked anew so that the vertices have any prescribed signs:
for every set of points of the surface there are marks for which the marked corner at a vertex is
bounded by two half-branches ahead or by two half-branches behind exactly if the vertex lies in
the set.  At such a vertex both half-branches ahead are marked; at the other vertices the
half-branch ahead of one of the two branches and the half-branch behind of the other.

## Main result

* `Diagram.MarkedDiagram.exists_isAhead_iff`: marks with prescribed signs of the vertices.
-/

open scoped Manifold ContDiff

namespace Diagram.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-- **Marks with prescribed signs.**  For a marked diagram `D₀` and a property `P` of the points
of the surface there is a marked diagram with the curves of `D₀` whose marked corner at a vertex
is bounded by two half-branches ahead or by two half-branches behind exactly if the vertex has
the property `P`. -/
theorem exists_isAhead_iff (D₀ : MarkedDiagram J F n) (P : F → Prop) :
    ∃ D : MarkedDiagram J F n, (∀ i s, D i s = D₀ i s) ∧
      ∀ i j s t, D₀ i s = D₀ j t → ¬ SameParam i j s t →
        ((D.IsAhead i s ↔ D.IsAhead j t) ↔ P (D₀ i s)) := by
  classical
  -- one of the parameter points over each point of the diagram is chosen
  set R : F → Fin n → ℝ → Prop := fun x i s =>
    ∃ h : ∃ q : Fin n × ℝ, D₀ q.1 q.2 = x, SameParam i h.choose.1 s h.choose.2 with hR
  have hper : ∀ (i j : Fin n) (s t : ℝ),
      SameParam i j (s + 2 * Real.pi) t ↔ SameParam i j s t := fun i j s t => by
    have h1 : SameParam i i s (s + 2 * Real.pi) := ⟨rfl, -1, by push_cast; ring⟩
    exact ⟨fun h => h1.trans h, fun h => h1.symm.trans h⟩
  have hRvert : ∀ i j s t, D₀ i s = D₀ j t → ¬ SameParam i j s t →
      (R (D₀ i s) i s ↔ ¬ R (D₀ i s) j t) := by
    intro i j s t hst hne
    have hex : ∃ q : Fin n × ℝ, D₀ q.1 q.2 = D₀ i s := ⟨(i, s), rfl⟩
    have hq := hex.choose_spec
    constructor
    · rintro ⟨_, hs⟩ ⟨_, ht⟩
      exact hne (hs.trans ht.symm)
    · intro hnot
      rcases D₀.no_triple hst (hst.symm.trans hq.symm) with h1 | h2 | h3
      · exact absurd h1 hne
      · exact absurd ⟨hex, h2⟩ hnot
      · exact ⟨hex, h3⟩
  refine ⟨{ D₀ with
      IsAhead := fun i s => (∃ j t, D₀ i s = D₀ j t ∧ ¬ SameParam i j s t) ∧
        (R (D₀ i s) i s ∨ P (D₀ i s))
      isAhead_periodic' := fun i t => ?_
      isAhead_crossing' := fun i s h => h.1 }, fun i s => rfl, fun i j s t hst hne => ?_⟩
  · have h1 : D₀ i (t + 2 * Real.pi) = D₀ i t := D₀.periodic i t
    have h2 : R (D₀ i t) i (t + 2 * Real.pi) ↔ R (D₀ i t) i t :=
      ⟨fun ⟨h, hs⟩ => ⟨h, (hper _ _ _ _).1 hs⟩, fun ⟨h, hs⟩ => ⟨h, (hper _ _ _ _).2 hs⟩⟩
    simp only [h1, h2, hper]
  · have hv1 : ∃ j' t', D₀ i s = D₀ j' t' ∧ ¬ SameParam i j' s t' := ⟨j, t, hst, hne⟩
    have hv2 : ∃ i' s', D₀ j t = D₀ i' s' ∧ ¬ SameParam j i' t s' :=
      ⟨i, s, hst.symm, fun h => hne h.symm⟩
    have h3 := hRvert i j s t hst hne
    show ((∃ j' t', D₀ i s = D₀ j' t' ∧ ¬ SameParam i j' s t') ∧
        (R (D₀ i s) i s ∨ P (D₀ i s)) ↔ (∃ i' s', D₀ j t = D₀ i' s' ∧ ¬ SameParam j i' t s') ∧
        (R (D₀ j t) j t ∨ P (D₀ j t))) ↔ P (D₀ i s)
    rw [← hst]
    by_cases hP : P (D₀ i s) <;> by_cases h1 : R (D₀ i s) i s <;>
      by_cases h2 : R (D₀ i s) j t <;> simp_all

end Diagram.MarkedDiagram
