/-
The figure of a recoloured union of a closed ribbon graph with a framed link.
-/
import Canon.CGP.RenormalizedGraph
import Canon.Lemmas.Export.CGP.WithLoops

/-!
# Recoloured unions of a graph and a framed link

The figure of a recoloured union of a closed ribbon graph with a framed link depends on the graph,
the link and the new colours only.

## Main results

* `Export.IsWithLoops.isRecolouring_iff`: the figure of a recoloured union.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Real

universe v u

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  {G Λ Λ₁ : Diagram (∅ : Boundary C) ∅} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
  {c V : Fin n → C} {κ : Fin n → Fin Λ.graph.ribbons}

/-- The recoloured unions of a graph and a framed link are the diagrams whose figure is that of the
graph with the framed curves of the components in the new colours. -/
theorem IsWithLoops.isRecolouring_iff (h : IsWithLoops G L c Λ κ) :
    Λ.IsRecolouring κ V Λ₁ ↔ Λ₁.figure = (G.figure.1 ∪ loopFigures L V, G.figure.2) := by
  obtain ⟨-, hcomp, hfig⟩ := id h
  have hu := h.figure_eq_union
  have hG1 : {z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s} = G.figure.1 :=
    (Prod.ext_iff.1 hfig).1
  have hoff : ∀ p, (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, p ≠ Λ.strand (κ i) s) →
      ∀ i s, p ≠ Λ.strand (κ i) s := fun p hp i s => by
    obtain ⟨y, hy, hy'⟩ := (Λ.annular_periodic (κ i) (hcomp i).1).1.exists_mem_Ico₀ one_pos s
    rw [hy']
    exact hp i y (Ico_subset_Icc_self hy)
  have hS : {z | ∃ X : C, (z.1, z.2.1, z.2.2.1, X) ∈ Λ.figure.1 ∧
      ((∀ i, ∀ s ∈ Icc (0 : ℝ) 1, z.1 ≠ Λ.strand (κ i) s) ∧ z.2.2.2 = X ∨
        ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = Λ.strand (κ i) s ∧ z.2.2.2 = V i)} =
      G.figure.1 ∪ loopFigures L V := by
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨X, hX, ⟨ho, rfl⟩ | ⟨i, s, hs, hp, hc⟩⟩
      · exact Or.inl (hG1.subset ⟨hX, hoff _ ho⟩)
      · rw [hu] at hX
        rcases hX with hX | hX
        · exact absurd hp ((hG1.symm.subset hX).2 i s)
        · obtain ⟨j, s', hs', a, ha, b, hb, e, he⟩ := mem_iUnion.1 hX
          have hj : z.1 = Λ.strand (κ j) s' :=
            (congrArg Prod.fst he).trans ((hcomp j).2.2.2 s').1.symm
          obtain rfl : j = i := h.1 (h.eq_of_strand_eq hs' (hj.symm.trans hp))
          simp only [Prod.mk.injEq] at he
          obtain ⟨h1, h2, h3, -⟩ := he
          exact Or.inr (mem_iUnion.2 ⟨j, s', hs', a, ha, b, hb, e, Prod.ext h1
            (Prod.ext h2 (Prod.ext h3 hc))⟩)
    · rintro (hz | hz)
      · have hz' := hG1.symm.subset hz
        exact ⟨z.2.2.2, hz'.1, Or.inl ⟨fun i s _ => hz'.2 i s, rfl⟩⟩
      · obtain ⟨i, s, hs, a, ha, b, hb, e, rfl⟩ := mem_iUnion.1 hz
        refine ⟨c i, ?_, Or.inr ⟨i, s, hs, ((hcomp i).2.2.2 s).1.symm, rfl⟩⟩
        rw [hu]
        exact Or.inr (mem_iUnion.2 ⟨i, s, hs, a, ha, b, hb, e, rfl⟩)
  rw [Diagram.IsRecolouring, hS, hu, Prod.ext_iff, and_comm]

end Export
