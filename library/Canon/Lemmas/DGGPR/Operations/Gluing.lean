/-
Decorated cobordisms coloured by a category can be glued.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.DGGPR.Operations.Gluing.Graph
import Canon.Lemmas.CGP.GluingDiffeomorphic

/-!
# Composites of admissible decorated cobordisms

Two decorated cobordisms coloured by a category with a common decorated surface have a gluing:
the bordisms are glued, the graphs joined across the seam and the weights added with the Maslov
correction.  A gluing of admissible ones is admissible.

## Main results

* `DGGPR.DecoratedCobordism.IsGluing.isAdmissible`: gluings keep admissibility.
* `DGGPR.DecoratedCobordism.exists_isGluing`: gluings exist.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C}

/-- An admissible piece which reaches a component, but not with its incoming end, brings a point
with a projective colour into the component. -/
theorem exists_projective_of_piece {M : DecoratedCobordism R S} (hM : M.IsAdmissible)
    {Y : Type*} [TopologicalSpace Y] {j : M.toBordismB.carrier → Y} (hj : Continuous j) {x : Y}
    {w : M.toBordismB.carrier} (hw : j w ∈ connectedComponent x)
    (hin : ∀ y, j (M.toBordismB.inEnd y) ∉ connectedComponent x) :
    ∃ z ∈ M.graph.figure.1, j z.1 ∈ connectedComponent x ∧ Projective z.2.2.2 := by
  have hsub : j '' connectedComponent w ⊆ connectedComponent x :=
    connectedComponent_eq hw ▸ hj.image_connectedComponent_subset w
  obtain ⟨z, hz, hc, hP⟩ := M.isAdmissible_iff.1 hM w
    (Set.disjoint_right.2 fun _ ⟨y, hy⟩ h => hin y (hy.symm ▸ hsub (mem_image_of_mem j h)))
  exact ⟨z, hz, hsub (mem_image_of_mem j hc), hP⟩

/-- **A gluing of admissible decorated cobordisms is admissible.** -/
theorem IsGluing.isAdmissible {M : DecoratedCobordism R S} {N : DecoratedCobordism S T}
    {X : DecoratedCobordism R T} (h : M.IsGluing N X) (hM : M.IsAdmissible)
    (hN : N.IsAdmissible) : X.IsAdmissible := by
  obtain ⟨j₁, j₂, hg, -, hfig, -⟩ := h
  refine X.isAdmissible_iff.2 fun x hx => ?_
  by_cases hw : ∃ w, j₁ w ∈ connectedComponent x
  · obtain ⟨w, hw⟩ := hw
    obtain ⟨z, hz, hc, hP⟩ := exists_projective_of_piece hM hg.continuous_left hw fun y hy =>
      Set.disjoint_left.1 hx hy ⟨y, (hg.apply_inEnd y).symm⟩
    exact ⟨_, (hfig.ge (Or.inl ⟨z, hz, rfl⟩)).1, hc, hP⟩
  · obtain ⟨w', hw'⟩ := (hg.range_union ▸ mem_univ x : x ∈ range j₁ ∪ range j₂).resolve_left
      fun ⟨w, e⟩ => hw ⟨w, e.symm ▸ mem_connectedComponent⟩
    obtain ⟨z, hz, hc, hP⟩ := exists_projective_of_piece hN hg.continuous_right
      (show j₂ w' ∈ connectedComponent x by rw [hw']; exact mem_connectedComponent)
      fun y hy => hw ⟨_, ((hg.eq_iff (M.toBordismB.outEnd y) (N.toBordismB.inEnd y)).2
        ⟨y, rfl, rfl⟩).symm ▸ hy⟩
    exact ⟨_, (hfig.ge (Or.inr ⟨z, hz, rfl⟩)).1, hc, hP⟩

/-- **Every two composable decorated cobordisms have a gluing.** -/
theorem exists_isGluing (M : DecoratedCobordism R S) (N : DecoratedCobordism S T) :
    ∃ X, M.IsGluing N X := by
  obtain ⟨W, j₁, j₂, hg⟩ := BordismB.exists_isGluing M.toBordismB N.toBordismB
  obtain ⟨A⟩ := Gluing.exists_seams hg M.graph N.graph
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  exact ⟨⟨W, A.graph hg, M.weight + N.weight -
      β.maslovIndexB (M.toBordismB.pushLagrangian R.lagrangian) S.lagrangian
        (N.toBordismB.pullLagrangian T.lagrangian)⟩,
    j₁, j₂, hg, A.support_graph hg, A.figure_graph_fst hg, A.figure_graph_snd hg, β, hβ, rfl⟩

end DGGPR.DecoratedCobordism

end
