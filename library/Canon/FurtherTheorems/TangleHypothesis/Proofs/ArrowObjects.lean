import Canon.CobordismProgram.Powers.Proofs.ArrowFamilies

/-!
# Maps into a simplicial object of diagrams

Let `M` be a simplicial object in the diagrams of simplicial sets on a category `J`, injectively
fibrant in the degrees `0` and `1` and a complete Segal space at every index.  A map from a diagram
to the diagram of arrows of `M` whose values are all invertible arrows is, up to homotopy, a map to
the diagram of objects of `M`.

## Main results

* `FurtherTheorems.TangleHypothesis.exists_π₀_eq_postcomp_degeneracy`
-/

open CategoryTheory Simplicial Opposite

namespace FurtherTheorems.TangleHypothesis

open Canon CobordismProgram.Powers

variable {J : Type} [SmallCategory J]

/-- A map to the arrows of a simplicial object of diagrams, complete Segal at every index, with
invertible values comes up to homotopy from a map to the objects. -/
theorem exists_π₀_eq_postcomp_degeneracy (M : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{0})
    (h₀ : IsInjectivelyFibrant (M.obj (op ⦋0⦌))) (h₁ : IsInjectivelyFibrant (M.obj (op ⦋1⦌)))
    (hM : ∀ p, SimplicialSpace.IsCompleteSegalSpace (M.flip.obj p)) {A : J ⥤ SSet.{0}}
    (u : A ⟶ M.obj (op ⦋1⦌))
    (hu : ∀ p (t : (A.obj p) _⦋0⦌), SimplicialSpace.IsInvertibleEdge (M.flip.obj p)
      ((u.app p).app (op ⦋0⦌) t)) :
    ∃ c, SSet.mapπ₀ (mapSpace.postcomp A (M.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)) c =
      SSet.π₀.mk (mapSpace.ofHom u) := by
  let d : M.obj (op ⦋0⦌) ⟶ M.obj (op ⦋1⦌) := M.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  have hd : ∀ p, IsWeakEquivalence (componentsLift (imageComponents d p) (d.app p)
      (π₀_mk_mem_imageComponents d p)) := fun p =>
    isWeakEquivalence_componentsLift_range (L := M.flip.obj p) (hM p)
  have hu' : ∀ p t, SSet.π₀.mk ((u.app p).app (op ⦋0⦌) t) ∈ imageComponents d p :=
    fun p t => exists_π₀_eq_degeneracy (L := M.flip.obj p) (hM p) (hu p t)
  exact exists_π₀_eq_postcomp d h₀ h₁ hd u hu'

end FurtherTheorems.TangleHypothesis
