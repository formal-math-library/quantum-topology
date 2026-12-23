import Canon.CategoryTheory.Adjunction.Basic
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.PEmpty

universe u w v₂ u₂

namespace CategoryTheory.AdjunctionSanity

/-- For a ring `R`, the free-module functor `Type u ⥤ ModuleCat R` is left adjoint to the
forgetful functor. The adjunction's hom-set bijection
`Hom_R(R^(X), M) ≅ Hom_Set(X, M)` restricts a linear map to the generators `[x] = single x 1`,
and its unit `X → R^(X)` is `x ↦ [x]`. This fails if the adjunction were recorded with the roles
of the left and right adjoint swapped, if `homEquiv` went the other way, or if the unit
were not the generator inclusion.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.15.
See more: Stacks Project, Tag 0036; Miller, Lectures on Algebraic Topology, Definition 39.9; Perrone,
Notes on Category Theory, arXiv:1912.10642, 4.1.1.
Original citation: Milne, Class Field Theory, p. 90.
See more: Wikipedia, Free module; Perrone, Notes on Category Theory, arXiv:1912.10642; Miller,
Lectures on Algebraic Topology, Definition 39.9.
Catalogue: ht-def-adjoint-functors. -/
theorem exists_free_forget_adjunction (R : Type u) [Ring R] :
    ∃ adj : ModuleCat.free R ⊣ forget (ModuleCat.{u} R),
      (∀ (X : Type u) (M : ModuleCat.{u} R) (f : (ModuleCat.free R).obj X ⟶ M) (x : X),
        adj.homEquiv X M f x = f (ModuleCat.freeMk x)) ∧
      ∀ (X : Type u) (x : X), adj.unit.app X x = ModuleCat.freeMk x := by
  refine ⟨ModuleCat.adj R, fun X M f x => ?_, fun X x => ?_⟩
  · rw [ModuleCat.adj_homEquiv]
    rfl
  · rw [← Adjunction.homEquiv_id, ModuleCat.adj_homEquiv]
    rfl

/-- Degenerate: if `C` is empty (`Discrete PEmpty`) and `D` is nonempty, the empty functor
`C ⥤ D` is not a left adjoint, since a right adjoint would be a functor `D ⥤ C` and would send
an object of `D` to an object of the empty category. Fails if an adjunction did not require a
functor back, or if the empty category were allowed an object.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.15.
See more: Stacks Project, Tag 0036.
Catalogue: ht-def-adjoint-functors. -/
theorem not_isLeftAdjoint_empty (D : Type u₂) [Category.{v₂} D] [Nonempty D] :
    ¬ (Functor.empty.{w} D).IsLeftAdjoint := fun ⟨G, _⟩ =>
  (G.obj (Classical.arbitrary D)).as.elim

/-- Degenerate: between two empty categories the unique functors are adjoint, with unit,
counit and both triangle identities holding vacuously. Fails if an adjunction asked for more
than a unit and a counit satisfying the triangle identities, or for a nonempty category.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.15.
See more: Stacks Project, Tag 0036.
Catalogue: ht-def-adjoint-functors. -/
theorem nonempty_adjunction_empty :
    Nonempty (Functor.empty.{w} (Discrete.{w} PEmpty) ⊣ Functor.empty.{w} _) :=
  ⟨{ unit := { app := fun X => X.as.elim }, counit := { app := fun X => X.as.elim },
     left_triangle_components := fun X => X.as.elim,
     right_triangle_components := fun X => X.as.elim }⟩

end CategoryTheory.AdjunctionSanity
