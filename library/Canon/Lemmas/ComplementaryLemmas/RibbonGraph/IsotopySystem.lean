/-
The relations of the category of isotopy classes of ribbon graphs, and its morphisms over the
square.
-/
import Canon.Lemmas.RibbonGraph.Surface.Category
import Canon.Lemmas.RibbonGraph.Surface.StackSystem
import Canon.Published3.RibbonGraph.IsotopyCategory

/-!
# The category of isotopy classes of ribbon graphs over the square

The category `Published3.RibbonIsotopyCat` is presented by ribbon graphs. Over the open square of
the plane its morphisms are the classes of coloured ribbon diagrams over the square.

## Main results

* `ComplementaryLemmas.exists_mk_toSurface_eq`: every morphism is the class of a diagram.
* `ComplementaryLemmas.mk_eq_mk`, `ComplementaryLemmas.mk_comp_mk`, `ComplementaryLemmas.mk_eq_id`: isomorphic diagrams
  give one morphism, a stack gives the composite, and vertical ribbons give the identity.
-/

open CategoryTheory TopologicalSpace RibbonGraphB
open FurtherNotions.RibbonGraphB.SurfaceDiagram (IsDeformationStep)
open Published3 (RibbonIsotopyCat)
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace ComplementaryLemmas

/-- The stack system of `Published3.RibbonIsotopyCat`. -/
abbrev isotopySystem {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] (U : Opens M) (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] : StackSystem where
  Obj := SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C
  Dia := fun X Y => SurfaceDiagram U X Y
  Iso := fun F G => F.Isomorphic G ∨ IsDeformationStep F G
  IsStack := SurfaceDiagram.IsStack
  IsUnit := SurfaceDiagram.IsVertical

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B D : Boundary C}

/-- Isomorphic diagrams give one morphism. -/
theorem mk_eq_mk {F G : Diagram A B} (h : F.Isomorphic G) :
    RibbonIsotopyCat.mk F.toSurface = RibbonIsotopyCat.mk G.toSurface :=
  StackSystem.homMk_eq_of_eqvGen (S := isotopySystem openSquareOpens C)
    ((F.isomorphic_toSurface_iff G).2 h)

/-- The morphism of a stack is the composite. -/
theorem mk_comp_mk {F : Diagram A B} {G : Diagram B D} {H : Diagram A D} (h : F.IsStack G H) :
    RibbonIsotopyCat.mk F.toSurface ≫ RibbonIsotopyCat.mk G.toSurface =
      RibbonIsotopyCat.mk H.toSurface :=
  StackSystem.homMk_comp_homMk (S := isotopySystem openSquareOpens C)
    ((F.isStack_toSurface_iff G H).2 h)

/-- Vertical ribbons give the identity. -/
theorem mk_eq_id {E : Diagram A A} (h : E.IsVertical) : RibbonIsotopyCat.mk E.toSurface = 𝟙 _ :=
  StackSystem.homMk_eq_id (S := isotopySystem openSquareOpens C) (E.isVertical_toSurface_iff.2 h)

/-- Every morphism between sets of points of the square is the class of a diagram. -/
theorem exists_mk_toSurface_eq
    (f : RibbonIsotopyCat.of A.toSurface ⟶ RibbonIsotopyCat.of B.toSurface) :
    ∃ F : Diagram A B, RibbonIsotopyCat.mk F.toSurface = f := by
  obtain ⟨F, rfl⟩ := StackSystem.exists_eq_homMk (S := isotopySystem openSquareOpens C)
    (fun {X Y Z} F G => by
      obtain ⟨X, rfl⟩ := Boundary.surfaceEquiv.surjective X
      obtain ⟨Y, rfl⟩ := Boundary.surfaceEquiv.surjective Y
      obtain ⟨Z, rfl⟩ := Boundary.surfaceEquiv.surjective Z
      obtain ⟨F, rfl⟩ := Diagram.surfaceEquiv.surjective F
      obtain ⟨G, rfl⟩ := Diagram.surfaceEquiv.surjective G
      obtain ⟨H, hH⟩ := F.exists_isStack G
      exact ⟨H.toSurface, (F.isStack_toSurface_iff G H).2 hH⟩)
    (fun X => by
      obtain ⟨X, rfl⟩ := Boundary.surfaceEquiv.surjective X
      obtain ⟨E, hE⟩ := X.exists_isVertical
      exact ⟨E.toSurface, E.isVertical_toSurface_iff.2 hE⟩) f
  exact (Diagram.surfaceEquiv.surjective F).imp fun F h => congrArg RibbonIsotopyCat.mk h

end ComplementaryLemmas

end
