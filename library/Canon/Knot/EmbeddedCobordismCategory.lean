/-
The category of based oriented link diagrams and generic embedded cobordisms.
-/
import Canon.Knot.CobordismTimeChange
import Canon.Knot.CobordismCylinder
import Canon.Knot.CobordismStack
import Canon.Lemmas.Knot.Cobordism.TimeChange
import Mathlib.CategoryTheory.Category.Cat

/-!
# Link diagrams and generic embedded cobordisms

The last coordinate of `ℝ³ × [0, 1]` is the time, and `ℝ³` is projected to the plane along the
vertical direction.  The objects of the category of this file are the based oriented link
diagrams in the plane.  Above every diagram a link of `ℝ³` is fixed, a link that the diagram
draws, and the morphisms between two diagrams are the generic oriented surfaces in
`ℝ³ × [0, 1]` from the link fixed above the first to the link fixed above the second, the
surfaces that are shown by movies of link diagrams.  Two surfaces are the same morphism only if
they differ by a reparametrization of the time; in particular isotopic surfaces are different
morphisms in general.

The links above the diagrams are a datum of the category: it is defined for every choice of
them.

## Main definitions

* `Knot.BasedDiagram`: the based oriented link diagrams in the plane, with their number of
  components `Knot.BasedDiagram.n`, their plane diagram `Knot.BasedDiagram.diagram` and their
  starred crossing `Knot.BasedDiagram.star`.
* `Knot.EmbeddedCob R`: the category of based oriented link diagrams and generic embedded
  cobordisms up to reparametrization of the time, for the links `R D` fixed above the
  diagrams `D`.
* `Knot.EmbeddedCob.homMk`: the morphism given by a generic link cobordism.
-/

open scoped Manifold

namespace Knot

/-- A based oriented link diagram in the plane: a number `n` of components, a plane diagram with
`n` components, each directed by its parametrization, and a starred crossing of it.  A diagram
with crossings has a starred crossing; a diagram without crossings, as the empty diagram with
`n = 0`, has none. -/
def BasedDiagram : Type :=
  Σ n : ℕ, Σ E : Diagram.PlaneDiagram n, {s : Option E.crossings // s = none → E.crossings = ∅}

/-- The number of components of a based link diagram. -/
def BasedDiagram.n (D : BasedDiagram) : ℕ :=
  D.1

/-- The link diagram in the plane of a based link diagram. -/
def BasedDiagram.diagram (D : BasedDiagram) : Diagram.PlaneDiagram D.n :=
  D.2.1

/-- The starred crossing of a based link diagram, if there is one. -/
def BasedDiagram.star (D : BasedDiagram) : Option D.diagram.crossings :=
  D.2.2.1

/-- The category of oriented based link diagrams and generic embedded cobordisms, for a link
fixed above every diagram: `R D` is a link of `ℝ³` whose vertical projection is the diagram `D`,
with the crossings of `D`.

* An object is an oriented based link diagram in the plane.
* A morphism from `D` to `D'` is a class of generic oriented link cobordisms in `ℝ³ × [0, 1]` from
  the link `R D` to the link `R D'`: compact oriented surfaces with boundary the first link at
  the time `0` and the second link at the time `1`, products near both ends, whose slices at all
  but finitely many times are links drawn by link diagrams.  Two such surfaces are the same
  morphism as soon as one is carried to the other, with its orientation, by a reparametrization of
  the time.
* The identity of `D` is the class of the product cobordism of the link `R D`.
* The composite of the classes of `S` from `D` to `D'` and of `T` from `D'` to `D''` is the class
  of the stack of `S` and `T`.

The star of a diagram plays no role in the morphisms.

See more: bar-natan-tangles-cobordisms p.29
See more: bar-natan-tangles-cobordisms p.55
See more: bar-natan-tangles-cobordisms p.29
Convention: the links above the diagrams are the argument `R`, at any height, not only near the plane; generic: all but finitely many time slices are links drawn by diagrams; time changes: increasing diffeomorphisms of the line fixed outside the unit interval; a stack puts its surfaces before and after `1 / 2`. -/
noncomputable def EmbeddedCob
    (R : ∀ D : BasedDiagram,
      {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) D.n //
        D.diagram.IsProjectionOf L}) :
    CategoryTheory.Cat.{0, 0} :=
  @CategoryTheory.Cat.of BasedDiagram
    { Hom := fun D D' =>
        Quot fun S S' : {S : LinkCobordism (R D).1 (R D').1 // S.IsGeneric} =>
          S.1.IsTimeChange S'.1
      id := fun D => Quot.mk _
        ⟨LinkCobordism.cylinder (R D).1, LinkCobordism.isGeneric_cylinder (R D).2⟩
      comp := fun f g => Quot.map₂ (fun S T => ⟨S.1.stack T.1, S.2.stack T.2⟩)
        (fun S _ _ h => h.stack_right S.1) (fun _ _ T h => h.stack_left T.1) f g
      id_comp := by
        rintro D D' ⟨S⟩
        refine Eq.symm (Quot.sound ?_)
        exact LinkCobordism.isTimeChange_cylinder_stack S.1
      comp_id := by
        rintro D D' ⟨S⟩
        refine Eq.symm (Quot.sound ?_)
        exact LinkCobordism.isTimeChange_stack_cylinder S.1
      assoc := by
        rintro D₀ D₁ D₂ D₃ ⟨S₁⟩ ⟨S₂⟩ ⟨S₃⟩
        refine Quot.sound ?_
        exact LinkCobordism.isTimeChange_stack_assoc S₁.1 S₂.1 S₃.1 }

open CategoryTheory in
/-- The morphism of `Knot.EmbeddedCob R` from `D` to `D'` given by a generic link cobordism from
the link `R D` to the link `R D'`: its class up to reparametrization of the time. -/
def EmbeddedCob.homMk
    {R : ∀ D : BasedDiagram,
      {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) D.n //
        D.diagram.IsProjectionOf L}}
    {D D' : EmbeddedCob R} (S : LinkCobordism (R D).1 (R D').1) (hS : S.IsGeneric) : D ⟶ D' :=
  Quot.mk _ ⟨S, hS⟩

end Knot
