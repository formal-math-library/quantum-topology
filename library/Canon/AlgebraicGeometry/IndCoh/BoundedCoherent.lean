import Canon.Algebra.PDG.GrothendieckGroup
import Canon.AlgebraicGeometry.IndCoh.EventuallyCoconnective

/-!
# Bounded coherent complexes, in terms of a triangulated category

On a noetherian scheme, or a noetherian derived scheme, the complexes with bounded and coherent
cohomology can be recognised inside the triangulated category of all complexes with quasi-coherent
cohomology: they are bounded below and approximated by compact objects.  Here degrees are counted
with the objects that one compact generator generates under extensions, cones and coproducts.

See more: A. Neeman, *Triangulated categories with a single compact generator and a Brown
representability theorem*.

## Main definitions

* `ComplementaryLemmas.IsSingleCompactGenerator G`: the object `G` is a compact generator.
* `ComplementaryLemmas.IsInDegreesLE G n X`: `X` lies in degrees at most `n`, as counted with `G`.
* `ComplementaryLemmas.isBoundedPseudoCoherent C`: the bounded objects approximated by compact ones.
-/

universe w v u

open CategoryTheory Limits Pretriangulated Triangulated

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The object `G` is a *compact generator*: it is compact, and an object to which all shifts of
`G` have only the zero map is zero. -/
structure IsSingleCompactGenerator (G : C) : Prop where
  isCompact : PDG.IsCompact.{w} G
  isZero (X : C) (h : ∀ (n : ℤ) (f : G⟦n⟧ ⟶ X), f = 0) : IsZero X

/-- The object `X` lies in degrees at most `n`, as counted with `G`: its shift by `n` is obtained
from `G` by extensions, cones and coproducts. -/
def IsInDegreesLE (G : C) (n : ℤ) (X : C) : Prop :=
  TStructure.generatedConnective.{w} (fun Y => Nonempty (Y ≅ G)) (X⟦n⟧)

variable (C) in
/-- The bounded objects of `C` that are approximated by compact ones, with degrees counted with a
compact generator.  In the category of complexes with quasi-coherent cohomology on a noetherian
scheme these are the complexes with bounded coherent cohomology.

Such an object `F` is bounded below: for some `n` it receives only zero maps from the objects in
degrees at most `n`.  And for every `n` a compact object maps to `F` with a cone in degrees at most
`n`. -/
def isBoundedPseudoCoherent : ObjectProperty C := fun F =>
  ∃ G : C, IsSingleCompactGenerator.{w} G ∧
    (∃ n : ℤ, ∀ (X : C) (f : X ⟶ F), IsInDegreesLE.{w} G n X → f = 0) ∧
    ∀ n : ℤ, ∃ (E X : C) (f : E ⟶ F) (g : F ⟶ X) (h : X ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C ∧ PDG.IsCompact.{w} E ∧ IsInDegreesLE.{w} G n X

end ComplementaryLemmas
