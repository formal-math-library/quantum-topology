import Canon.AlgebraicTopology.HomotopyColimit.Coherent
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.SetTheory.Cardinal.Basic

open CategoryTheory MorphismProperty HomotopicalAlgebra

namespace RigidificationWidening

/-- `Type` with the isomorphisms (the bijections) as its weak equivalences.

See more: Dugger, A primer on homotopy colimits, Example 15.2, unnumbered definition, p. 66.
Catalogue: ht-def-rigidification. -/
abbrev typeIsoWeakEquivalences : CategoryWithWeakEquivalences Type := ⟨isomorphisms _⟩

attribute [local instance] typeIsoWeakEquivalences

/-- The diagram `Type ⥤ Ho(Type)` indexed by the large category `Type`: the localisation functor
of `Type` at the bijections. It is neither constant nor indexed by a discrete category.

See more: Dugger, A primer on homotopy colimits, Example 15.2, unnumbered definition, p. 66.
Catalogue: ht-def-rigidification. -/
noncomputable abbrev largeDiagram : Type ⥤ (weakEquivalences Type).Localization :=
  (weakEquivalences Type).Q

/-- A rigidification outside Dugger's regime: the diagram `largeDiagram`, indexed by the
category `Type` (not small), in the homotopy category of `M = Type` with the bijections as weak
equivalences (not `Top*`), is rigidified by the honest diagram `𝟭 Type`; the identification is
the identity of `𝟭 Type ⋙ Q`, read through the factorisation of the comparison functor.
See more: Dugger, A primer on homotopy colimits, Example 15.2, unnumbered definition, p. 66.
Catalogue: ht-def-rigidification. -/
noncomputable def largeRigidification : Rigidification largeDiagram where
  diagram := 𝟭 Type
  iso := eqToIso (Functor.congr_obj (show DiagramHomotopyCategory.Q Type Type ⋙
      DiagramHomotopyCategory.comparison Type Type =
        (Functor.whiskeringRight Type Type _).obj (weakEquivalences Type).Q from
      Localization.Construction.fac _ _) (𝟭 Type)) ≪≫ Functor.leftUnitor _

/-- The rigidification `largeRigidification` is evaluated at the object `Bool` of the index:
its honest diagram sends `Bool` to `Bool`.
See more: Dugger, A primer on homotopy colimits, Example 15.2, unnumbered definition, p. 66.
Catalogue: ht-def-rigidification. -/
theorem largeRigidification_diagram_obj : largeRigidification.diagram.obj Bool = Bool :=
  rfl

/-- The index category `Type` of `largeRigidification` is not small: its objects do not form a
set of the universe of the hom-sets of `M = Type`. This negates Dugger's assumption that `I` is
small.
See more: Dugger, A primer on homotopy colimits, Example 15.2, unnumbered definition, p. 66.
Catalogue: ht-def-rigidification. -/
theorem not_small_index : ¬ Small.{0} Type :=
  not_small_type

/-- The index category `Type` of `largeRigidification` is not even essentially small: its
isomorphism classes map onto the cardinals, which do not form a small type.
See more: Dugger, A primer on homotopy colimits, Example 15.2, unnumbered definition, p. 66.
Catalogue: ht-def-rigidification. -/
theorem not_essentiallySmall_index : ¬ EssentiallySmall.{0} Type := by
  intro h
  have hs : Small.{0} (Skeleton Type) := ((essentiallySmall_iff Type).1 h).1
  have hsurj : Function.Surjective
      (fun s : Skeleton Type ↦ Cardinal.mk ((fromSkeleton Type).obj s)) := by
    intro c
    refine Cardinal.inductionOn c fun α ↦ ?_
    exact ⟨toSkeleton α, Cardinal.mk_congr (fromSkeletonToSkeletonIso α).toEquiv⟩
  exact not_small_cardinal.{0, 0} (small_of_surjective hsurj)

end RigidificationWidening
