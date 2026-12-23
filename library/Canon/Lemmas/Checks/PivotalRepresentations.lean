import Canon.Hopf.FDRep.Pivotal
import Canon.RingTheory.HopfAlgebra.Representation.Pivotal

/-!
# The pivotal structure of a pivotal element, in both categories of representations

The finite-dimensional representations of a Hopf algebra `U` over a field `k` are the objects of
`HopfAlgebra.FDRep k U` and of `Hopf.FDRep k U`, two equivalent categories. A pivotal element of
`U` gives a pivotal structure on each of them, `HopfAlgebra.FDRep.pivotalStructure` and
`Hopf.FDRep.pivotalCategory`. A representation has the same dual in both categories, and the two
structures have the same isomorphism from it to its double dual.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace Checks.PivotalRepresentations

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- A representation has the same dual in both categories of representations. -/
theorem rightDual_eq (X : HopfAlgebra.FDRep k U) :
    (⟨(Xᘁ).carrier, (Xᘁ).ρ⟩ : Hopf.FDRep k U) = (⟨X.carrier, X.ρ⟩ : Hopf.FDRep k U)ᘁ :=
  rfl

/-- The two pivotal structures that a pivotal element gives have the same isomorphism from a
representation to its double dual. -/
theorem pivotalCategory_pivotalIso_eq {a : U} (ha : Hopf.IsPivotalElem k a)
    {g : HopfAlgebra.PivotalElement k U} (hg : g.val = a) (X : HopfAlgebra.FDRep k U) :
    ((Hopf.FDRep.pivotalCategory ha).pivotalIso ⟨X.carrier, X.ρ⟩).hom.1 =
      ((HopfAlgebra.FDRep.pivotalStructure g).iso X).hom.toLinearMap := by
  subst hg
  rfl

end Checks.PivotalRepresentations
