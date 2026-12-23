import Canon.CobordismSingularities.Test.Proofs.Deformations

/-!
# Maps onto the collared bordisms with supported boundary

A map of simplicial sets into a level of the bordisms with free boundary that is injective and
whose image consists of the bordisms with an exact collar and a boundary supported on the even
positions is a weak equivalence, since the inclusion of these bordisms is one.

## Main results

* `CobordismSingularities.Test.isWeakEquivalence_of_range_collaredSupported`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow CobordismLow.Local
  CobordismProgram CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Test

variable {n d : ℕ}

/-- **An injective map onto the bordisms with exact collars and supported boundaries is a weak
equivalence.** -/
theorem isWeakEquivalence_of_range_collaredSupported {a : Index d} {A : SSet.{0}}
    (F : A ⟶ (bdryDiagram n d).obj a) (hinj : ∀ L, Function.Injective (F.app L))
    (hrange : ∀ L, Set.range (F.app L) =
      ((Local.Sub.inter (collaredSub n d) (supportedSub n d)).set a).obj L) :
    IsWeakEquivalence F := by
  let S := (Local.Sub.inter (collaredSub n d) (supportedSub n d)).set a
  let F' : A ⟶ (S : SSet.{0}) := SSet.Subcomplex.lift F (by
    rintro L _ ⟨x, rfl⟩
    exact (hrange L).le ⟨x, rfl⟩)
  have : ∀ L, IsIso (F'.app L) := fun L => by
    refine (isIso_iff_bijective _).2 ⟨fun x y h => hinj L (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := (hrange L).ge y.2
    exact ⟨x, Subtype.ext hx⟩
  have : IsIso F' := NatIso.isIso_of_isIso_app F'
  exact (isWeakEquivalence_of_isIso F').comp (isWeakEquivalence_collaredSupported_ι n d a)

end CobordismSingularities.Test
