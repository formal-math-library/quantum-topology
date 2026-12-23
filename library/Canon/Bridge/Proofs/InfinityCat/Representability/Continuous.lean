import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.InfinityCat.PreservesLimits
import Canon.InfinityCat.Representable
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Bridge.Proofs.InfinityCat.Representability.SpacesOpposite
import Canon.Lemmas.InfinityCat.PreservesLimitsOp
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Canon.Lemmas.InfinityCat.Transport.UliftColimit
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.Quasicategory.LeftExactCone

/-!
# Continuous presheaves on presentable infinity-categories are representable

A functor to spaces on the opposite of a presentable infinity-category that preserves small limits
has an opposite that preserves small colimits.  So the objects over the point along this opposite
have a final vertex, and its edge is a universal element.

See more: Lurie, *Higher topos theory*, Proposition 5.5.2.2.

## Main results

* `InfinityCat.isRepresentable_of_preservesSmallLimits`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D X Y : SSet.{u}}

/-- Presentability passes along equalities. -/
theorem IsPresentable.of_eq [Quasicategory X] [Quasicategory Y] (h : X = Y)
    (hX : IsPresentable.{w} X) : IsPresentable.{w} Y := by
  subst h
  exact hX

/-- A functor out of the opposite of a presentable infinity-category that preserves small limits,
into a quasicategory whose opposite has small fillers, has an initial vertex under every
object. -/
theorem exists_isStronglyInitial_underObjects_of_preservesSmallLimits [Quasicategory C]
    [Quasicategory D] (hC : IsPresentable.{w} C) (hD : HasSmallFillers.{w} D.op)
    {F : C.op ⟶ D} (hF : PreservesSmallLimits.{w} F) (d : D _⦋0⦌) :
    ∃ v : (underObjects F d) _⦋0⦌, IsStronglyInitial v := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory C.op.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory D.op := SSet.JoyalHorn.quasicategory_op
  refine exists_isStronglyInitial_underObjects F d ?_
  exact exists_isStronglyFinal_overObjects (hC.of_eq (LeftExactCone.op_op C).symm) hD _
    ((preservesSmallColimits_iff _).1 (preservesSmallColimits_opFunctor_map hF)) _

/-- **A presheaf of spaces on a presentable infinity-category that carries small colimits to
limits is representable.** -/
theorem isRepresentable_of_preservesSmallLimits {C : SSet.{max (w + 1) u}} [Quasicategory C]
    (hC : IsPresentable.{w} C)
    {F : C.op ⟶ SSet.uliftFunctor.{u, w + 1}.obj SSet.infinityCategoryOfSpaces.{w}}
    (hF : PreservesSmallLimits.{w} F) : IsRepresentable.{w, u} F := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory SSet.infinityCategoryOfSpaces.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  obtain ⟨x', hx'⟩ := exists_isStronglyInitial_underObjects_of_preservesSmallLimits
    (D := SSet.uliftFunctor.{u, w + 1}.obj SSet.infinityCategoryOfSpaces.{w}) hC
    (hasSmallFillers_of_hasSmallSimplices (hasSmallSimplices_simplicialNerve _).ulift.op) hF
    (ULift.up SSet.kanComplexNerve.point)
  obtain ⟨x, η, rfl⟩ := underObjects.exists_ofEdge_eq x'
  exact ⟨x, η, underObjects.isUniversalArrow_of_isStronglyInitial hx'⟩

end InfinityCat
