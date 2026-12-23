import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Canon.Lemmas.FurtherNotions.InfinityCat.Generation
import Canon.Lemmas.Quasicategory.ReducedPointwise
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Functors with terminal values are commutative groups

A functor from pointed finite sets to an infinity-category all of whose values are terminal objects
is a commutative group object, the trivial group.

## Main results

* `ComplementaryLemmas.isSegalCommGroup_of_isHomTerminal`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace ComplementaryLemmas

/-- A cone of terminal objects with terminal apex is a limit cone. -/
theorem nonempty_isLimit_of_isTerminal {J C : Type*} [Category* J] [Category* C] {D : J ⥤ C}
    (c : Cone D) (h : Nonempty (IsTerminal c.pt)) (h' : ∀ j, Nonempty (IsTerminal (D.obj j))) :
    Nonempty (IsLimit c) :=
  ⟨{ lift := fun _ => h.some.from _
     fac := fun _ j => (h' j).some.hom_ext _ _
     uniq := fun _ _ _ => h.some.hom_ext _ _ }⟩

variable {X : SSet.{u}} [Quasicategory X]

/-- A terminal object of an infinity-category is terminal in the homotopy category. -/
theorem nonempty_isTerminal_hoObj {t : X _⦋0⦌} (ht : IsHomTerminal X t) :
    Nonempty (IsTerminal (hoObj t)) := by
  have h (Y : hoFunctor.obj X) : Nonempty (Unique (Y ⟶ hoObj t)) := by
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    obtain ⟨e⟩ := ((InfinityCat.isStronglyFinal_iff_isHomTerminal _).2 ht).nonempty_edge y
    have := FurtherNotions.Generation.subsingleton_hom_of_contractible (ht y)
    exact ⟨@Unique.mk' _ ⟨Truncated.HomotopyCategory.homMk e.toTruncated⟩ this⟩
  exact ⟨@IsTerminal.ofUnique _ _ _ fun Y => (h Y).some⟩

/-- The constant functor at a terminal object is terminal. -/
theorem isHomTerminal_curry_snd (K : SSet.{u}) {t : X _⦋0⦌} (ht : IsHomTerminal X t) :
    IsHomTerminal ((ihom K).obj X) ((curry (snd K X)).app _ t) :=
  (isHomTerminal_ihom_iff ht _).2 fun k => by
    rw [homOfVertex_curry_app, lift_snd, InitialVertex.const_app_zero]
    exact ht

/-- **A functor with terminal values is a commutative group.** -/
theorem isSegalCommGroup_of_isHomTerminal {M : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ X}
    (hM : ∀ v, IsHomTerminal X (M.app _ v)) : IsSegalCommGroup M :=
  ⟨fun _ K => nonempty_isLimit_of_isTerminal _
      (nonempty_isTerminal_hoObj (isHomTerminal_curry_snd K (hM _))) fun _ =>
        nonempty_isTerminal_hoObj (isHomTerminal_curry_snd K (hM _)),
    nonempty_isLimit_of_isTerminal _ (nonempty_isTerminal_hoObj (hM _)) fun ⟨j⟩ => by
      cases j <;> exact nonempty_isTerminal_hoObj (hM _)⟩

end ComplementaryLemmas
