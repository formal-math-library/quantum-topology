import Canon.Lemmas.ComplementaryLemmas.Quasicategory.DiscreteGroup
import Canon.Lemmas.FurtherTheory.AnimatedColimits.Limits
import Mathlib.CategoryTheory.Limits.FintypeCat

/-!
# Finite groups and functors on finite sets

A functor from sets to spaces that preserves products of finite sets, up to homotopy, takes the
powers of a finite abelian group to a commutative group object.

## Main definitions and results

* `ComplementaryLemmas.AlgebraCoproducts.finitePowers`: the powers of a finite monoid.
* `ComplementaryLemmas.AlgebraCoproducts.isSegalCommGroup_finitePowers`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.DiscreteDiagram
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.AlgebraCoproducts

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- In spaces a product in the homotopy category is a product. -/
theorem isProductCone_of_isLimit {ι : Type} [Finite ι]
    {F : Discrete ι ⥤ hoFunctor.obj infinityCategoryOfSpaces.{u}} {c : Cone F} (hc : IsLimit c) :
    IsProductCone c := by
  refine cone_induction (motive := fun c => Nonempty (IsLimit c) → IsProductCone c)
    (fun {x a} e hc => ?_) c ⟨hc⟩
  obtain ⟨h, h₀, h₁, hh⟩ := exists_cone fun s : ULift.{u + 1} ι => e s.down
  obtain ⟨k, y, k₁, k₀, hk⟩ := FurtherTheory.AnimatedColimits.exists_isFinalCone_spaces
    (L := sset (ULift.{u + 1} ι)) (fun _ => inferInstanceAs (Small.{u} (ULift.{u + 1} ι)))
    (hom fun s => a s.down)
  refine (isProductCone_edgeFan_iff_isFinalCone h₀ h₁ hh).2
    (isFinalCone_of_isHomotopyProduct hh ?_ k₁ k₀ hk)
  exact fun w =>
    (EquivLike.comp_bijective _ (Equiv.piCongrLeft' _ Equiv.ulift.symm)).2
      ((nonempty_isLimit_iff_bijective _).1 hc (HomotopyCategory.mk w))

variable (M : Type u) [AddCommMonoid M] [Finite M]

/-- The powers of a finite commutative monoid are finite sets. -/
def finitePowers : FinBasedSet.Skel ⥤ FintypeCat.{u} :=
  ObjectProperty.lift _ (powers M) fun n => inferInstanceAs (Finite (Fin n → M))

variable {M : Type u} {H : nerve (Type u) ⟶ infinityCategoryOfSpaces.{u}}
  [Limits.PreservesFiniteProducts
    (FintypeCat.incl ⋙ nerveToHomotopyCategory _ ⋙ (hoFunctor.map H).toFunctor)]

/-- **A finite abelian group and a functor on finite sets that preserves products give a
commutative group object.** -/
theorem isSegalCommGroup_finitePowers [AddCommGroup M] [Finite M] :
    IsSegalCommGroup (segalNerve (powers M) ≫ H) := by
  let E := FintypeCat.incl ⋙ nerveToHomotopyCategory _ ⋙ (hoFunctor.map H).toFunctor
  have hE : segalDiagram (segalNerve (powers M) ≫ H) = finitePowers M ⋙ E :=
    segalDiagram_segalNerve_comp.{u, u + 1} (powers M) H
  refine ⟨fun n => ?_, ?_⟩
  · rw [hE]
    obtain ⟨h⟩ := nonempty_isLimit_powers (A := M) n
    have h' : IsLimit ((finitePowers M).mapCone
      (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n))) :=
      isLimitOfReflects FintypeCat.incl h
    exact isProductCone_of_isLimit (isLimitOfPreserves E h')
  · rw [IsGrouplike, hE]
    obtain ⟨h⟩ := nonempty_isLimit_powers_fold (A := M)
    have h' : IsLimit (BinaryFan.mk ((finitePowers M).map (FinBasedSet.rho 2 0))
        ((finitePowers M).map (FinBasedSet.fold 2))) :=
      isLimitOfReflectsOfMapIsLimit FintypeCat.incl _ _ h
    exact ⟨mapIsLimitOfPreservesOfIsLimit E _ _ h'⟩

end ComplementaryLemmas.AlgebraCoproducts
