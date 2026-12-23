import Canon.InfinityCat.FullSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Full subcategories and parts of nerves

A fully faithful functor that is injective on objects identifies the nerve of its source with the
part of the nerve of its target on the values of the functor.

## Main definitions

* `InfinityCat.nervePartIso`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

variable {J : Type} [Category.{0} J] {D : Type u} [Category.{0} D] (e : J ⥤ D)
  {P : Set ((nerve D : SSet.{u}) _⦋0⦌)}
  (hP : ∀ v, v ∈ P ↔ ∃ j, v = ComposableArrows.mk₀ (e.obj j))

/-- The nerve of a functor with values in a part. -/
def nerveToPart : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⟶ (fullSubcomplex (nerve D) P : SSet.{u})
    where
  app _ := ↾fun x => ⟨(x.down ⋙ e : ComposableArrows D _),
    fun v => (hP _).2 ⟨x.down.obj (v.toOrderHom 0), ComposableArrows.ext₀ rfl⟩⟩

/-- The map to the part is bijective for fully faithful functors that are injective on objects. -/
theorem bijective_nerveToPart_app [e.Full] [e.Faithful] (he : Function.Injective e.obj)
    (m : SimplexCategoryᵒᵖ) : Function.Bijective ((nerveToPart e hP).app m) := by
  constructor
  · intro x y h
    have h' : x.down ⋙ e = y.down ⋙ e := congrArg Subtype.val h
    refine ULift.ext _ _ (CategoryTheory.Functor.ext (fun i => he (Functor.congr_obj h' i))
      fun i j f => e.map_injective ?_)
    simp only [Functor.map_comp, eqToHom_map]
    exact Functor.congr_hom h' f
  · intro y
    let z : ComposableArrows D m.unop.len := y.1
    have hz : ∀ i, ∃ j, e.obj j = z.obj i := fun i =>
      ((hP _).1 (y.2 (SimplexCategory.const ⦋0⦌ m.unop i))).imp
        fun _ h => (congrArg (fun v : ComposableArrows D 0 => v.obj 0) h).symm
    choose s hs using hz
    let F : ComposableArrows J m.unop.len :=
      { obj := s
        map := fun {i j} f => e.preimage (eqToHom (hs i) ≫ z.map f ≫ eqToHom (hs j).symm)
        map_id := fun i => e.map_injective (by simp)
        map_comp := fun f g => e.map_injective (by simp) }
    exact ⟨ULift.up F, Subtype.ext (CategoryTheory.Functor.ext hs fun i j f => e.map_preimage _)⟩

/-- **A fully faithful functor that is injective on objects identifies the nerve of its source with
the part on its values.** -/
def nervePartIso [e.Full] [e.Faithful] (he : Function.Injective e.obj) :
    SSet.uliftFunctor.{u, 0}.obj (nerve J) ≅ (fullSubcomplex (nerve D) P : SSet.{u}) :=
  have : ∀ m, IsIso ((nerveToPart e hP).app m) :=
    fun m => (isIso_iff_bijective _).2 (bijective_nerveToPart_app e hP he m)
  have : IsIso (nerveToPart e hP) := NatIso.isIso_of_isIso_app _
  asIso (nerveToPart e hP)

end InfinityCat

end
