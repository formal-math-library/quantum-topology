/-
Braided functors into full monoidal subcategories.
-/
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Braided functors into full monoidal subcategories

A braided functor with values in a monoidal property of objects factors through the full
subcategory, and two braided functors into the subcategory are isomorphic if they become so in
the ambient category.

## Main results

* `CategoryTheory.BraidedFunctor.lift`: the factorisation, `liftCompIso` its isomorphism with
  the given functor.
* `CategoryTheory.BraidedFunctor.nonempty_iso_of_comp_ι`: the second statement.
-/

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  (P : ObjectProperty D) [P.IsMonoidal]

namespace BraidedFunctor

/-- The inclusion of a full monoidal subcategory, as postcomposition on braided functors. -/
abbrev compι (F : BraidedFunctor C P.FullSubcategory) : BraidedFunctor C D :=
  { toFunctor := F.toFunctor ⋙ P.ι }

variable {P}

/-- The monoidal structure of the factorisation through a full monoidal subcategory. -/
@[instance_reducible]
def liftMonoidal (F : C ⥤ D) [F.Monoidal] (h : ∀ X, P (F.obj X)) : (P.lift F h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := P.isoMk (Functor.Monoidal.εIso F)
      μIso := fun X Y => P.isoMk (Functor.Monoidal.μIso F X Y)
      μIso_hom_natural_left := fun f X => P.hom_ext (Functor.LaxMonoidal.μ_natural_left F f X)
      μIso_hom_natural_right := fun X f => P.hom_ext (Functor.LaxMonoidal.μ_natural_right F X f)
      associativity := fun X Y Z => P.hom_ext (Functor.LaxMonoidal.associativity F X Y Z)
      left_unitality := fun X => P.hom_ext (Functor.LaxMonoidal.left_unitality F X)
      right_unitality := fun X => P.hom_ext (Functor.LaxMonoidal.right_unitality F X) }

/-- A braided functor with values in `P`, as a braided functor to the full subcategory. -/
def lift (F : BraidedFunctor C D) (h : ∀ X, P (F.obj X)) : BraidedFunctor C P.FullSubcategory :=
  letI := liftMonoidal (P := P) F.toFunctor h
  { toFunctor := P.lift F.toFunctor h
    braided :=
      { toMonoidal := this
        braided := fun X Y => P.hom_ext (F.braided.braided X Y) } }

/-- The factorisation followed by the inclusion is the given functor. -/
theorem nonempty_lift_compι_iso (F : BraidedFunctor C D) (h : ∀ X, P (F.obj X)) :
    Nonempty (compι P (lift F h) ≅ F) := by
  let i : (compι P (lift F h)).toFunctor ≅ F.toFunctor := Iso.refl _
  have : NatTrans.IsMonoidal i.hom :=
    ⟨by
        show (𝟙 _ ≫ ε F.toFunctor) ≫ 𝟙 _ = ε F.toFunctor
        simp,
      fun X Y => by
        show (𝟙 _ ≫ μ F.toFunctor X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F.toFunctor X Y
        simp⟩
  exact ⟨isoMk i⟩

/-- Braided functors into a full subcategory which are isomorphic in the ambient category are
isomorphic. -/
theorem nonempty_iso_of_comp_ι {F G : BraidedFunctor C P.FullSubcategory}
    (e : compι P F ≅ compι P G) : Nonempty (F ≅ G) := by
  let i : F.toFunctor ≅ G.toFunctor :=
    NatIso.ofComponents
      (fun X => P.fullyFaithfulι.preimageIso
        { hom := e.hom.hom.app X
          inv := e.inv.hom.app X
          hom_inv_id := congrArg (fun t => NatTrans.app t X) (congrArg Hom.hom e.hom_inv_id)
          inv_hom_id := congrArg (fun t => NatTrans.app t X) (congrArg Hom.hom e.inv_hom_id) })
      (fun f => P.hom_ext (e.hom.hom.naturality f))
  have hm := e.hom.isMonoidal
  have : NatTrans.IsMonoidal i.hom :=
    ⟨P.hom_ext (by
      have h := hm.unit
      simp only [Functor.comp_obj, comp_ε, ObjectProperty.ι_ε] at h
      simp only [Category.id_comp] at h
      exact h),
      fun X Y => P.hom_ext (by
      have h := hm.tensor X Y
      simp only [Functor.comp_obj, comp_μ, ObjectProperty.ι_μ] at h
      simp only [Category.id_comp] at h
      exact h)⟩
  exact ⟨isoMk i⟩

end BraidedFunctor

end CategoryTheory
