import Canon.CategoryTheory.Bicategory.PseudofunctorCore
import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-!
# Transformations of cores and of full subfunctors

A transformation of category-valued pseudofunctors restricts to full subfunctors whose objects it
respects, and to the cores.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.restrictProperty`,
  `CategoryTheory.Pseudofunctor.StrongTrans.mapCore`.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Bicategory

universe w v v' u u'

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [IsLocallyDiscrete B] {Φ Ψ : B ⥤ᵖ Cat.{v', u'}}
  (R : StrongTrans Φ Ψ)

section

variable {P : Φ.ObjectProperty} {Q : Ψ.ObjectProperty} [P.IsClosedUnderMapObj]
  [Q.IsClosedUnderMapObj] (h : ∀ b M, P.prop b M → Q.prop b ((R.app b).toFunctor.obj M))

/-- The restriction of a transformation to full subfunctors. -/
def restrictProperty : StrongTrans P.fullsubcategory Q.fullsubcategory where
  app b := ((Q.prop b).lift ((P.prop b).ι ⋙ (R.app b).toFunctor) fun M => h b M.1 M.2).toCatHom
  naturality {a b} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun M => (Q.prop b).isoMk ((Cat.Hom.toNatIso (R.naturality f)).app M.1))
    fun φ => ObjectProperty.hom_ext _ ((R.naturality f).hom.toNatTrans.naturality φ.hom))
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact ((congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm
  naturality_id a := by
    apply Cat.Hom₂.ext
    ext M
    apply ObjectProperty.hom_ext
    exact congrArg (fun t => t.toNatTrans.app M.1) (R.naturality_id a)
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    ext M
    apply ObjectProperty.hom_ext
    exact congrArg (fun t => t.toNatTrans.app M.1) (R.naturality_comp f g)

end

/-- The transformation of the cores. -/
def mapCore : StrongTrans Φ.coreLocallyDiscrete Ψ.coreLocallyDiscrete where
  app b := (R.app b).toFunctor.core.toCatHom
  naturality {a b} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun M => CategoryTheory.Core.isoMk ((Cat.Hom.toNatIso (R.naturality f)).app M.of))
    fun φ => CategoryTheory.Core.hom_ext ((R.naturality f).hom.toNatTrans.naturality φ.iso.hom))
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact ((congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm
  naturality_id a := by
    apply Cat.Hom₂.ext
    ext M
    apply CategoryTheory.Core.hom_ext
    exact congrArg (fun t => t.toNatTrans.app M.of) (R.naturality_id a)
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    ext M
    apply CategoryTheory.Core.hom_ext
    exact congrArg (fun t => t.toNatTrans.app M.of) (R.naturality_comp f g)

end CategoryTheory.Pseudofunctor.StrongTrans
