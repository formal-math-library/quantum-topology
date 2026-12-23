import Canon.Lemmas.CategoryTheory.Bicategory.CoreInclusion
import Canon.Lemmas.StatementNotions.CentralTransformation
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# The universal property of the underlying groupoids of a pseudofunctor

Every transformation from a groupoid-valued pseudofunctor factors through the underlying groupoids
of its target, in one way up to a unique isomorphism.

## Main definitions

* `SatakeTheory.coreLift`: the factorisation of a transformation.

## Main results

* `SatakeTheory.coreLiftComp`: the factorisation gives the transformation back.
* `SatakeTheory.existsUnique_iso_core`: factorisations are unique.
* `SatakeTheory.coreLocallyDiscrete_isEquivalentTo_iff`: a pseudofunctor is equivalent to its
  underlying groupoids if and only if it is groupoid-valued.
-/

open CategoryTheory Bicategory StatementNotions.CentralTransformation
open scoped Pseudofunctor.StrongTrans

universe w v v' u u'

noncomputable section

namespace SatakeTheory

variable {B : Type u} [Bicategory.{w, v} B] [IsLocallyDiscrete B] {Φ Ψ : B ⥤ᵖ Cat.{v', u'}}

/-- A transformation from a groupoid-valued pseudofunctor lands in the underlying groupoids. -/
def coreLift (η : Ψ ⟶ Φ) (h : ∀ b, IsGroupoid (Ψ.obj b)) : Ψ ⟶ Φ.coreLocallyDiscrete where
  app b := Functor.toCatHom
    { obj x := ⟨(η.app b).toFunctor.obj x⟩
      map φ := ⟨(η.app b).toFunctor.mapIso (have := h b; asIso φ)⟩
      map_id x := Core.hom_ext ((η.app b).toFunctor.map_id x)
      map_comp φ ψ := Core.hom_ext ((η.app b).toFunctor.map_comp φ ψ) }
  naturality {a b} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => Core.isoMk ((Cat.Hom.toNatIso (η.naturality f)).app x))
    fun φ => Core.hom_ext ((η.naturality f).hom.toNatTrans.naturality φ))
  naturality_naturality {a b f g} θ := by
    obtain rfl := obj_ext_of_isDiscrete θ
    obtain rfl : θ = 𝟙 f := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact ((congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm
  naturality_id a := by
    apply Cat.Hom₂.ext
    ext M
    apply Core.hom_ext
    exact congrArg (fun t => t.toNatTrans.app M) (η.naturality_id a)
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    ext M
    apply Core.hom_ext
    exact congrArg (fun t => t.toNatTrans.app M) (η.naturality_comp f g)

/-- The factorisation gives the transformation back. -/
def coreLiftComp (η : Ψ ⟶ Φ) (h : ∀ b, IsGroupoid (Ψ.obj b)) : coreLift η h ≫ coreInclusion Φ ≅ η :=
  Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun φ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)) fun {a b} f => by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    show 𝟙 _ ≫ (η.naturality f).hom.toNatTrans.app x =
      (𝟙 _ ≫ (η.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (Φ.map f).toFunctor.map (𝟙 _)
    simp

/-- Factorisations through the underlying groupoids are unique, up to a unique isomorphism. -/
theorem existsUnique_iso_core (θ θ' : Ψ ⟶ Φ.coreLocallyDiscrete)
    (e : θ ≫ coreInclusion Φ ≅ θ' ≫ coreInclusion Φ) :
    ∃! e' : θ ≅ θ', whiskerRightIso e' (coreInclusion Φ) = e := by
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun b => Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => Core.isoMk ((Cat.Hom.toNatIso (appIso e b)).app x)) fun φ => Core.hom_ext
      ((e.hom.as.app b).toNatTrans.naturality φ))) fun {a b} f => ?_, ?_, fun e' he' => ?_⟩
  · apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply Core.hom_ext
    have h : (appIso e b).hom.toNatTrans.app _ ≫ 𝟙 _ ≫
        ((θ'.naturality f).hom.toNatTrans.app x).iso.hom ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
          (𝟙 _ ≫ ((θ.naturality f).hom.toNatTrans.app x).iso.hom ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
            (Φ.map f).toFunctor.map ((appIso e a).hom.toNatTrans.app x) :=
      congrArg (fun t => t.toNatTrans.app x) (e.hom.as.naturality f)
    simp only [Category.id_comp, Category.comp_id] at h
    exact (congrArg (_ ≫ ·) (Category.comp_id _).symm).trans h
  · ext b
    rfl
  · ext b x
    apply Core.hom_ext
    exact congrArg (fun t => (t.hom.as.app b).toNatTrans.app x) he'

/-- A pseudofunctor is equivalent to its underlying groupoids if and only if it is
groupoid-valued. -/
theorem coreLocallyDiscrete_isEquivalentTo_iff :
    Φ.coreLocallyDiscrete.IsEquivalentTo Φ ↔ ∀ b, IsGroupoid (Φ.obj b) := by
  refine ⟨fun ⟨θ, hθ⟩ b => ?_, fun _ => ⟨coreInclusion Φ, isEquivalence_coreInclusion Φ⟩⟩
  let E : Core (Φ.obj b) ⥤ Φ.obj b := (θ.app b).toFunctor
  have : E.IsEquivalence := hθ b
  exact isGroupoid_of_reflects_iso E.inv

end SatakeTheory

end
