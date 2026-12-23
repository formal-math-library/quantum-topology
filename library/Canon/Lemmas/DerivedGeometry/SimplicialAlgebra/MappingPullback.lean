import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.PowerLifting
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Mapping objects out of a pushout of simplicial algebras

A simplex of a mapping object is a family of maps of the levels, so the mapping objects out of a
pushout of simplicial algebras form a pullback square.

## Main results

* `DerivedGeometry.SimplicialAlgebra.isPullback_eHomWhiskerRight`.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory Limits

noncomputable section

namespace DerivedGeometry.SimplicialAlgebra

variable {k : Type u} [CommRing k] {A B C D : SimplicialObject (CommAlgCat.{u} k)} {i : A ⟶ B}
  {f : A ⟶ C} {p : B ⟶ D} {q : C ⟶ D}

/-- **Mapping objects out of a pushout form a pullback square.** -/
theorem isPullback_eHomWhiskerRight (h : IsPushout i f p q)
    (T : SimplicialObject (CommAlgCat.{u} k)) :
    IsPullback (eHomWhiskerRight SSet p T) (eHomWhiskerRight SSet q T)
      (eHomWhiskerRight SSet i T) (eHomWhiskerRight SSet f T) := by
  refine IsPullback.of_forall_isPullback_app fun m => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext x
    refine Functor.functorHom_ext fun l θ => ?_
    change i.app l ≫ p.app l ≫ x.app l θ = f.app l ≫ q.app l ≫ x.app l θ
    rw [← NatTrans.comp_app_assoc, h.w, NatTrans.comp_app_assoc]
  · intro x y hxy
    refine Functor.functorHom_ext fun l θ => ?_
    exact (h.map ((evaluation _ (CommAlgCat.{u} k)).obj l)).hom_ext
      (Functor.HomObj.congr_app hxy.1 l θ) (Functor.HomObj.congr_app hxy.2 l θ)
  · intro b c hbc
    have hl := fun l θ => Functor.HomObj.congr_app hbc l θ
    let d := fun (l : SimplexCategoryᵒᵖ) θ =>
      (h.map ((evaluation _ (CommAlgCat.{u} k)).obj l)).desc (b.app l θ) (c.app l θ) (hl l θ)
    have hp : ∀ l θ, p.app l ≫ d l θ = b.app l θ := fun l θ => IsPushout.inl_desc _ _ _ _
    have hq : ∀ l θ, q.app l ≫ d l θ = c.app l θ := fun l θ => IsPushout.inr_desc _ _ _ _
    let x : (sHom D T).obj m :=
      { app := d
        naturality := fun {l l'} ρ θ => by
          refine (h.map ((evaluation _ (CommAlgCat.{u} k)).obj l)).hom_ext ?_ ?_
          · change p.app l ≫ D.map ρ ≫ d l' _ = p.app l ≫ d l θ ≫ T.map ρ
            rw [← NatTrans.naturality_assoc, hp, reassoc_of% hp l θ]
            exact b.naturality ρ θ
          · change q.app l ≫ D.map ρ ≫ d l' _ = q.app l ≫ d l θ ≫ T.map ρ
            rw [← NatTrans.naturality_assoc, hq, reassoc_of% hq l θ]
            exact c.naturality ρ θ }
    exact ⟨x, Functor.functorHom_ext hp, Functor.functorHom_ext hq⟩

end DerivedGeometry.SimplicialAlgebra
