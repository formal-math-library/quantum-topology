import Canon.HigherFusion.Ribbon.Proofs.LoopInduction
import Canon.HigherFusion.Ribbon.Proofs.LoopLift
import Canon.Lemmas.HigherFusion.Ribbon.SectionRestriction

/-!
# Loops with lifts

The constant loop has lifts and so does a product of loops that have them.

## Main results

* `HigherFusion.hasLoopLift_one`, `HigherFusion.hasLoopLift_mul`
* `HigherFusion.isLoopLift_mul`: the lift of a product.
-/

universe w v u

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

namespace Conjugate

variable {C : Type*} [Category C] {x y z x' y' : C}

/-- An equality is conjugate to an identity. -/
theorem eqToHom_id (h : x = y) : Conjugate (eqToHom h) (𝟙 x) := by
  subst h
  exact refl _

end Conjugate

namespace PseudoSection

variable {D : Type} [SmallCategory D] {P : D ⥤ Type w} {K : D ⥤ Cat.{v, u}}
  {φ ψ : PseudoSection P K}

/-- An equality of pseudosections is componentwise one of values. -/
theorem eqToHom_app_conjugate (h : φ = ψ) {d : D} (x : P.obj d) :
    Conjugate (Hom.app (eqToHom h) x) (𝟙 (φ.obj x)) := by
  subst h
  exact Conjugate.refl _

/-- Components at equal elements are conjugate. -/
theorem app_conjugate_congr (f : φ ⟶ ψ) {d : D} {x y : P.obj d} (h : x = y) :
    Conjugate (f.app x) (f.app y) := by
  subst h
  exact Conjugate.refl _

end PseudoSection

open PseudoSection

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] (θ : 𝟭 E ≅ 𝟭 E)
  {X : FramedPictureCell} (σ : PseudoSection (framedSet X) (cellGroupoids E))

/-- **The constant loop has a lift.** -/
theorem hasLoopLift_one : HasLoopLift θ σ 1 := fun hη => by
  have h : σ = (precomp (framedLoopMap 1 hη X)).obj σ := by
    rw [framedLoopMap_one, precomp_id]
    rfl
  refine ⟨eqToHom h, fun Y g ψ β e k x => ?_⟩
  have hx : (framedLoopMap 1 hη Y).app _ x = x := by
    rw [framedLoopMap_one]
    rfl
  exact (((ψ.obj.transportHom_one k ((framedInclusion Y).app _ x)).id_comp _).trans
    (app_conjugate_congr β hx)).trans (Conjugate.comp_id _ (eqToHom_app_conjugate h _)).symm

variable {θ σ}

/-- Restricting along two loops restricts along their product. -/
theorem precomp_framedLoopMap_mul {p q : FramePath 0} (hp : p.rot = 1) (hq : q.rot = 1)
    (hpq : (p * q).rot = 1) :
    (precomp (framedLoopMap p hp X)).obj ((precomp (framedLoopMap q hq X)).obj σ) =
      (precomp (framedLoopMap (p * q) hpq X)).obj σ := by
  rw [← framedLoopMap_comp hq hp hpq, precomp_comp]
  rfl

/-- **The composite of lifts lifts the product.** -/
theorem isLoopLift_mul_of_eq {p q : FramePath 0} (hp : p.rot = 1) (hq : q.rot = 1)
    (hpq : (p * q).rot = 1) {F : σ ⟶ (precomp (framedLoopMap p hp X)).obj σ}
    {G : σ ⟶ (precomp (framedLoopMap q hq X)).obj σ} (hF : IsLoopLift θ σ p hp F)
    (hG : IsLoopLift θ σ q hq G)
    (h : (precomp (framedLoopMap p hp X)).obj ((precomp (framedLoopMap q hq X)).obj σ) =
      (precomp (framedLoopMap (p * q) hpq X)).obj σ) :
    IsLoopLift θ σ (p * q) hpq (F ≫ (precomp (framedLoopMap p hp X)).map G ≫ eqToHom h) :=
  fun Y g ψ β e k x => by
  let y := (framedLoopMap p hp Y).app _ x
  have hy : (framedLoopMap (p * q) hpq Y).app _ x = (framedLoopMap q hq Y).app _ y := by
    rw [← framedLoopMap_comp hq hp hpq]
    rfl
  have hgy : (framedMap g).app _ y = (framedLoopMap p hp X).app _ ((framedMap g).app _ x) :=
    congrArg (fun t => t.app _ x) (framedLoopMap_comp_framedMap g p hp)
  refine Conjugate.trans ((ψ.obj.transportHom_mul q p k ((framedInclusion Y).app _ x)).symm.comp
    (app_conjugate_congr β hy)) ?_
  refine (Conjugate.of_eq (Category.assoc _ _ _)).trans (Conjugate.trans
    ((Conjugate.refl _).comp (hG g ψ β k y)) ?_)
  refine (Conjugate.of_eq (Category.assoc _ _ _).symm).trans (Conjugate.trans
    ((hF g ψ β k x).comp (app_conjugate_congr G hgy)) ?_)
  refine (Conjugate.of_eq (Category.assoc _ _ _)).trans ((Conjugate.refl _).comp ?_)
  exact (Conjugate.refl _).comp (Conjugate.comp_id _ (eqToHom_app_conjugate h _)).symm

/-- The composite of lifts lifts the product. -/
theorem isLoopLift_mul {p q : FramePath 0} (hp : p.rot = 1) (hq : q.rot = 1)
    (hpq : (p * q).rot = 1) {F : σ ⟶ (precomp (framedLoopMap p hp X)).obj σ}
    {G : σ ⟶ (precomp (framedLoopMap q hq X)).obj σ} (hF : IsLoopLift θ σ p hp F)
    (hG : IsLoopLift θ σ q hq G) :
    IsLoopLift θ σ (p * q) hpq (F ≫ (precomp (framedLoopMap p hp X)).map G ≫
      eqToHom (precomp_framedLoopMap_mul hp hq hpq)) :=
  isLoopLift_mul_of_eq hp hq hpq hF hG _

/-- **A product of loops with lifts has a lift.** -/
theorem hasLoopLift_mul {p q : FramePath 0} (hp : p.rot = 1) (hq : q.rot = 1)
    (h₁ : HasLoopLift θ σ p) (h₂ : HasLoopLift θ σ q) : HasLoopLift θ σ (p * q) := fun hη => by
  obtain ⟨F, hF⟩ := h₁ hp
  obtain ⟨G, hG⟩ := h₂ hq
  exact ⟨_, isLoopLift_mul hp hq hη hF hG⟩

end HigherFusion

end
