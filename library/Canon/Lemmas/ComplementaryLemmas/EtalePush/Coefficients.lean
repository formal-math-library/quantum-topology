import Canon.Lemmas.ComplementaryLemmas.EtalePush.Correspondence
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Torsion
import Canon.NumberTheory.ModularForms.ModularCurve.Isogeny

/-!
# Symmetric powers of the cohomology of an elliptic curve

## Main definitions

* `ComplementaryLemmas.symCohomology`: the étale sheaves `Sym^k R¹f_* ℤ/ℓ^m` of an elliptic curve `f`.
* `ComplementaryLemmas.symCohomology.comap`: their pull-back along a homomorphism.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace ComplementaryLemmas

variable {X Y S T : Scheme.{u}}

/-- The system `(Sym^k R¹f_* ℤ/ℓ^m)_m` of an elliptic curve `f : E → X` with `ℓ` invertible on `X`,
where `R¹f_* ℤ/N` is `Hom(E_N, ℤ/N)`. -/
def symCohomology (E : CommGrp (Over X)) (ℓ k : ℕ) :
    ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  torsionSymSystem E ℓ k ⋙ presheafToSheaf _ _

/-- The pull-back of this system along a homomorphism `φ : E' → E ×_X Y`. -/
def symCohomology.comap {q : Y ⟶ X} {E : CommGrp (Over X)} {E' : CommGrp (Over Y)}
    (φ : E' ⟶ (Over.pullback q).mapCommGrp.obj E) (ℓ k : ℕ) :
    symCohomology E ℓ k ⟶ symCohomology E' ℓ k ⋙ etalePush q :=
  Functor.whiskerRight (torsionSymSystem.comap φ ℓ k) (presheafToSheaf _ _) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (torsionSymSystem E' ℓ k) (sheafifyPush q) ≫ (Functor.associator _ _ _).inv

/-- For a commutative square `f ∘ r = q ∘ f'`, a homomorphism `e : E' → E ×_X Y` gives by base
change a homomorphism `E' ×_Y T → (E ×_X S) ×_S T`. -/
def pullbackSquareHom {q : Y ⟶ X} {E : EllipticCurve X} {E' : EllipticCurve Y}
    (e : E' ⟶ (EllipticCurve.pullback q).obj E) (f' : T ⟶ Y) (f : S ⟶ X) (r : T ⟶ S)
    (h : r ≫ f = f' ≫ q) :
    (EllipticCurve.pullback f').obj E' ⟶
      (EllipticCurve.pullback r).obj ((EllipticCurve.pullback f).obj E) :=
  (EllipticCurve.pullback f').map e ≫ (EllipticCurve.pullbackComp q f').inv.app E ≫
    eqToHom (by rw [h]) ≫ (EllipticCurve.pullbackComp f r).hom.app E

end ComplementaryLemmas
