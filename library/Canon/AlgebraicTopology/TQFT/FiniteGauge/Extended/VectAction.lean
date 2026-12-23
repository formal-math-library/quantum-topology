import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended
import Canon.CategoryTheory.Monoidal.Action.Linear
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic


open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace CategoryTheory.LinearFinColimCat

structure VectAction (C : LinearFinColimCat.{0}) where
  [action : MonoidalLeftAction (FGModuleCat.{0} ℂ) C.carrier]
  isLinear : IsLinearLeftAction ℂ (FGModuleCat.{0} ℂ) C.carrier
  homEquiv (V : FGModuleCat.{0} ℂ) (c d : C.carrier) : (V ⊙ₗ c ⟶ d) ≃ₗ[ℂ] (V →ₗ[ℂ] (c ⟶ d))
  homEquiv_naturality (V : FGModuleCat.{0} ℂ) (c : C.carrier) {d d' : C.carrier}
    (f : V ⊙ₗ c ⟶ d) (g : d ⟶ d') :
    homEquiv V c d' (f ≫ g) = (Linear.rightComp ℂ c g).comp (homEquiv V c d f)
  homEquiv_naturality_left {V V' : FGModuleCat.{0} ℂ} (φ : V' ⟶ V) (c d : C.carrier)
    (f : V ⊙ₗ c ⟶ d) :
    homEquiv V' c d (φ ⊵ₗ c ≫ f) = (homEquiv V c d f).comp φ.hom.hom
  homEquiv_naturality_right (V : FGModuleCat.{0} ℂ) {c c' : C.carrier} (h : c' ⟶ c)
    (d : C.carrier) (f : V ⊙ₗ c ⟶ d) :
    homEquiv V c' d (V ⊴ₗ h ≫ f) = (Linear.leftComp ℂ d h).comp (homEquiv V c d f)

end CategoryTheory.LinearFinColimCat
