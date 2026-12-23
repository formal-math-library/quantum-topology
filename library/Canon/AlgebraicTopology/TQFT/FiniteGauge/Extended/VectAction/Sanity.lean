import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.VectAction

namespace VectActionTests
open CategoryTheory MonoidalCategory MonoidalLeftAction LinearFinColimCat

/-- The copower equivalence on Vect itself, `Hom(V ⊗ c, d) ≃ Hom_ℂ(V, Hom(c, d))`: currying. -/
noncomputable def vectHomEquiv (V c d : FGModuleCat.{0} ℂ) :
    (V ⊗ c ⟶ d) ≃ₗ[ℂ] (V →ₗ[ℂ] (c ⟶ d)) :=
  InducedCategory.homLinearEquiv ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
    (TensorProduct.lift.equiv (RingHom.id ℂ) V c d).symm ≪≫ₗ
    LinearEquiv.congrRight (ModuleCat.homLinearEquiv.symm ≪≫ₗ InducedCategory.homLinearEquiv.symm)

/-- Vect is a module over itself (the source's own example), through `selfLeftAction`. -/
example : Nonempty (VectAction vect) :=
  letI : MonoidalLeftAction (FGModuleCat.{0} ℂ) vect.carrier := selfLeftAction (FGModuleCat.{0} ℂ)
  ⟨{ isLinear :=
      { add_actionHomLeft := by intros; exact MonoidalPreadditive.add_whiskerRight _ _
        smul_actionHomLeft := by intros; exact MonoidalLinear.smul_whiskerRight _ _ _
        actionHomRight_add := by intros; exact MonoidalPreadditive.whiskerLeft_add _ _
        actionHomRight_smul := by intros; exact MonoidalLinear.whiskerLeft_smul _ _ _ }
     homEquiv := vectHomEquiv
     homEquiv_naturality := by intros; rfl
     homEquiv_naturality_left := by intros; rfl
     homEquiv_naturality_right := by intros; rfl }⟩

/-- Row 2 (characterisation): `ℂ ⊙ₗ c ⟶ d` is `c ⟶ d`, up to `ℂ`-linear equivalence. -/
example (C : LinearFinColimCat.{0}) (A : VectAction C) (c d : C.carrier) :
    letI := A.action
    Nonempty ((FGModuleCat.of ℂ ℂ ⊙ₗ c ⟶ d) ≃ₗ[ℂ] (c ⟶ d)) :=
  letI := A.action
  ⟨A.homEquiv _ c d ≪≫ₗ LinearMap.ringLmapEquivSelf ℂ ℂ (c ⟶ d)⟩

/-- Row 3 (degenerate): the zero space acts to an object with no nonzero maps out. -/
example (C : LinearFinColimCat.{0}) (A : VectAction C) (c d : C.carrier)
    (f : letI := A.action; FGModuleCat.of ℂ PUnit.{1} ⊙ₗ c ⟶ d) : f = 0 :=
  (A.homEquiv _ c d).injective (by
    ext x
    have hx : x = 0 := Subsingleton.elim (α := PUnit.{1}) x 0
    rw [hx, map_zero, map_zero])

end VectActionTests
