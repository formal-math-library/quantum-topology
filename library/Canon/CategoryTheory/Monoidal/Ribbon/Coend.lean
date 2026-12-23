import Canon.CategoryTheory.Limits.Shapes.End
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.RingTheory.HopfAlgebra.Transmutation
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Subobject.NoetherianObject

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits Opposite

/-- The standing setting: a ribbon category `C` (left and right duals) that is abelian, `k`-linear
with `k = End(𝟙)` a field in which every element has a square root, with finite-dimensional Hom
spaces, noetherian objects and a set of isomorphism classes.
See more: lyubashenko-invariants-mcg, §1.2, unnumbered.
Catalogue: qt-def-the-standing-setting-noetherian-abelian-ribbon-category-with. -/
class RibbonCategory.StandingSetting (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [RibbonCategory C] [Abelian C]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] : Prop where
  /-- `k = End(𝟙)`: `c ↦ c • 𝟙` is a bijection `k → End(𝟙)`. -/
  bijective_smul_id : Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)
  /-- Every element of `k` has a square root. -/
  isSquare : ∀ a : k, IsSquare a
  /-- The Hom spaces are finite-dimensional. -/
  finiteDimensional_hom : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)
  /-- `C` is noetherian. -/
  isNoetherianObject : ∀ X : C, IsNoetherianObject X
  /-- The isomorphism classes of objects form a set. -/
  small_skeleton : Small.{v} (Skeleton C)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace RibbonCategory

variable [BraidedCategory C]

/-- `u : X → X∨∨ = ᘁᘁX`, the curl `X → ᘁᘁX ⊗ ᘁX ⊗ X → ᘁᘁX ⊗ X ⊗ ᘁX → ᘁᘁX` through `c_{ᘁX,X}`.
See more: lyubashenko-invariants-mcg, §1.2, unnumbered.
Catalogue: qt-con-functorial-isomorphisms-u-between-x-and-its-iterated-duals-a. -/
def leftDrinfeld [LeftRigidCategory C] (X : C) : X ⟶ (ᘁ(ᘁX)) :=
  (λ_ X).inv ≫ η_ (ᘁ(ᘁX)) (ᘁX) ▷ X ≫ (α_ _ _ _).hom ≫ (ᘁ(ᘁX)) ◁ (β_ (ᘁX) X).hom ≫
    (ᘁ(ᘁX)) ◁ ε_ (ᘁX) X ≫ (ρ_ _).hom

end RibbonCategory

variable (C) in
/-- The bifunctor `(Y, X) ↦ X ⊗ Y∨ = X ⊗ ᘁY`, acting on `f : Y' ⟶ Y` by the transpose `ᘁf`.
See more: lyubashenko-invariants-mcg, §1.2, eq. (1.2.1).
Catalogue: qt-con-coend-of-the-identity-dual-bifunctor. -/
@[simps]
def leftDualBifunctor [LeftRigidCategory C] : Cᵒᵖ ⥤ C ⥤ C where
  obj Y := { obj := fun X => X ⊗ (ᘁ(unop Y)), map := fun g => g ▷ (ᘁ(unop Y)) }
  map f :=
    { app := fun X => X ◁ leftAdjointMate f.unop
      naturality := fun _ _ g => (whisker_exchange g _).symm }
  map_id Y := by
    ext X; simp only [unop_id, leftAdjointMate_id, whiskerLeft_id, NatTrans.id_app]
  map_comp f g := by
    ext X; simp only [unop_comp, comp_leftAdjointMate, whiskerLeft_comp, NatTrans.comp_app]

/-- `α : 𝟙 → F` is a `γ_F`-fixed lift of the integral `μ : 𝟙 → f`: `γ_F α = α` and `π α = μ`.
See more: lyubashenko-invariants-mcg, §2, unnumbered.
Catalogue: qt-not-fixed-morphism-i-f-with-f-and. -/
def IsFixedIntegralLift {F f : C} (γ : F ⟶ F) (π : F ⟶ f) (μ : 𝟙_ C ⟶ f) (α : 𝟙_ C ⟶ F) :
    Prop :=
  α ≫ γ = α ∧ α ≫ π = μ

end CategoryTheory

namespace HopfAlgebra.FDRep

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

/-- `X∨` for a Hopf algebra with invertible antipode: `X*` with `(h.ξ)(x) = ξ(γ⁻¹(h).x)`
(`∨X`, with `γ`, is `FDRep.dual`).
Regime: the source takes any H-module X (H-Mod); here X is finite-dimensional (H-mod) only.
See more: lyubashenko-invariants-mcg, §1.1, unnumbered.
Catalogue: qt-def-left-and-right-dual-module-structures. -/
noncomputable def dualInv (X : FDRep k H) (hS : Function.Bijective (antipode k : H →ₗ[k] H)) :
    FDRep k H where
  carrier := Module.Dual k X
  ρ :=
    have e (y : H) : antipode k ((antipodeEquiv hS).symm y) = y :=
      (antipodeEquiv hS).apply_symm_apply y
    have h1 : (antipodeEquiv hS).symm 1 = 1 :=
      (antipodeEquiv hS).symm_apply_eq.2 (show 1 = antipode k 1 by rw [antipode_one])
    { toFun a := (X.ρ ((antipodeEquiv hS).symm a)).dualMap
      map_one' := LinearMap.ext fun φ => LinearMap.ext fun x => by
        simp only [h1, map_one, LinearMap.dualMap_apply, Module.End.one_apply]
      map_mul' a b := LinearMap.ext fun φ => LinearMap.ext fun x => by
        have hm : (antipodeEquiv hS).symm (a * b) =
            (antipodeEquiv hS).symm b * (antipodeEquiv hS).symm a :=
          (antipodeEquiv hS).symm_apply_eq.2 (show a * b = antipode k (_ * _) by
            rw [antipode_mul_antidistrib, e, e])
        simp only [hm, map_mul, LinearMap.dualMap_apply, Module.End.mul_apply]
      map_zero' := LinearMap.ext fun φ => LinearMap.ext fun x => by
        simp only [map_zero, LinearMap.dualMap_apply, LinearMap.zero_apply]
      map_add' a b := LinearMap.ext fun φ => LinearMap.ext fun x => by
        simp only [map_add, LinearMap.dualMap_apply, LinearMap.add_apply]
      commutes' c := LinearMap.ext fun φ => LinearMap.ext fun x => by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, h1, map_one,
          LinearMap.dualMap_apply, LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul] }

end HopfAlgebra.FDRep
