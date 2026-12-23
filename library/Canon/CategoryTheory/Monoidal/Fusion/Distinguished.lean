import Canon.CategoryTheory.Monoidal.Fusion.CanonicalAlgebra
import Canon.CategoryTheory.Monoidal.Fusion.ExactPair
import Canon.CategoryTheory.Monoidal.Fusion.PivotalDimension
import Canon.CategoryTheory.Monoidal.Semisimplification
import Mathlib.Analysis.Complex.Order
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.HopfAlgebra.Basic


universe w v u v₁ u₁ v₃ u₃

namespace CategoryTheory

open MonoidalCategory

section Envelope

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] (E : EnvelopingCategory k T P)
  [MonoidalLeftAction P T] [MonoidalLeftAction.HasInternalHom P T]
  [HasRightDual ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))]

/-- The dual `D` of the distinguished invertible object of `T`: an object with an isomorphism
`(D ⊠ 1) ⊗ A ≅ A*` of right `A`-modules in `P = T ⊠ Tᵐᵒᵖ`, that is of Hopf bimodules, where `A`
is the canonical algebra of `T`, the algebra of internal endomorphisms of `𝟙` for the action of
`P` by tensoring on the two sides, and `A*` has the transposed right action.

See more: standard textbooks
See more: egno-tensor-categories p.190
Convention: the enveloping category and its action on `T` are given with the proof that the action is the tensoring on the two sides, so that `A` is the canonical algebra; `T` may be any linear monoidal category that has them, and `D` is then unique up to isomorphism when `P` has right duals. -/
structure EnvelopingCategory.DualDistinguishedObject (_hE : E.IsNaturalAction) where
  /-- The object `D`. -/
  obj : T
  /-- The isomorphism `(D ⊠ 1) ⊗ A ≅ A*`. -/
  iso : (E.tensor.obj obj).obj (𝟙_ T) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≅ (((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))ᘁ
  /-- The isomorphism commutes with the actions of `A`. -/
  iso_hom_act :
    iso.hom ▷ _ ≫ dualRightAction MonObj.mul = (α_ _ _ _).hom ≫ _ ◁ MonObj.mul ≫ iso.hom

end Envelope

structure Functor.HomToUnitRepresentation {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {Q : Type u₁} [Category.{v} Q] (mult : Q ⥤ C) where
  obj : Q
  representableBy : (mult.op ⋙ yoneda.obj (𝟙_ C)).RepresentableBy obj

structure DelignePowerTower (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] where
  Pow : ℕ → Type u
  [cat : ∀ m, Category.{v} (Pow m)]
  [abelian : ∀ m, Abelian (Pow m)]
  [linear : ∀ m, Linear k (Pow m)]
  base : Pow 0 ≌ C
  step : ∀ m, DeligneTensorProduct k (Pow m) C (Pow (m + 1))
  mult : ∀ m, Pow m ⥤ C
  mult_rightExact : ∀ m, (mult m).IsRightExactLinear k
  mult_zero : mult 0 ≅ base.functor
  mult_succ : ∀ m, (step m).tensor ⋙ (Functor.whiskeringRight C _ C).obj (mult (m + 1)) ≅
    mult m ⋙ curriedTensor C

attribute [instance] DelignePowerTower.cat DelignePowerTower.abelian DelignePowerTower.linear

abbrev DelignePowerTower.HomToUnitObject {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] (T : DelignePowerTower k C) (n : ℕ) :
    Type (max u v) :=
  (T.mult n).HomToUnitRepresentation

section Hochschild

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

def MonObj.hochschildFace (A : D) [MonObj A] :
    (n : ℕ) → Fin n → (tensorPow A (n + 1) ⟶ tensorPow A n)
  | 0, i => i.elim0
  | n + 1, ⟨0, _⟩ => (α_ A A (tensorPow A n)).inv ≫ MonObj.mul ▷ tensorPow A n
  | n + 1, ⟨i + 1, h⟩ => A ◁ hochschildFace A n ⟨i, Nat.lt_of_succ_lt_succ h⟩

variable [Preadditive D] [MonoidalPreadditive D]

def MonObj.hochschildDifferential (A : D) [MonObj A] (n : ℕ) :
    (tensorPow A n ⟶ A) →+ (tensorPow A (n + 1) ⟶ A) where
  toFun f := (A ◁ f ≫ MonObj.mul : tensorPow A (n + 1) ⟶ A) +
    ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • (hochschildFace A n i ≫ f) +
    (-1 : ℤ) ^ (n + 1) • ((tensorPowSuccIso A n).inv ≫ f ▷ A ≫ MonObj.mul)
  map_zero' := by
    simp only [MonoidalPreadditive.whiskerLeft_zero, MonoidalPreadditive.zero_whiskerRight,
      Limits.zero_comp, Limits.comp_zero, smul_zero, Finset.sum_const_zero, add_zero]
    exact Limits.zero_comp
  map_add' f g := by
    have h : (A ◁ (f + g) ≫ MonObj.mul : tensorPow A (n + 1) ⟶ A) =
        (A ◁ f ≫ MonObj.mul : tensorPow A (n + 1) ⟶ A) +
          (A ◁ g ≫ MonObj.mul : tensorPow A (n + 1) ⟶ A) := by
      rw [MonoidalPreadditive.whiskerLeft_add]; exact Preadditive.add_comp _ _ _ _ _ _
    rw [h]
    simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
      smul_add, Finset.sum_add_distrib]
    abel

def MonObj.hochschildCoboundaries (A : D) [MonObj A] :
    (n : ℕ) → AddSubgroup (tensorPow A n ⟶ A)
  | 0 => ⊥
  | n + 1 => (hochschildDifferential A n).range

abbrev MonObj.hochschildCohomology (A : D) [MonObj A] (n : ℕ) : Type v :=
  (hochschildDifferential A n).ker ⧸
    (hochschildCoboundaries A n).addSubgroupOf (hochschildDifferential A n).ker

variable (D) in
noncomputable abbrev MonoidalCategory.canonicalHochschildCohomology (T : Type u₁)
    [Category.{v₁} T] [MonoidalCategory T] [MonoidalLeftAction D T]
    [MonoidalLeftAction.HasInternalHom D T] (n : ℕ) : Type v :=
  MonObj.hochschildCohomology ((MonoidalLeftAction.internalHomFunctor D (𝟙_ T)).obj (𝟙_ T)) n

end Hochschild

noncomputable def _root_.AlgCat.hochschildDifferential {k : Type u} [CommRing k] (A : AlgCat.{u} k)
    (n : ℕ) : (tensorPow (ModuleCat.of k A) n ⟶ ModuleCat.of k A) →+
      (tensorPow (ModuleCat.of k A) (n + 1) ⟶ ModuleCat.of k A) :=
  letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj A
  MonObj.hochschildDifferential (ModuleCat.of k A) n

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

structure MonoidalCategory.DoubleDualSqrt (g : ∀ X : C, X ⟶ (((Xᘁ)ᘁ)ᘁ)ᘁ) where
  app : ∀ X : C, X ≅ (Xᘁ)ᘁ
  naturality : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (app Y).hom = (app X).hom ≫ (fᘁ)ᘁ
  sq : ∀ X : C, (app X).hom ≫ (app ((Xᘁ)ᘁ)).hom = g X

namespace MonoidalCategory.DoubleDualSqrt

variable {g : ∀ X : C, X ⟶ (((Xᘁ)ᘁ)ᘁ)ᘁ} (a : DoubleDualSqrt g)

def tensorDefect (X Y : C) : X ⊗ Y ⟶ X ⊗ Y :=
  ((a.app X).hom ⊗ₘ (a.app Y).hom) ≫ (rightDualTensorIso (Yᘁ) (Xᘁ)).inv ≫
    (rightDualTensorIso X Y).homᘁ ≫ (a.app (X ⊗ Y)).inv

def dim (X : C) : 𝟙_ C ⟶ 𝟙_ C := η_ X Xᘁ ≫ (a.app X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ

end MonoidalCategory.DoubleDualSqrt

end Duals

end CategoryTheory

open scoped ComplexOrder in
def IsTotallyPositive {k : Type u} [Field k] [CharZero k] (α : k) : Prop :=
  ∃ h : α ∈ algebraicClosure ℚ k, ∀ i : algebraicClosure ℚ k →+* ℂ, 0 < i ⟨α, h⟩
