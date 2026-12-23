/-
Tests for the opposite bimonad and for duals in the monoidal opposite.
-/
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.CategoryTheory.Monad.HopfMonad.Opposite
import Canon.Lemmas.CategoryTheory.DualEquivalence
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Coaction
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Indiscrete
import Canon.Lemmas.CategoryTheory.HopfMonadModels.LeftZero
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Scalar
import Canon.Lemmas.CategoryTheory.MopDoubleDual
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.Fintype.Perm

/-!
# Tests for the opposite bimonad

* The opposite of a bimonad is a bimonad and of a Hopf monad a Hopf monad; its modules are the
  opposite of the modules, with tensor products in the other order.
* It exchanges the fusion operators: for a closure operator on a non-commutative ordered monoid
  the left ones become invertible and a right one ceases to be.
* It commutes with composition along comultiplicative distributive laws.
* It keeps unit and multiplication: two monads on the identity functor of the signs have different
  opposites; likewise the duals keep rescaled pairings.
* Duals in the monoidal opposite are those of the category on the other side: the same pairing,
  the same transposes, unique up to isomorphism, and for a group in the other order. In a rigid
  category they give the monoidal equivalence of the opposite category with the monoidal opposite.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

universe v u

open MonoidalCategory

section Laws

open Functor.OplaxMonoidal (δ)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : Monad C) [T.toFunctor.OplaxMonoidal]

/-- The opposite of a bimonad is a bimonad. -/
theorem mop_isBimonad [T.IsBimonad] : T.mop.IsBimonad where
  unit_δ X Y := Quiver.Hom.unmop_inj (IsBimonad.unit_δ Y.unmop X.unmop)
  unit_counit := Quiver.Hom.unmop_inj IsBimonad.unit_counit
  mul_δ X Y := Quiver.Hom.unmop_inj (IsBimonad.mul_δ Y.unmop X.unmop)
  mul_counit := Quiver.Hom.unmop_inj IsBimonad.mul_counit

/-- The opposite of a Hopf monad is a Hopf monad: the two fusion operators change places. -/
theorem mop_isHopfMonad [h : T.IsHopfMonad] : T.mop.IsHopfMonad where
  toIsBimonad := mop_isBimonad T
  isIso_leftFusion X Y :=
    haveI := h.isIso_rightFusion Y.unmop X.unmop
    ((asIso (T.rightFusion Y.unmop X.unmop)).mop).isIso_hom
  isIso_rightFusion X Y :=
    haveI := h.isIso_leftFusion Y.unmop X.unmop
    ((asIso (T.leftFusion Y.unmop X.unmop)).mop).isIso_hom

variable {T}

/-- A module of the opposite monad, read as an object of the opposite of the modules. -/
def ofMopAlgebra (A : T.mop.Algebra) : (T.Algebra)ᴹᵒᵖ :=
  MonoidalOpposite.mop
    { A := A.A.unmop
      a := A.a.unmop
      unit := congrArg Quiver.Hom.unmop A.unit
      assoc := congrArg Quiver.Hom.unmop A.assoc }

/-- An object of the opposite of the modules, read as a module of the opposite monad. -/
def toMopAlgebra (M : (T.Algebra)ᴹᵒᵖ) : T.mop.Algebra where
  A := MonoidalOpposite.mop M.unmop.A
  a := M.unmop.a.mop
  unit := Quiver.Hom.unmop_inj M.unmop.unit
  assoc := Quiver.Hom.unmop_inj M.unmop.assoc

variable (T) in
/-- The modules of the opposite monad are the opposite of the modules. -/
def mopAlgebraEquivalence : T.mop.Algebra ≌ (T.Algebra)ᴹᵒᵖ where
  functor :=
    { obj := ofMopAlgebra
      map := fun f => Quiver.Hom.mop ⟨f.f.unmop, congrArg Quiver.Hom.unmop f.h⟩ }
  inverse :=
    { obj := toMopAlgebra
      map := fun f => ⟨f.unmop.f.mop, Quiver.Hom.unmop_inj f.unmop.h⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp A := Quiver.Hom.unmop_inj (by ext; exact Category.id_comp _)

/-- The tensor product of two modules of the opposite bimonad is their tensor product as modules
of the bimonad in the other order, and the unit module is the unit module. -/
theorem mopAlgebraEquivalence_tensor [T.IsBimonad] (A B : T.mop.Algebra) :
    (mopAlgebraEquivalence T).functor.obj
        ((@Algebra.monoidalCategory _ _ _ T.mop _ (mop_isBimonad T)).tensorObj A B) =
      MonoidalOpposite.mop (Algebra.monoidalCategory.tensorObj ((mopAlgebraEquivalence T).functor.obj B).unmop
        ((mopAlgebraEquivalence T).functor.obj A).unmop) ∧
    (mopAlgebraEquivalence T).functor.obj ((@Algebra.monoidalCategory _ _ _ T.mop _ (mop_isBimonad T)).tensorUnit) =
      MonoidalOpposite.mop ((Algebra.monoidalCategory (T := T)).tensorUnit) :=
  ⟨rfl, rfl⟩

/-- The opposite of the closure operator has invertible left fusion operators and some right one
that is not, the other way round from the closure operator. -/
theorem fusion_closure_mop :
    (∀ x y, IsIso (LeftZero.closure.mop.leftFusion x y)) ∧
      ∃ x y, ¬ IsIso (LeftZero.closure.mop.rightFusion x y) := by
  have key : ∀ x y : LeftZero, (LeftZero.prod ⟨max x.val 1⟩ ⟨max y.val 1⟩).val ≤
      max (LeftZero.prod ⟨max x.val 1⟩ y).val 1 := by
    rintro ⟨a⟩ ⟨b⟩; revert a b; decide
  refine ⟨fun x y => ⟨Quiver.Hom.mop (homOfLE (key y.unmop x.unmop)),
    Quiver.Hom.unmop_inj (Subsingleton.elim _ _), Quiver.Hom.unmop_inj (Subsingleton.elim _ _)⟩,
    MonoidalOpposite.mop ⟨2⟩, MonoidalOpposite.mop ⟨0⟩, fun h => ?_⟩
  obtain ⟨g, -⟩ := h.out
  have h' : (LeftZero.prod ⟨max 0 1⟩ ⟨max 2 1⟩).val ≤
      max (LeftZero.prod ⟨0⟩ ⟨max 2 1⟩).val (1 : Fin 3) := leOfHom g.unmop
  exact absurd h' (by decide)

/-- In the monoidal opposite the transpose of a morphism is its transpose on the other side in
the category. -/
theorem rightAdjointMate_mop [LeftRigidCategory C] {X Y : C} (f : X ⟶ Y) :
    @rightAdjointMate Cᴹᵒᵖ _ _ _ _
      ((MonoidalOpposite.rightRigidCategory C).rightDual (MonoidalOpposite.mop X))
      ((MonoidalOpposite.rightRigidCategory C).rightDual (MonoidalOpposite.mop Y)) f.mop =
        (leftAdjointMate f).mop := by
  let := MonoidalOpposite.rightRigidCategory C
  apply Quiver.Hom.unmop_inj
  simp [rightAdjointMate, leftAdjointMate]
  rfl

/-- The chosen dual in the monoidal opposite is the only one, up to the isomorphism that respects
the pairings: any left dual `W` of `X` in `C` gives a right dual of `mop X`. -/
theorem rightDual_mop_unique [LeftRigidCategory C] (X W : C) [p : ExactPairing W X] :
    Nonempty (((MonoidalOpposite.rightRigidCategory C).rightDual
      (MonoidalOpposite.mop X)).rightDual ≅ MonoidalOpposite.mop W) :=
  letI := MonoidalOpposite.rightRigidCategory C
  ⟨(leftDualIso (inferInstanceAs (ExactPairing (ᘁX : C) X)) p).mop⟩

/-- A non-symmetric example: a group as a category with only identities, duals being inverses. -/
local instance discreteLeftRigid : LeftRigidCategory (Discrete (Equiv.Perm (Fin 3))) where
  leftDual g :=
    { leftDual := ⟨g.as⁻¹⟩
      exact :=
        { coevaluation' := Discrete.eqToHom (inv_mul_cancel g.as).symm
          evaluation' := Discrete.eqToHom (mul_inv_cancel g.as)
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ } }

/-- In the monoidal opposite of the permutations of three letters the dual of a product is the
product of the inverses in the same order, which is not so in the category itself. -/
theorem rightDual_perm :
    ((MonoidalOpposite.rightRigidCategory (Discrete (Equiv.Perm (Fin 3)))).rightDual
        (MonoidalOpposite.mop (⟨Equiv.swap 0 1⟩ : Discrete (Equiv.Perm (Fin 3))) ⊗
          MonoidalOpposite.mop ⟨Equiv.swap 1 2⟩)).rightDual.unmop.as =
        Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      (ᘁ((⟨Equiv.swap 0 1⟩ : Discrete (Equiv.Perm (Fin 3))) ⊗ ⟨Equiv.swap 1 2⟩)).as ≠
        Equiv.swap 0 1 * Equiv.swap 1 2 := by
  constructor
  · change (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ = _
    decide
  · change (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ ≠ _
    decide

end Laws

section Values

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The opposite bimonad exchanges the arguments of the comultiplication. -/
theorem δ_mop (T : Monad C) [T.toFunctor.OplaxMonoidal] (X Y : C) :
    Functor.OplaxMonoidal.δ T.mop.toFunctor (MonoidalOpposite.mop X) (MonoidalOpposite.mop Y) =
      (Functor.OplaxMonoidal.δ T.toFunctor Y X).mop :=
  rfl

/-- The left fusion operator of the opposite bimonad is the right one of the bimonad. -/
theorem leftFusion_mop (T : Monad C) [T.toFunctor.OplaxMonoidal] (X Y : C) :
    T.mop.leftFusion (MonoidalOpposite.mop X) (MonoidalOpposite.mop Y) =
      (T.rightFusion Y X).mop :=
  rfl

open Opposite in
/-- The opposite of the bimonad `- × S` of a monoid `S` multiplies in the opposite monoid: where
its first factor carries `s` and its second `t`, the value is `t * s`; for the permutations of
three letters this is not `s * t`. -/
theorem δ_mop_coaction :
    (∀ (S : Type) [Monoid S] (X Y : Type) (x : X) (y : Y) (s t : S),
      (Functor.OplaxMonoidal.δ (coactionMonad S).mop.toFunctor (MonoidalOpposite.mop (op X))
        (MonoidalOpposite.mop (op Y))).unmop.unop ((y, t), (x, s)) = ((y, x), t * s)) ∧
    ∃ s t : Equiv.Perm (Fin 3),
      (Functor.OplaxMonoidal.δ (coactionMonad (Equiv.Perm (Fin 3))).mop.toFunctor
        (MonoidalOpposite.mop (op PUnit)) (MonoidalOpposite.mop (op PUnit))).unmop.unop
          ((PUnit.unit, t), (PUnit.unit, s)) ≠ ((PUnit.unit, PUnit.unit), s * t) :=
  ⟨fun _ _ _ _ _ _ _ _ => rfl, Equiv.swap 0 1, Equiv.swap 1 2,
    fun h => absurd (congrArg (fun p : (PUnit × PUnit) × Equiv.Perm (Fin 3) => p.2) h)
      (show (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≠
        Equiv.swap 0 1 * Equiv.swap 1 2 by decide)⟩

/-- The opposite of the opposite bimonad is the bimonad, once the objects are unwrapped: the same
unit and multiplication, `T₂` in the original order and the same `T₀`. -/
theorem mop_mop (T : Monad C) [T.toFunctor.OplaxMonoidal] (X Y : C) :
    (T.mop.mop.η.app (MonoidalOpposite.mop (MonoidalOpposite.mop X))).unmop.unmop = T.η.app X ∧
    (T.mop.mop.μ.app (MonoidalOpposite.mop (MonoidalOpposite.mop X))).unmop.unmop = T.μ.app X ∧
    (Functor.OplaxMonoidal.δ T.mop.mop.toFunctor
      (MonoidalOpposite.mop (MonoidalOpposite.mop X))
      (MonoidalOpposite.mop (MonoidalOpposite.mop Y))).unmop.unmop =
        Functor.OplaxMonoidal.δ T.toFunctor X Y ∧
    (Functor.OplaxMonoidal.η T.mop.mop.toFunctor).unmop.unmop =
        Functor.OplaxMonoidal.η T.toFunctor :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In the monoidal opposite the chosen dual is the dual of the category on the other side. -/
theorem rightDual_mop [LeftRigidCategory C] (X : C) :
    ((MonoidalOpposite.rightRigidCategory C).rightDual (MonoidalOpposite.mop X)).rightDual =
      MonoidalOpposite.mop (ᘁX : C) :=
  rfl

/-- Its evaluation is the evaluation `X ⊗ X∨ ⟶ 𝟙` of the category. -/
theorem evaluation_mop [LeftRigidCategory C] (X : C) :
    letI := MonoidalOpposite.rightRigidCategory C
    (ε_ (MonoidalOpposite.mop X) (MonoidalOpposite.mop X)ᘁ).unmop = ε_ (ᘁX : C) X :=
  rfl

/-- Its coevaluation is the coevaluation `𝟙 ⟶ X∨ ⊗ X` of the category. -/
theorem coevaluation_mop [LeftRigidCategory C] (X : C) :
    letI := MonoidalOpposite.rightRigidCategory C
    (η_ (MonoidalOpposite.mop X) (MonoidalOpposite.mop X)ᘁ).unmop = η_ (ᘁX : C) X :=
  rfl

/-- In the monoidal opposite of a category with a non-strict tensor product the chosen dual is
still exactly the dual of the category. -/
theorem rightDual_indisc (X : Indisc) :
    ((MonoidalOpposite.rightRigidCategory Indisc).rightDual (MonoidalOpposite.mop X)).rightDual =
      MonoidalOpposite.mop X :=
  rfl

/-- Where the unit object has an automorphism `-1`, the evaluation in the monoidal opposite is
still the one of the category, with sign `1`. -/
theorem evaluation_scalar (X : Scalar) :
    letI := MonoidalOpposite.rightRigidCategory Scalar
    (ε_ (MonoidalOpposite.mop X) (MonoidalOpposite.mop X)ᘁ).unmop.val = 1 :=
  rfl

end Values

section Composite

open Functor.OplaxMonoidal (δ)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Beck's equations for a natural family `Ω_X : T P X ⟶ P T X` with the two by which it is
comonoidal: a comultiplicative distributive law of `T` over `P`. -/
structure IsComonoidalLaw (P T : Monad C) [P.toFunctor.OplaxMonoidal] [T.toFunctor.OplaxMonoidal]
    (Ω : ∀ X : C, T.obj (P.obj X) ⟶ P.obj (T.obj X)) : Prop where
  natural : ∀ {X Y : C} (f : X ⟶ Y), T.map (P.map f) ≫ Ω Y = Ω X ≫ P.map (T.map f)
  unit_outer : ∀ X : C, T.map (P.η.app X) ≫ Ω X = P.η.app (T.obj X)
  unit_inner : ∀ X : C, T.η.app (P.obj X) ≫ Ω X = P.map (T.η.app X)
  mul_outer : ∀ X : C,
    T.map (P.μ.app X) ≫ Ω X = Ω (P.obj X) ≫ P.map (Ω X) ≫ P.μ.app (T.obj X)
  mul_inner : ∀ X : C,
    T.μ.app (P.obj X) ≫ Ω X = T.map (Ω X) ≫ Ω (T.obj X) ≫ P.map (T.μ.app X)
  comul : ∀ X Y : C,
    δ (P.toFunctor ⋙ T.toFunctor) X Y ≫ (Ω X ⊗ₘ Ω Y) =
      Ω (X ⊗ Y) ≫ δ (T.toFunctor ⋙ P.toFunctor) X Y
  counit :
    Functor.OplaxMonoidal.η (P.toFunctor ⋙ T.toFunctor) =
      Ω (𝟙_ C) ≫ Functor.OplaxMonoidal.η (T.toFunctor ⋙ P.toFunctor)

variable (P T : Monad C) [P.toFunctor.OplaxMonoidal] [T.toFunctor.OplaxMonoidal]
  (Ω : ∀ X : C, T.obj (P.obj X) ⟶ P.obj (T.obj X))

/-- `(P ∘_Ω T)^op = P^op ∘_Ω T^op`: read on the monoidal opposite `Ω` is again a comonoidal
distributive law, and the composite of the opposites has the unit, the multiplication, the
comultiplication in the exchanged order and the counit of the composite bimonad. -/
theorem mop_composite (h : IsComonoidalLaw P T Ω) :
    IsComonoidalLaw P.mop T.mop (fun X => (Ω X.unmop).mop) ∧
    (∀ X : C, (T.mop.η.app (MonoidalOpposite.mop X) ≫ P.mop.η.app _).unmop =
      T.η.app X ≫ P.η.app (T.obj X)) ∧
    (∀ X : C, (P.mop.map ((Ω (T.obj X)).mop) ≫ P.mop.μ.app _ ≫
        P.mop.map (T.mop.μ.app (MonoidalOpposite.mop X))).unmop =
      P.map (Ω (T.obj X)) ≫ P.μ.app _ ≫ P.map (T.μ.app X)) ∧
    (∀ X Y : C, (δ (T.mop.toFunctor ⋙ P.mop.toFunctor) (MonoidalOpposite.mop X)
        (MonoidalOpposite.mop Y)).unmop = δ (T.toFunctor ⋙ P.toFunctor) Y X) ∧
    (Functor.OplaxMonoidal.η (T.mop.toFunctor ⋙ P.mop.toFunctor)).unmop =
      Functor.OplaxMonoidal.η (T.toFunctor ⋙ P.toFunctor) :=
  ⟨{ natural := fun f => Quiver.Hom.unmop_inj (h.natural f.unmop)
     unit_outer := fun X => Quiver.Hom.unmop_inj (h.unit_outer X.unmop)
     unit_inner := fun X => Quiver.Hom.unmop_inj (h.unit_inner X.unmop)
     mul_outer := fun X => Quiver.Hom.unmop_inj (h.mul_outer X.unmop)
     mul_inner := fun X => Quiver.Hom.unmop_inj (h.mul_inner X.unmop)
     comul := fun X Y => Quiver.Hom.unmop_inj (h.comul Y.unmop X.unmop)
     counit := Quiver.Hom.unmop_inj h.counit },
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩

end Composite

section Signs

/-- The monad on the identity functor of the signs with the sign `e` as unit and as
multiplication. -/
def signMonad (e : ℤˣ) : Monad Scalar where
  toFunctor := 𝟭 Scalar
  η := { app := fun _ => ⟨e⟩, naturality := fun _ _ f => Scalar.hom_ext (mul_comm f.val e) }
  μ := { app := fun _ => ⟨e⟩, naturality := fun _ _ f => Scalar.hom_ext (mul_comm f.val e) }
  assoc _ := rfl
  left_unit _ := Scalar.hom_ext (Int.units_mul_self e)
  right_unit _ := Scalar.hom_ext (Int.units_mul_self e)

/-- Duals of the signs whose pairings are rescaled by the sign `e`. -/
@[instance_reducible]
def signDuals (e : ℤˣ) : LeftRigidCategory Scalar where
  leftDual X :=
    { leftDual := X
      exact :=
        { coevaluation' := ⟨e⟩
          evaluation' := ⟨e⟩
          coevaluation_evaluation' := by
            apply Scalar.hom_ext
            change e * (1 * e) = 1 * 1
            rw [one_mul, one_mul, Int.units_mul_self]
          evaluation_coevaluation' := by
            apply Scalar.hom_ext
            change e * (1 * e) = 1 * 1
            rw [one_mul, one_mul, Int.units_mul_self] } }

/-- The opposite monad has the unit and the multiplication of the monad: on the signs two monads
share the identity functor, and the opposites follow their signs. -/
theorem η_μ_mop_sign (e : ℤˣ) (X : Scalar) :
    ((signMonad e).mop.η.app (MonoidalOpposite.mop X)).unmop.val = e ∧
      ((signMonad e).mop.μ.app (MonoidalOpposite.mop X)).unmop.val = e :=
  ⟨rfl, rfl⟩

/-- The duals in the monoidal opposite follow the pairings chosen in the category. -/
theorem evaluation_signDuals (e : ℤˣ) (X : Scalar) :
    ((@MonoidalOpposite.rightRigidCategory Scalar _ _ (signDuals e)).rightDual
      (MonoidalOpposite.mop X)).exact.evaluation'.unmop.val = e :=
  rfl

end Signs

section Duality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- With the duals of the monoidal opposite, taking duals is a monoidal functor from the opposite
category to the monoidal opposite, `X ↦ X∨` and `f ↦ f∨` in terms of the category; when the
category is rigid it is an equivalence. -/
theorem duality_equivalence [RigidCategory C] :
    letI := MonoidalOpposite.rightRigidCategory C
    ((rightDualOpFunctor Cᴹᵒᵖ).IsEquivalence ∧ Nonempty (rightDualOpFunctor Cᴹᵒᵖ).Monoidal) ∧
      (∀ X : C, ((rightDualOpFunctor Cᴹᵒᵖ).obj
        (Opposite.op (MonoidalOpposite.mop X))).unmop.unmop = (ᘁX : C)) ∧
      ∀ {X Y : C} (f : X ⟶ Y),
        ((rightDualOpFunctor Cᴹᵒᵖ).map f.mop.op).unmop.unmop = leftAdjointMate f := by
  let := MonoidalOpposite.rightRigidCategory C
  refine ⟨⟨?_, ⟨inferInstance⟩⟩, fun _ => rfl,
    fun f => congrArg Quiver.Hom.unmop (rightAdjointMate_mop f)⟩
  have : (rightDualOpFunctor Cᴹᵒᵖ).EssSurj :=
    ⟨fun Y => ⟨Opposite.op (MonoidalOpposite.mop ((Y.unmop.unmop)ᘁ : C)),
      ⟨(@rightLeftDualIso C _ _ Y.unmop.unmop _ (LeftRigidCategory.leftDual _)).mop.mop⟩⟩⟩
  exact { }

/-- In the monoidal opposite of a rigid category the double dual is a monoidal autoequivalence,
`X ↦ ᘁᘁX` in terms of the category. -/
theorem doubleDual_mop [RigidCategory C] :
    letI := MonoidalOpposite.rightRigidCategory C
    (doubleDualFunctor Cᴹᵒᵖ).IsEquivalence ∧ Nonempty (doubleDualFunctor Cᴹᵒᵖ).Monoidal ∧
      ∀ X : C, ((doubleDualFunctor Cᴹᵒᵖ).obj (MonoidalOpposite.mop X)).unmop = (ᘁ(ᘁX : C) : C) :=
  MonoidalOpposite.doubleDualFunctor_mop C

end Duality

end CategoryTheory.Monad.HopfMonadSanity
