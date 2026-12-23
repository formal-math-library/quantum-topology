/-
Bimodules over a pair as right modules over the product of the two algebras.
-/
import Canon.Lemmas.DefectTQFT.AlgebraOver.Pair
import Canon.Lemmas.DefectTQFT.Walls.TwistedBimodule
import Canon.TensorCat.RightModule
import Canon.TensorCat.SurfaceDefects.BimodulesOverPair

/-!
# Bimodules over a pair are right modules over the product

For commutative algebras `A`, `B` of a braided category let `A ⊗ B` have the product in which `A`
passes over `B`.  An `A`–`B`-bimodule is a right module over it, `A` being brought to the right of
the module before it acts, and every right module over it arises once.

* `DefectTQFT.BimodulesOverPair.rightModuleEquivalence`: the equivalence.
* `DefectTQFT.BimodulesOverPair.rightModuleEquivalenceForget`: it keeps underlying objects.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory TensorCat Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [FrobeniusObj A] [FrobeniusObj B]

attribute [local instance 2000] pairMon

/-- The product of the image of `A` with that of `B` is the identity. -/
@[reassoc]
theorem pairLeft_pairRight_mul :
    (pairLeft A B ⊗ₘ pairRight A B) ≫ μ[A ⊗ B] = 𝟙 (A ⊗ B) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, mul_pairRight, pairLeft, comp_whiskerRight,
    Category.assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
  monoidal

/-- The product of the image of `B` with that of `A` moves `A` back over `B`. -/
@[reassoc]
theorem pairRight_pairLeft_mul :
    (pairRight A B ⊗ₘ pairLeft A B) ≫ μ[A ⊗ B] = (β_ A B).inv := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, pairRight_mul, pairLeft,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.mul_one]
  monoidal

variable [IsCommMonObj A] [IsCommMonObj B]

omit [IsCommMonObj B] in
/-- The product of `A ⊗ B` is the action from the right on itself. -/
theorem actPairUnit_pairUnit : actPairUnit (pairUnit A B) = μ[A ⊗ B] := by
  change (α_ (A ⊗ B) A B).inv ≫ ((β_ A (A ⊗ B)).inv ≫ (α_ A A B).inv ≫ μ[A] ▷ B) ▷ B ≫
    (α_ A B B).hom ≫ A ◁ μ[B] = (pairFrobenius A B).mul
  rw [pairFrobenius_mul, braiding_tensor_right_inv, MonoidalCategory.tensorHom_def]
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc ((β_ A A).inv ▷ B), ← comp_whiskerRight,
    show (β_ A A).inv ≫ μ[A] = μ[A] from (Iso.inv_comp_eq _).2 (IsCommMonObj.mul_comm A).symm]
  monoidal

variable (N : Bimod (Mon.mk A) (Mon.mk B))

/-- Acting by a product of `A ⊗ B` is acting twice. -/
theorem actPairUnit_mul :
    N.X ◁ μ[A ⊗ B] ≫ actPairUnit N =
      (α_ N.X (A ⊗ B) (A ⊗ B)).inv ≫ actPairUnit N ▷ (A ⊗ B) ≫ actPairUnit N := by
  have h : actPairUnit N ▷ (A ⊗ B) ≫ actPairUnit N =
      actPairUnit (twist N.X (pairUnit A B)) ≫ (freeLift (N := N) (𝟙 N.X)).hom := by
    have h := actPairUnit_natural (freeLift (N := N) (𝟙 N.X))
    change (𝟙 N.X ▷ (A ⊗ B) ≫ actPairUnit N) ▷ (A ⊗ B) ≫ actPairUnit N = _ at h
    rwa [id_whiskerRight, Category.id_comp] at h
  rw [h, actPairUnit_twist, actPairUnit_pairUnit]
  change _ = (α_ N.X (A ⊗ B) (A ⊗ B)).inv ≫ ((α_ N.X (A ⊗ B) (A ⊗ B)).hom ≫ N.X ◁ μ[A ⊗ B]) ≫
    𝟙 N.X ▷ (A ⊗ B) ≫ actPairUnit N
  simp

/-- A bimodule as a right module over `A ⊗ B`. -/
def toRightMod : RightMod (A ⊗ B) where
  X := N.X
  act := actPairUnit N
  act_one := by
    rw [pairFrobenius_one]
    exact (Iso.inv_comp_eq _).1 (actPairUnit_pairUnitElement N) |>.trans (Category.comp_id _)
  act_mul := actPairUnit_mul N

variable (M : RightMod (A ⊗ B))

/-- The action of `B` through `A ⊗ B`. -/
def restrictRight : M.X ⊗ B ⟶ M.X :=
  M.X ◁ pairRight A B ≫ M.act

/-- The action of `A` from the left through `A ⊗ B`. -/
def restrictLeft : A ⊗ M.X ⟶ M.X :=
  (β_ A M.X).hom ≫ M.X ◁ pairLeft A B ≫ M.act

omit [IsCommMonObj A] [IsCommMonObj B] in
/-- Acting by two morphisms into `A ⊗ B` in turn is acting by their product. -/
theorem act_twice {P Q : E} (f : P ⟶ A ⊗ B) (g : Q ⟶ A ⊗ B) :
    (M.X ◁ f ≫ M.act) ▷ Q ≫ M.X ◁ g ≫ M.act =
      (α_ M.X P Q).hom ≫ M.X ◁ ((f ⊗ₘ g) ≫ μ[A ⊗ B]) ≫ M.act := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, M.act_mul, MonoidalCategory.tensorHom_def,
    comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc]
  monoidal

/-- A right module over `A ⊗ B` as a bimodule. -/
def ofRightMod : Bimod (Mon.mk A) (Mon.mk B) where
  X := M.X
  actLeft := restrictLeft M
  actRight := restrictRight M
  one_actLeft := by
    change η[A] ▷ M.X ≫ (β_ A M.X).hom ≫ M.X ◁ pairLeft A B ≫ M.act = (λ_ M.X).hom
    rw [braiding_naturality_left_assoc, ← whiskerLeft_comp_assoc, IsMonHom.one_hom, M.act_one,
      braiding_tensorUnit_left]
    simp
  actRight_one := by
    change M.X ◁ η[B] ≫ M.X ◁ pairRight A B ≫ M.act = (ρ_ M.X).hom
    rw [← whiskerLeft_comp_assoc, IsMonHom.one_hom, M.act_one]
  left_assoc := by
    change μ[A] ▷ M.X ≫ (β_ A M.X).hom ≫ M.X ◁ pairLeft A B ≫ M.act =
      (α_ A A M.X).hom ≫ A ◁ ((β_ A M.X).hom ≫ M.X ◁ pairLeft A B ≫ M.act) ≫
        (β_ A M.X).hom ≫ M.X ◁ pairLeft A B ≫ M.act
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, braiding_naturality_right_assoc,
      act_twice, ← IsMonHom.mul_hom, braiding_naturality_left_assoc]
    nth_rewrite 1 [← IsCommMonObj.mul_comm A]
    rw [braiding_tensor_left_hom]
    simp [-IsMonHom.mul_hom]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc M.X (β_ A A).hom, IsCommMonObj.mul_comm]
  right_assoc := by
    change M.X ◁ μ[B] ≫ M.X ◁ pairRight A B ≫ M.act =
      (α_ M.X B B).inv ≫ (M.X ◁ pairRight A B ≫ M.act) ▷ B ≫ M.X ◁ pairRight A B ≫ M.act
    rw [act_twice, ← IsMonHom.mul_hom]
    simp [-IsMonHom.mul_hom]
  middle_assoc := by
    change ((β_ A M.X).hom ≫ M.X ◁ pairLeft A B ≫ M.act) ▷ B ≫ M.X ◁ pairRight A B ≫ M.act =
      (α_ A M.X B).hom ≫ A ◁ (M.X ◁ pairRight A B ≫ M.act) ≫
        (β_ A M.X).hom ≫ M.X ◁ pairLeft A B ≫ M.act
    rw [comp_whiskerRight, Category.assoc, act_twice, pairLeft_pairRight_mul,
      braiding_naturality_right_assoc, act_twice, pairRight_pairLeft_mul,
      braiding_tensor_right_hom]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc]

omit [IsCommMonObj B] in
/-- Restricting the action of `A ⊗ B` and acting again gives it back. -/
theorem actPairUnit_ofRightMod : actPairUnit (ofRightMod M) = M.act := by
  change (α_ M.X A B).inv ≫ ((β_ A M.X).inv ≫ (β_ A M.X).hom ≫ M.X ◁ pairLeft A B ≫ M.act) ▷ B ≫
    M.X ◁ pairRight A B ≫ M.act = M.act
  rw [Iso.inv_hom_id_assoc, act_twice, pairLeft_pairRight_mul]
  simp

omit [IsCommMonObj A] [IsCommMonObj B] in
/-- The action of `A` is that of `A ⊗ B` through the image of `A`. -/
theorem pairLeft_actPairUnit :
    (β_ A N.X).hom ≫ N.X ◁ pairLeft A B ≫ actPairUnit N = N.actLeft := by
  simp only [pairLeft, actPairUnit, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, bimod_actRight_one]
  simp

omit [IsCommMonObj A] [IsCommMonObj B] in
/-- The action of `B` is that of `A ⊗ B` through the image of `B`. -/
theorem pairRight_actPairUnit : N.X ◁ pairRight A B ≫ actPairUnit N = N.actRight := by
  simp only [pairRight, actPairUnit, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (N.X ◁ η[A]),
    braiding_inv_naturality_right_assoc, bimod_one_actLeft, braiding_inv_tensorUnit_left]
  monoidal

namespace BimodulesOverPair

variable [IsIdempotentComplete E] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

/-- From bimodules over the pair to right modules over `A ⊗ B`. -/
def rightModuleFunctor : BimodulesOverPair hA hB ⥤ RightMod (A ⊗ B) where
  obj P := toRightMod ((bimod hA hB).obj P)
  map f := ⟨((bimod hA hB).map f).hom, (actPairUnit_natural ((bimod hA hB).map f)).symm⟩

/-- From right modules over `A ⊗ B` to bimodules over the pair. -/
def ofRightModuleFunctor : RightMod (A ⊗ B) ⥤ BimodulesOverPair hA hB where
  obj M := ofRightMod M
  map {M M'} f :=
    ({ hom := f.1
       left_act_hom := by
         change ((β_ A M.X).hom ≫ M.X ◁ pairLeft A B ≫ M.act) ≫ f.1 =
           A ◁ f.1 ≫ (β_ A M'.X).hom ≫ M'.X ◁ pairLeft A B ≫ M'.act
         rw [braiding_naturality_right_assoc, ← whisker_exchange_assoc, Category.assoc,
           Category.assoc, f.2]
       right_act_hom := by
         change (M.X ◁ pairRight A B ≫ M.act) ≫ f.1 = f.1 ▷ B ≫ M'.X ◁ pairRight A B ≫ M'.act
         rw [← whisker_exchange_assoc, Category.assoc, f.2] } : ofRightMod M ⟶ ofRightMod M')
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

/-- Bimodules over the pair are the same as right modules over `A ⊗ B`. -/
def rightModuleEquivalence : BimodulesOverPair hA hB ≌ RightMod (A ⊗ B) :=
  CategoryTheory.Equivalence.mk (rightModuleFunctor hA hB) (ofRightModuleFunctor hA hB)
    (NatIso.ofComponents
      (fun P => Bimod.isoOfIso (P := (bimod hA hB).obj P)
          (Q := ofRightMod (toRightMod ((bimod hA hB).obj P))) (Iso.refl ((bimod hA hB).obj P).X)
        (by
          change ((bimod hA hB).obj P).actLeft ≫ 𝟙 ((bimod hA hB).obj P).X =
            A ◁ 𝟙 ((bimod hA hB).obj P).X ≫ restrictLeft (toRightMod ((bimod hA hB).obj P))
          exact (Category.comp_id _).trans ((pairLeft_actPairUnit _).symm.trans
            ((congrArg (· ≫ restrictLeft (toRightMod ((bimod hA hB).obj P)))
              (MonoidalCategory.whiskerLeft_id A _)).trans (Category.id_comp _)).symm))
        (by
          change ((bimod hA hB).obj P).actRight ≫ 𝟙 ((bimod hA hB).obj P).X =
            𝟙 ((bimod hA hB).obj P).X ▷ B ≫ restrictRight (toRightMod ((bimod hA hB).obj P))
          exact (Category.comp_id _).trans ((pairRight_actPairUnit _).symm.trans
            ((congrArg (· ≫ restrictRight (toRightMod ((bimod hA hB).obj P)))
              (MonoidalCategory.id_whiskerRight _ B)).trans (Category.id_comp _)).symm)))
      (fun _ => Bimod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (NatIso.ofComponents
      (fun M =>
        { hom := ⟨𝟙 M.X, by
            change actPairUnit (ofRightMod M) ≫ 𝟙 M.X = 𝟙 M.X ▷ (A ⊗ B) ≫ M.act
            rw [actPairUnit_ofRightMod, id_whiskerRight, Category.id_comp]
            exact Category.comp_id _⟩
          inv := ⟨𝟙 M.X, by
            change M.act ≫ 𝟙 M.X = 𝟙 M.X ▷ (A ⊗ B) ≫ actPairUnit (ofRightMod M)
            rw [actPairUnit_ofRightMod, id_whiskerRight, Category.comp_id]
            exact (Category.id_comp _).symm⟩
          hom_inv_id := Subtype.ext (Category.id_comp _)
          inv_hom_id := Subtype.ext (Category.id_comp _) })
      (fun _ => Subtype.ext ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The equivalence keeps the underlying objects and morphisms. -/
def rightModuleEquivalenceForget :
    (rightModuleEquivalence hA hB).functor ⋙ RightMod.forget (A ⊗ B) ≅ underlying hA hB :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm

end BimodulesOverPair

end DefectTQFT
