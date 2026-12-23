/-
Tests for the module of a categorical group.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.UnitAutModule
import Canon.Lemmas.CategoricalGroup.CarryCocycle

/-!
# Tests for the conjugation module

* The unit acts trivially and the class of an object acts by conjugation with it.
* In the categorical group of a group acting on an abelian group, with any associator, an object
  acts on a scalar by that action, so the module is the one the categorical group is built from.
* With the action by inversion an odd object moves a scalar.
* The action is read off by whiskering, agrees with conjugation along any duality and is a left
  action for the tensor product; on `ℤ/7` with `ℤ/3` acting by doubling it doubles, and does not
  quadruple as conjugation by the inverse would.
-/

noncomputable section

namespace CategoryTheory.UnitAutModuleSanity

open MonoidalCategory IsCategoricalGroup TensorCat.DeltaCategory GrCategoryModel groupCohomology

attribute [local instance] commGroupAutUnit groupSkeleton

section General

universe u

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]

/-- Conjugation by the unit object is trivial. -/
theorem unitAutModule_one (a : unitAutModule C) : (unitAutModule C).ρ 1 a = a := by simp

/-- The action is conjugation of the unit automorphisms. -/
theorem unitAutModule_toSkeleton (X : C) (a : Aut (𝟙_ C)) :
    (unitAutModule C).ρ (toSkeleton X) (Additive.ofMul a) = Additive.ofMul (conj X a) :=
  rfl

/-- Whiskered with `X`, the element `X ⊗ a ⊗ X⁻¹` on the left is `a` on the right. -/
theorem unitAutModule_whisker (X : C) (a : Aut (𝟙_ C)) :
    (λ_ X).inv ≫ (Additive.toMul ((unitAutModule C).ρ (toSkeleton X) (Additive.ofMul a))).hom ▷ X ≫
        (λ_ X).hom =
      (ρ_ X).inv ≫ X ◁ a.hom ≫ (ρ_ X).hom := by
  rw [unitAutModule_toSkeleton]
  exact congrArg Iso.hom (unitAct_conj X a)

/-- Along any duality between `X` and `X'` the action is conjugation `X ⊗ a ⊗ X'`. -/
theorem unitAutModule_conjugationEnd (X X' : C) [ExactPairing X X'] (a : Aut (𝟙_ C)) :
    conjugationEnd X X' a.hom =
      (Additive.toMul ((unitAutModule C).ρ (toSkeleton X) (Additive.ofMul a))).hom := by
  rw [unitAutModule_toSkeleton]
  exact conjugationEnd_eq X X' a

/-- The action is a left one: `X ⊗ Y` acts first as `Y` and then as `X`. -/
theorem unitAutModule_tensor (X Y : C) (a : Aut (𝟙_ C)) :
    (unitAutModule C).ρ (toSkeleton (X ⊗ Y)) (Additive.ofMul a) =
      (unitAutModule C).ρ (toSkeleton X) ((unitAutModule C).ρ (toSkeleton Y) (Additive.ofMul a)) := by
  exact congrArg Additive.ofMul (DFunLike.congr_fun (conj_tensor X Y) a)

end General

section GrCategory

variable {Γ A : Type} [Group Γ] [CommGroup A] (ρ : Γ →* MulAut A) (ω : Γ × Γ × Γ → A)
  [Fact (letI := MulAction.compHom A ρ; IsMulActionCocycle₃ ω)]

/-- The object of degree `g` acts on the scalar `a` as `g` does on `a`, whatever the associator:
conjugation is `X ⊗ a ⊗ X⁻¹`, not its inverse. -/
theorem scalar_unitAutModule_grCategory (g : Γ) (a : A) :
    scalar (Additive.toMul ((unitAutModule (GrCategory ρ ω)).ρ (toSkeleton (obj ρ ω g))
      (Additive.ofMul (autScalar ρ ω a)))).hom = ρ g a := by
  rw [unitAutModule_toSkeleton]
  exact scalar_conj ρ ω (obj ρ ω g) (autScalar ρ ω a)

/-- In the categorical group of an action the whole module is the abelian group with that
action, whatever the associator. -/
theorem exists_addEquiv_unitAutModule_grCategory :
    ∃ e : unitAutModule (GrCategory ρ ω) ≃+ Additive A, ∀ g x,
      e ((unitAutModule (GrCategory ρ ω)).ρ (toSkeleton (obj ρ ω g)) x) =
        Additive.ofMul (ρ g (e x).toMul) :=
  ⟨MulEquiv.toAdditive
    { toFun := fun a : Aut (𝟙_ (GrCategory ρ ω)) => scalar a.hom
      invFun := autScalar ρ ω
      left_inv := fun _ => Iso.ext (hom_ext rfl)
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => mul_comm _ _ },
    fun g x => congrArg Additive.ofMul (scalar_conj ρ ω (obj ρ ω g) x.toMul)⟩

end GrCategory

section Inversion

/-- The group of order two acting on `ℤ/3` by inversion. -/
def inversion : Multiplicative (ZMod 2) →* MulAut C3 where
  toFun g := if g = 1 then 1 else MulEquiv.inv C3
  map_one' := if_pos rfl
  map_mul' x y := MulEquiv.ext fun a => by
    revert x y a
    decide

instance fact_inversion :
    Fact (@IsMulActionCocycle₃ (Multiplicative (ZMod 2)) C3 _ _
      (MulAction.compHom C3 inversion).toSMul 1) :=
  ⟨@IsMulActionCocycle₃.mk (Multiplicative (ZMod 2)) C3 _ _
    (MulAction.compHom C3 inversion).toSMul 1 fun a _ _ _ => by
      simp [MulAction.compHom_smul_def]⟩

/-- With the action by inversion, the class of the odd object does not fix every automorphism of
the unit: the module of the unit automorphisms carries this action. -/
theorem unitAutModule_inversion :
    (unitAutModule (GrCategory inversion 1)).ρ
        (toSkeleton (obj inversion 1 (Multiplicative.ofAdd 1)))
        (Additive.ofMul (autScalar inversion 1 (Multiplicative.ofAdd 1))) ≠
      Additive.ofMul (autScalar inversion 1 (Multiplicative.ofAdd 1)) := by
  intro h
  have e := congrArg (fun a : Aut (𝟙_ (GrCategory inversion 1)) => scalar a.hom)
    (Additive.ofMul.injective ((unitAutModule_toSkeleton _ _).symm.trans h))
  rw [scalar_conj] at e
  exact absurd e (by decide)

end Inversion

section Doubling

/-- The cyclic group of order seven. -/
abbrev C7 : Type := Multiplicative (ZMod 7)

/-- Doubling, an automorphism of order three of the cyclic group of order seven. -/
def double : MulAut C7 where
  toFun a := a ^ 2
  invFun a := a ^ 4
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- The group of order three acting on `ℤ/7` by powers of doubling. -/
def doubling : C3 →* MulAut C7 where
  toFun g := double ^ g.toAdd.val
  map_one' := MulEquiv.ext fun _ => rfl
  map_mul' x y := MulEquiv.ext fun a => by
    revert x y a
    decide

instance fact_doubling :
    Fact (@IsMulActionCocycle₃ C3 C7 _ _ (MulAction.compHom C7 doubling).toSMul 1) :=
  ⟨@IsMulActionCocycle₃.mk C3 C7 _ _ (MulAction.compHom C7 doubling).toSMul 1
    fun a _ _ _ => by simp [MulAction.compHom_smul_def]⟩

/-- The generator sends `1` to `2`; conjugation by its inverse would send it to `4`. -/
theorem unitAutModule_doubling :
    scalar (Additive.toMul ((unitAutModule (GrCategory doubling 1)).ρ
        (toSkeleton (obj doubling 1 (Multiplicative.ofAdd 1)))
        (Additive.ofMul (autScalar doubling 1 (Multiplicative.ofAdd 1))))).hom =
      Multiplicative.ofAdd 2 := by
  rw [scalar_unitAutModule_grCategory]
  decide

end Doubling

end CategoryTheory.UnitAutModuleSanity

end
