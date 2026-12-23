import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Canon.Lemmas.FurtherTheory.RegularRepresentation
import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Representations of the integers: a compact unit, but tensor products that are not compact

The rational representations of the group `ℤ`, of any dimension, with the tensor product of
representations.

* `IntegerRep.lfpCat`: they form a locally finitely presentable `ℚ`-linear category.
* `IntegerRep.isBilinearCocontinuous_curriedTensor`: the tensor product is linear and cocontinuous
  in each variable.
* `IntegerRep.isFinitelyPresentable_tensorUnit`: the unit, the trivial representation on `ℚ`, is
  compact. It is the coequaliser of the identity of `ℚ[ℤ]` and the translation by `1`.
* `IntegerRep.isFinitelyPresentable_regular`, `IntegerRep.not_isFinitelyPresentable_tensorObj`: the
  regular representation `ℚ[ℤ]` is compact, and `ℚ[ℤ] ⊗ ℚ[ℤ]` is not.

So the category has every property of a tensor category in `Pr^c` except that the tensor product
of two compact objects is compact.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory FurtherTheory

noncomputable section

namespace CategoryTheory.IntegerRep

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The category of rational representations of the group of integers. -/
abbrev Carrier : Type 1 := Action (ModuleCat.{0} ℚ) (Multiplicative ℤ)

/-- The category of rational representations of `ℤ` as a locally finitely presentable `ℚ`-linear
category. -/
def lfpCat : LFPCat.{0, 0, 1} ℚ :=
  @LFPCat.mk _ _ ⟨Carrier⟩ (isLocallyFinitelyPresentable_action ℚ (Multiplicative ℤ))

/-- The tensor product of representations. -/
instance : MonoidalCategory lfpCat :=
  inferInstanceAs (MonoidalCategory Carrier)

/-- The category of rational representations of `ℤ` as a presentable `ℚ`-linear category. -/
def pr : Pr.{0, 0, 1} ℚ :=
  @Pr.mk _ _ Carrier _ _ _ (PrTensorLemmas.isLocallyPresentable_action ℚ (Multiplicative ℤ))

/-- The tensor product of representations of `ℤ` is linear and cocontinuous in each variable. -/
theorem isBilinearCocontinuous_curriedTensor :
    Pr.IsBilinearCocontinuous ℚ (C := pr) (D := pr) (E := pr) (curriedTensor Carrier) :=
  have h := PrTensorLemmas.isPrTensor_action ℚ (Multiplicative ℤ)
  ⟨fun (X : Carrier) => ⟨(inferInstance : (tensorLeft X).Additive),
      (inferInstance : (tensorLeft X).Linear ℚ), h.preservesColimits_tensorLeft X⟩,
    fun (Y : Carrier) => ⟨(inferInstance : (tensorRight Y).Additive),
      (inferInstance : (tensorRight Y).Linear ℚ), h.preservesColimits_tensorRight Y⟩⟩

/-- The regular representation `ℚ[ℤ]`. -/
abbrev regular : Carrier := regularRep ℚ (Multiplicative ℤ)

/-- Two maps from the regular representation agree when they agree on the unit of the group. -/
theorem regular_hom_ext {X : Carrier} {f g : regular ⟶ X}
    (h : f.hom.hom (Finsupp.single 1 1) = g.hom.hom (Finsupp.single 1 1)) : f = g :=
  ((coyonedaRegularRepIso ℚ (Multiplicative ℤ)).app X).toEquiv.injective h

/-- The translation of the regular representation by `1`. -/
def translation : regular ⟶ regular :=
  regularRepHom regular (Finsupp.single (Multiplicative.ofAdd 1) 1)

/-- The sum of the coefficients, a map from the regular representation to the trivial one. -/
def augmentation : regular ⟶ 𝟙_ Carrier :=
  regularRepHom (𝟙_ Carrier) (1 : ℚ)

/-- The value of a map out of the regular representation on the unit of the group. -/
theorem regularRepHom_single_one (X : Carrier) (x : X.V) :
    (regularRepHom X x).hom.hom (Finsupp.single 1 1) = x :=
  ((coyonedaRegularRepIso ℚ (Multiplicative ℤ)).app X).toEquiv.apply_symm_apply x

/-- A vector fixed by the generator `1` is fixed by every integer. -/
theorem ρ_apply_eq_self {X : Carrier} {x : X.V} (h : (X.ρ (Multiplicative.ofAdd 1)).hom x = x)
    (g : Multiplicative ℤ) : (X.ρ g).hom x = x := by
  have hmul (a b : Multiplicative ℤ) : (X.ρ (a * b)).hom x = (X.ρ a).hom ((X.ρ b).hom x) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (X.ρ.map_mul a b)) x
  have hone : (X.ρ 1).hom x = x :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom X.ρ.map_one) x
  have hinv : (X.ρ (Multiplicative.ofAdd (-1))).hom x = x := by
    have h₁ := hmul (Multiplicative.ofAdd (-1)) (Multiplicative.ofAdd 1)
    rw [← ofAdd_add, neg_add_cancel, ofAdd_zero, hone, h] at h₁
    exact h₁.symm
  suffices H : ∀ n : ℤ, (X.ρ (Multiplicative.ofAdd n)).hom x = x from H g.toAdd
  intro n
  induction n using Int.induction_on with
  | zero => exact hone
  | succ n hn => rw [ofAdd_add, hmul, h, hn]
  | pred n hn => rw [sub_eq_add_neg, ofAdd_add, hmul, hinv, hn]

/-- The map from the trivial representation that takes `1` to a given fixed vector. -/
def unitHom (X : Carrier) (x : X.V) (h : (X.ρ (Multiplicative.ofAdd 1)).hom x = x) :
    𝟙_ Carrier ⟶ X where
  hom := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X.V x)
  comm g := ModuleCat.hom_ext (LinearMap.ext_ring (by
    change (1 : ℚ) • x = (X.ρ g).hom ((1 : ℚ) • x)
    rw [one_smul, ρ_apply_eq_self h]))

/-- A map out of the regular representation takes the generator `1` to the translate of the value
on the unit. -/
theorem translation_comp_apply {X : Carrier} (f : regular ⟶ X) :
    (translation ≫ f).hom.hom (Finsupp.single 1 1) =
      (X.ρ (Multiplicative.ofAdd 1)).hom (f.hom.hom (Finsupp.single 1 1)) := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.comm (Multiplicative.ofAdd 1)))
    (Finsupp.single 1 (1 : ℚ))
  refine Eq.trans ?_ h
  refine congrArg f.hom.hom ((regularRepHom_single_one regular _).trans ?_)
  exact ((regularRep_ρ_single _ _ _).trans (by rw [mul_one])).symm

/-- A map out of the trivial representation, composed with the sum of the coefficients, takes the
unit of the group to the value on `1`. -/
theorem augmentation_comp_apply {X : Carrier} (f : 𝟙_ Carrier ⟶ X) :
    (augmentation ≫ f).hom.hom (Finsupp.single 1 1) = f.hom.hom (1 : ℚ) :=
  congrArg f.hom.hom (regularRepHom_single_one (𝟙_ Carrier) (1 : ℚ))

/-- The unit is the coequaliser of the identity of the regular representation and the translation
by `1`. -/
def isColimitAugmentation (w : 𝟙 regular ≫ augmentation = translation ≫ augmentation) :
    IsColimit (Cofork.ofπ augmentation w) :=
  Cofork.IsColimit.mk _
    (fun s => unitHom s.pt (s.π.hom.hom (Finsupp.single 1 1))
      ((translation_comp_apply s.π).symm.trans
        (congrArg (fun f => f.hom.hom (Finsupp.single 1 1)) s.condition).symm))
    (fun _ => regular_hom_ext ((augmentation_comp_apply _).trans (one_smul ℚ _)))
    fun _ m h => Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext_ring
      ((augmentation_comp_apply m).symm.trans
        ((congrArg (fun f => f.hom.hom (Finsupp.single 1 1)) h).trans (one_smul ℚ _).symm))))

/-- The regular representation `ℚ[ℤ]` is compact. -/
theorem isFinitelyPresentable_regular : IsFinitelyPresentable.{0} regular :=
  isFinitelyPresentable_regularRep ℚ (Multiplicative ℤ)

/-- The unit of the tensor product, the trivial representation on `ℚ`, is compact. -/
theorem isFinitelyPresentable_tensorUnit : IsFinitelyPresentable.{0} (𝟙_ Carrier) := by
  have := isFinitelyPresentable_regular
  have w : 𝟙 regular ≫ augmentation = translation ≫ augmentation :=
    regular_hom_ext (translation_comp_apply augmentation).symm
  have (k : WalkingParallelPair) : IsCardinalPresentable
      ((parallelPair (𝟙 regular) translation).obj k) Cardinal.aleph0.{0} := by
    cases k <;> exact this
  exact isCardinalPresentable_of_isColimit _ (isColimitAugmentation w) Cardinal.aleph0.{0}
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)

/-- The tensor square of the regular representation `ℚ[ℤ]` is not compact. -/
theorem not_isFinitelyPresentable_tensorObj : ¬ IsFinitelyPresentable.{0} (regular ⊗ regular) :=
  not_isFinitelyPresentable_regularRep_tensor ℚ (Multiplicative ℤ)

end CategoryTheory.IntegerRep
