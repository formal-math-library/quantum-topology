import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.Bicategory.Presemisimple.LinearisationDim
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearComposite
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearEndModels
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Fusion
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearisedEndo
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearisedEvaluation
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.Biequivalence
import Canon.Lemmas.HigherFusion.FusionTwo.RegularModule
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Preadditive.SingleObj

/-!
# Tests of the 2-category of linear module endofunctors

Translations and identities are objects, and a 1-cell joins two translations only if they are
equal. An endofunctor that is not linear on 2-cells is no object and is joined to none, and complex
conjugation, which is additive, is no object either. All module transformations are 1-cells and all
module modifications are 2-cells, invertible or not. Their composites have the components of those
in the module, and skew sums show the order. For a linearised order with minima the 1-cells between
translations go upwards.

For a monoidal 2-category acting on itself the value at the unit is fully faithful on 2-cells and,
in a linear one, essentially surjective on objects, so over a fusion 2-category every object is a
value and the spaces of 2-cells of `End` are finite-dimensional. For a linearised
monoidal category `End` is that 2-category: evaluation at the unit is essentially surjective on
objects and on 1-cells and fully faithful, and for the permutations of three letters there are
exactly six objects up to equivalence.
-/

namespace HigherFusion.LinearEndSanity

open CategoryTheory Bicategory LinearisedEndo Linearisation
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- Two is prime. -/
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The only unit of the field with two elements is `1`. -/
local instance : Subsingleton (ZMod 2)ˣ := ⟨by decide⟩

/-- The monoidal linearisation of the natural numbers. -/
abbrev natMC : MonoidalBicategory
    (CategoryTheory.Linearisation (ZMod 2) (Discrete (Multiplicative ℕ))) :=
  Linearisation.monoidalBicategory (ZMod 2) (Discrete (Multiplicative ℕ))

/-- The regular module of `natMC`. -/
abbrev natModule := ModuleTwoCategory.regular natMC

/-- The regular module of `natMC` is linear, since the tensor product multiplies scalars. -/
theorem natModule_isLinear : natModule.IsLinear (ZMod 2) :=
  ⟨fun η θ θ' r => hom_ext (by
      show scalar η * (scalar θ + r * scalar θ') =
        scalar η * scalar θ + r * (scalar η * scalar θ')
      ring),
    fun η η' θ r => hom_ext (by
      show (scalar η + r * scalar η') * scalar θ =
        scalar η * scalar θ + r * (scalar η' * scalar θ)
      ring)⟩

/-- Translation by `n` as an object of `End`. -/
def shift (n : ℕ) : LinearModuleEnd (ZMod 2) natModule :=
  ⟨translate (ZMod 2) ⟨Multiplicative.ofAdd n⟩, isLinear_translate (ZMod 2) _⟩

/-- Translations by different numbers are different objects. -/
theorem shift_injective : Function.Injective shift := fun a b h => by
  have e := congrArg (fun X : LinearModuleEnd (ZMod 2) natModule =>
    Multiplicative.toAdd (X.1.obj ⟨⟨1⟩⟩).as.as) h
  simpa [shift, translate, translateFunctor] using e

/-- An endofunctor that sends every 2-cell to `1` is no object of `End`. -/
theorem constOne_not_object :
    ¬ ∃ X : LinearModuleEnd (ZMod 2) (trivialAction natMC), X.1 = constOne natMC :=
  fun ⟨X, e⟩ => not_isLinear_constOne natMC (e ▸ X.2)

/-- Any two endomorphisms of the point in `End` are joined by a 1-cell, since both fix scalars. -/
theorem point_connected :
    ∀ X Y : LinearModuleEnd (ZMod 2) (trivialAction natMC), Nonempty (X ⟶ Y) := fun X Y =>
  (exists_transformation natMC X.1 Y.1 X.2 Y.2).map InducedBicategory.mkHom

/-- Every linear module endofunctor is an object. -/
theorem of_linear (F : ModuleTwoFunctor natModule natModule)
    (h : F.toPseudofunctor.IsLinear (ZMod 2)) :
    ∃ X : LinearModuleEnd (ZMod 2) natModule, X.1 = F :=
  ⟨⟨F, h⟩, rfl⟩

/-- Every module transformation between two objects is a 1-cell. -/
theorem hom_full (X Y : LinearModuleEnd (ZMod 2) natModule) (θ : X.1 ⟶ Y.1) :
    ∃ T : X ⟶ Y, T.hom = θ :=
  ⟨InducedBicategory.mkHom θ, rfl⟩

/-- A 1-cell joins two translations exactly if they are translations by one number. -/
theorem shift_hom_iff (a b : ℕ) : Nonempty (shift a ⟶ shift b) ↔ a = b := by
  refine ⟨fun ⟨T⟩ => ?_, fun e => e ▸ ⟨𝟙 _⟩⟩
  have e := congrArg Multiplicative.toAdd
    (Discrete.eq_of_hom (T.hom.trans.app ⟨⟨Multiplicative.ofAdd 0⟩⟩).as)
  simpa [shift, translate, translateFunctor] using e

/-- Some objects of `End` of the regular module of the natural numbers have no 1-cell between
them. -/
theorem exists_unconnected :
    ∃ X Y : LinearModuleEnd (ZMod 2) natModule, IsEmpty (X ⟶ Y) :=
  ⟨shift 0, shift 1, ⟨fun T => absurd ((shift_hom_iff 0 1).mp ⟨T⟩) Nat.zero_ne_one⟩⟩

/-- In `End` of the point the identity is an object with a 1-cell to every object, and the
endofunctor with constant value `1`, which is not linear, has no transformation to any object. -/
theorem point_identity :
    ∃ X : LinearModuleEnd (ZMod 2) (trivialAction natMC),
      X.1 = ModuleTwoFunctor.id (trivialAction natMC) ∧
        ∀ Y : LinearModuleEnd (ZMod 2) (trivialAction natMC),
          Nonempty (X ⟶ Y) ∧ IsEmpty (constOne natMC ⟶ Y.1) :=
  ⟨⟨ModuleTwoFunctor.id _, isLinear_id (ZMod 2)⟩, rfl, fun Y =>
    ⟨point_connected _ Y, ⟨fun θ => by
      obtain ⟨φ⟩ := exists_transformation natMC Y.1 (idPoint natMC) Y.2
        (isLinear_id (ZMod 2))
      exact (isEmpty_transformation natMC).false (θ ≫ φ)⟩⟩⟩

/-- Every translation, invertible or not, is an object, and its identity has two 2-endomorphisms,
the identity and zero. -/
theorem translation_two_cells (n : ℕ) :
    ∃ X : LinearModuleEnd (ZMod 2) natModule,
      X.1 = translate (ZMod 2) ⟨Multiplicative.ofAdd n⟩ ∧
        ∃ Γ Δ : 𝟙 X ⟶ 𝟙 X, Γ ≠ Δ := by
  have := natModule_isLinear
  have := Linearisation.locallyLinear (k := ZMod 2) (C := Discrete (Multiplicative ℕ))
  refine ⟨shift n, rfl, 𝟙 _, 0, fun e => ?_⟩
  exact absurd (congrArg
    (fun Γ : 𝟙 (shift n) ⟶ 𝟙 (shift n) => scalar (Γ.hom.1.as.app ⟨⟨Multiplicative.ofAdd 0⟩⟩)) e)
    (show ¬ (1 : ZMod 2) = 0 by decide)

section Order

open scoped CategoryTheory.SemilatticeInf

/-- The regular module of the linearised order `false ≤ true`. -/
noncomputable abbrev orderModule :=
  ModuleTwoCategory.regular (Linearisation.monoidalBicategory (ZMod 2) Bool)

/-- The minimum with `a` as an object of `End`. -/
noncomputable def meet (a : Bool) : LinearModuleEnd (ZMod 2) orderModule :=
  ⟨translate (ZMod 2) a, isLinear_translate (ZMod 2) a⟩

/-- In `End` of the linearised order `false ≤ true` a 1-cell leads from the minimum with `a` to the
minimum with `b` exactly if `a ≤ b`. So 1-cells have the direction of the transformations, and
there may be one between two objects and none back. -/
theorem meet_hom_iff (a b : Bool) :
    Nonempty ((LinearModuleEnd.bicategory (ZMod 2) orderModule).Hom (meet a) (meet b)) ↔
      a ≤ b :=
  ⟨fun ⟨T⟩ => leOfHom (T.hom.trans.app ⟨true⟩).as, fun h =>
    let ⟨T, _⟩ := exists_translate_hom (homOfLE h)
    ⟨T⟩⟩

end Order

section Conjugation

universe w₁' v₁' u₁'

/-- The point over the complex numbers: one object and one 1-cell, with the linear maps from `ℂ`
to itself as 2-cells. -/
structure ComplexPoint : Type

/-- Linear maps from `ℂ` to itself commute. -/
theorem complexEnd_comm (f g : Module.End ℂ ℂ) : f * g = g * f := by
  have h : ∀ (f : Module.End ℂ ℂ) (z : ℂ), f z = z * f 1 := fun f z => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine LinearMap.ext_ring ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, h f (g 1), h g (f 1), mul_comm]

instance : Bicategory ComplexPoint where
  Hom _ _ := SingleObj (Module.End ℂ ℂ)
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whisker_exchange _ _ := complexEnd_comm _ _

instance (a b : ComplexPoint) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (SingleObj (Module.End ℂ ℂ)))

instance (a b : ComplexPoint) : Linear ℂ (a ⟶ b) where
  homModule _ _ := inferInstanceAs (Module ℂ (Module.End ℂ ℂ))
  smul_comp _ _ _ r f g := mul_smul_comm (β := Module.End ℂ ℂ) r g f
  comp_smul _ _ _ f r g := smul_mul_assoc (β := Module.End ℂ ℂ) r g f

variable {C : Type u₁'} [Bicategory.{w₁', v₁'} C] (MC : MonoidalBicategory C)

/-- The trivial action on the complex point: the projection. -/
def complexAction : ModuleTwoCategory MC ComplexPoint where
  act := (CategoryTheory.Bicategory.Prod.snd C ComplexPoint).toPseudofunctor
  assoc := Bicategory.Equivalence.id _
  unit := Bicategory.Equivalence.id _
  pentagonator _ _ _ _ := Iso.refl _
  pentagonator_naturality _ _ _ _ := by rfl
  lambda _ _ := Iso.refl _
  lambda_naturality _ _ := by rfl
  mu _ _ := Iso.refl _
  mu_naturality _ _ := by rfl
  associahedron _ _ _ _ _ := by rfl
  unitPrism₂ _ _ _ := by rfl
  unitPrism₃ _ _ _ := by rfl

/-- Complex conjugation of the 2-cells. -/
noncomputable def conj : Module.End ℂ ℂ ≃+* Module.End ℂ ℂ :=
  (starLinearEquiv ℂ (A := ℂ)).conjRingEquiv

/-- The pseudofunctor which conjugates the 2-cells. -/
noncomputable def conjFunctor : ComplexPoint ⥤ᵖ ComplexPoint where
  obj X := X
  map f := f
  map₂ η := conj η
  map₂_id _ := map_one conj
  map₂_comp η θ := map_mul conj (M := Module.End ℂ ℂ) θ η
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ _ := by rfl
  map₂_whisker_right _ _ := by rfl
  map₂_associator _ _ _ := map_one conj
  map₂_left_unitor _ := map_one conj
  map₂_right_unitor _ := map_one conj

/-- Conjugation commutes with the trivial action. -/
noncomputable def conjData : ModuleTwoFunctorData (complexAction MC) (complexAction MC) where
  toPseudofunctor := conjFunctor
  χ := { app := fun _ => 𝟙 _
         naturality := fun _ => Iso.refl _
         naturality_naturality := fun _ => by rfl
         naturality_id := fun _ => map_one conj
         naturality_comp := fun _ _ => map_one conj }
  χ_isEquivalence _ := ⟨Bicategory.Equivalence.id _, rfl⟩

/-- Complex conjugation as a module endofunctor. -/
noncomputable def conjugation : ModuleTwoFunctor (complexAction MC) (complexAction MC) where
  toModuleTwoFunctorData := conjData MC
  ω _ _ _ := Iso.refl _
  ω_naturality _ _ _ := (map_one conj).symm
  γ _ := Iso.refl _
  γ_naturality _ := map_one conj
  assoc_axiom _ _ _ _ := (map_one conj).symm
  unit_axiom _ _ := (map_one conj).symm

/-- Complex conjugation is additive on 2-cells, but not linear, and so is no object of `End`. -/
theorem conjugation_not_object :
    (∀ a b, ((conjugation MC).toPseudofunctor.mapFunctor a b).Additive) ∧
      ¬ ∃ X : LinearModuleEnd ℂ (complexAction MC), X.1 = conjugation MC := by
  refine ⟨fun _ _ => ⟨fun {_ _ f g} => map_add conj f g⟩, fun ⟨X, e⟩ => ?_⟩
  have h : (conjugation MC).toPseudofunctor.IsLinear ℂ := e ▸ X.2
  have h1 : conj (Complex.I • (1 : Module.End ℂ ℂ)) = Complex.I • conj 1 :=
    (h.linear ⟨⟩ ⟨⟩).map_smul (𝟙 (𝟙 (⟨⟩ : ComplexPoint))) Complex.I
  have h2 : -Complex.I = Complex.I := by simpa [conj] using LinearMap.congr_fun h1 1
  exact Complex.I_ne_zero (self_eq_neg.1 h2.symm)

end Conjugation

section Skew

open ChaoticEndo LinearEndModels

attribute [local instance] skewPreadditive skewLinear

/-- In the skew sum a composite of 1-cells applies the first factor first, and identities have the
identity component. -/
theorem skew_comp (φ φ' φ'' : ℕ → ℕ) (x x' x'' y z : ℕ) (m : Skew) :
    num (((skewHom y : skewEnd φ x ⟶ skewEnd φ' x') ≫
      (skewHom z : skewEnd φ' x' ⟶ skewEnd φ'' x'')).hom.trans.app m) = 2 * y + z + 1 ∧
      num ((𝟙 (skewEnd φ x) : skewEnd φ x ⟶ skewEnd φ x).hom.trans.app m) = 0 :=
  ⟨rfl, rfl⟩

end Skew

section Components

universe w w₁ v₁ u₁ w₂ v₂ u₂

variable (k : Type w) [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M} {X Y Z : LinearModuleEnd k A}

/-- The components of identities, composites and whiskerings of 2-cells are those in the
module. -/
theorem two_cell_components {T T' T'' : X ⟶ Y} (Γ : T ⟶ T') (Γ' : T' ⟶ T'') {S S' : Y ⟶ Z}
    (Δ : S ⟶ S') (m : M) :
    (𝟙 T : T ⟶ T).hom.1.as.app m = 𝟙 (T.hom.trans.app m) ∧
      (Γ ≫ Γ').hom.1.as.app m = Γ.hom.1.as.app m ≫ Γ'.hom.1.as.app m ∧
      (Γ ▷ S).hom.1.as.app m = Γ.hom.1.as.app m ▷ S.hom.trans.app m ∧
      (T ◁ Δ).hom.1.as.app m = T.hom.trans.app m ◁ Δ.hom.1.as.app m :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every module modification between two 1-cells is exactly one 2-cell. -/
theorem two_cell_full (T T' : X ⟶ Y) (Γ : T.hom ⟶ T'.hom) : ∃! Δ : T ⟶ T', Δ.hom = Γ :=
  ⟨InducedBicategory.mkHom₂ Γ, rfl, fun _ h => InducedBicategory.hom₂_ext h⟩

end Components

section Linear

variable (k : Type) [Field k] {C : Type} [Bicategory.{0, 0} C] {MC : MonoidalBicategory C}
  {M : Type} [Bicategory.{0, 0} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k M] (A : ModuleTwoCategory MC M) [A.IsLinear k]

/-- Sums and multiples of 2-cells are those of their components. -/
theorem linear_values {X Y : LinearModuleEnd k A} {T T' : X ⟶ Y} (Γ Δ : T ⟶ T') (r : k) (m : M) :
    (Γ + Δ).hom.1.as.app m = Γ.hom.1.as.app m + Δ.hom.1.as.app m ∧
      (r • Γ).hom.1.as.app m = r • Γ.hom.1.as.app m :=
  ⟨rfl, rfl⟩

end Linear

section Regular

universe w₄ w₁' v₁' u₁'

variable (k : Type w₄) [Field k] {C : Type u₁'} [Bicategory.{w₁', v₁'} C]
  {MC : MonoidalBicategory C} [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  {X Y : LinearModuleEnd k (ModuleTwoCategory.regular MC)}

/-- Over a fusion 2-category the space of 2-cells of `End` of the regular module is the space of
2-cells at the unit, and is finite-dimensional. -/
theorem fusion_two_cells (h : IsFusionTwoCategory k MC) (T T' : X ⟶ Y) :
    haveI := h.isLinear.toLocallyLinear
    haveI := isLinear_regular k h.isLinear
    (∃ e : (T ⟶ T') ≃ₗ[k]
        (T.hom.trans.app MC.tensorUnit.unit ⟶ T'.hom.trans.app MC.tensorUnit.unit),
      ∀ Γ, e Γ = Γ.hom.1.as.app MC.tensorUnit.unit) ∧ Module.Finite k (T ⟶ T') := by
  have := h.isLinear.toLocallyLinear
  have := isLinear_regular k h.isLinear
  have : Module.Finite k
      (T.hom.trans.app MC.tensorUnit.unit ⟶ T'.hom.trans.app MC.tensorUnit.unit) :=
    (LocallyLinear.homFinite (k := k) _ _).finiteDimensional_hom _ _
  let e : (T ⟶ T') ≃ₗ[k]
      (T.hom.trans.app MC.tensorUnit.unit ⟶ T'.hom.trans.app MC.tensorUnit.unit) :=
    LinearEquiv.ofBijective
      { toFun := fun Γ => Γ.hom.1.as.app MC.tensorUnit.unit
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } (LinearModuleEnd.evalUnit_bijective T T')
  exact ⟨⟨e, fun _ => rfl⟩, Module.Finite.equiv e.symm⟩

/-- In a fusion 2-category every object is, up to equivalence, the value at the unit of an object
of `End` of the regular module. -/
theorem fusion_objects (h : IsFusionTwoCategory k MC) (c : C) :
    ∃ F : LinearModuleEnd k (ModuleTwoCategory.regular MC),
      Bicategory.Equivalent C (F.1.obj MC.tensorUnit.unit) c :=
  have := isLinear_regular k h.isLinear
  LinearModuleEnd.exists_evalUnit_equivalent k c

/-- For a fusion 2-category `C` evaluation at the unit is a biequivalence from `End` of the
regular module to `C`: the endofunctors of `C` over itself are `C`. -/
theorem fusion_end_eq_self (h : IsFusionTwoCategory k MC) :
    haveI := isLinear_regular k h.isLinear
    (LinearModuleEnd.evaluation k (ModuleTwoCategory.regular MC)
      MC.tensorUnit.unit).IsEquivalence :=
  haveI := isLinear_regular k h.isLinear
  LinearModuleEnd.evaluation_isEquivalence k

end Regular

section Graded

open GradedTwoVect

/-- For a finite group `G` over an algebraically closed field `End` of `2Vect_G^ω` acting on
itself has the identity as an object, with a line of 2-endomorphisms of its identity. -/
theorem graded_identity (k : Type) [Field k] [IsAlgClosed k] {G : Type} [Group G] [Finite G]
    (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω) :
    haveI := (monoidal_isLinear ω hω).toLocallyLinear
    haveI := isLinear_regular k (monoidal_isLinear ω hω)
    IsFusionTwoCategory k (monoidal ω hω) ∧
      ∃ X : LinearModuleEnd k (ModuleTwoCategory.regular (monoidal ω hω)),
        X.1 = ModuleTwoFunctor.id _ ∧ Module.finrank k (𝟙 X ⟶ 𝟙 X) = 1 := by
  have := (monoidal_isLinear ω hω).toLocallyLinear
  have := isLinear_regular k (monoidal_isLinear ω hω)
  let X : LinearModuleEnd k (ModuleTwoCategory.regular (monoidal ω hω)) :=
    ⟨ModuleTwoFunctor.id _, isLinear_id k⟩
  refine ⟨isFusionTwoCategory ω hω, X, rfl, ?_⟩
  obtain ⟨⟨e, -⟩, -⟩ := fusion_two_cells k (isFusionTwoCategory ω hω) (𝟙 X) (𝟙 X)
  rw [LinearEquiv.finrank_eq e]
  refine finrank_eq_one (𝟙 (𝟙 (unitObj k G))) (fun h => ?_) fun w => ⟨Hom₂.mat w () (), ?_⟩
  · exact one_ne_zero (((id_mat (𝟙 (unitObj k G)) () ()).trans (if_pos rfl)).symm.trans
      (congrArg (fun η => Hom₂.mat η () ()) h) : (1 : k) = 0)
  · refine hom₂_ext fun b c => ?_
    cases b
    cases c
    exact (congrArg (Hom₂.mat w () () * ·) ((id_mat (𝟙 (unitObj k G)) () ()).trans
      (if_pos rfl))).trans (mul_one _)

end Graded

section Linearised

open LinearEndModels

attribute [local instance] fact_prime_two subsingleton_units_two

variable {D : Type} [SmallCategory D] [MonoidalCategory D]

/-- Over a monoidal category `D` with two scalars `End` of the regular module is the linearisation
of `D` itself: every object is equivalent to translation by its value at the unit, every morphism
is the value at the unit of a 1-cell between the translations, and that 1-cell is unique up to
isomorphism. -/
theorem linearised_end_eq_self :
    (∀ X : LinearModuleEnd (ZMod 2)
        (ModuleTwoCategory.regular (Linearisation.monoidalBicategory (ZMod 2) D)),
      Bicategory.Equivalent _ (translateEnd
        (X.1.obj (Linearisation.monoidalBicategory (ZMod 2) D).tensorUnit.unit).as) X) ∧
    ∀ {t t' : D} (f : MonoidalCategory.tensorObj (MonoidalCategoryStruct.tensorUnit D) t ⟶
        MonoidalCategory.tensorObj (MonoidalCategoryStruct.tensorUnit D) t'),
      ∃ T : translateEnd t ⟶ translateEnd t',
        (T.hom.trans.app (Linearisation.monoidalBicategory (ZMod 2) D).tensorUnit.unit).as = f ∧
        ∀ T' : translateEnd t ⟶ translateEnd t',
          (T'.hom.trans.app (Linearisation.monoidalBicategory (ZMod 2) D).tensorUnit.unit).as = f →
            Nonempty (T ≅ T') := by
  refine ⟨equivalent_translate, fun {t t'} f => ?_⟩
  obtain ⟨T, hT⟩ := exists_translate_hom
    ((MonoidalCategory.leftUnitor t).inv ≫ f ≫ (MonoidalCategory.leftUnitor t').hom)
  have e : (T.hom.trans.app (Linearisation.monoidalBicategory (ZMod 2) D).tensorUnit.unit).as = f :=
    (hT _).trans (by
      show MonoidalCategoryStruct.whiskerLeft (MonoidalCategoryStruct.tensorUnit D) _ = f
      simp [MonoidalCategory.id_whiskerLeft])
  exact ⟨T, e, fun T' e' =>
    LinearModuleEnd.nonempty_iso_of_evalUnit T T' (Linearisation.cellOfEq (e.trans e'.symm))⟩

/-- In `End` of the linearised permutations a 1-cell joins two translations exactly if they are
translations by one permutation. -/
theorem perm_shift_hom_iff (σ τ : S₃) :
    Nonempty (LinearEndModels.shift σ ⟶ LinearEndModels.shift τ) ↔ σ = τ := by
  refine ⟨fun ⟨T⟩ => ?_, fun e => e ▸ ⟨𝟙 _⟩⟩
  have e := Discrete.eq_of_hom (T.hom.trans.app ⟨⟨(1 : S₃)⟩⟩).as
  exact (one_mul σ).symm.trans (e.trans (one_mul τ))

/-- Every object of `End` of the linearised permutations is equivalent to exactly one
translation, so there are six up to equivalence. -/
theorem perm_existsUnique_translation (X : LinearModuleEnd (ZMod 2) permModule) :
    ∃! σ : S₃, Bicategory.Equivalent _ (LinearEndModels.shift σ) X := by
  obtain ⟨T, T', h, h'⟩ := (equivalent_translate X : Bicategory.Equivalent _
    (translateEnd _) X)
  refine ⟨(X.1.obj (Linearisation.monoidalBicategory (ZMod 2)
    (Discrete S₃)).tensorUnit.unit).as.as, ⟨T, T', h, h'⟩, fun σ hσ => ?_⟩
  obtain ⟨f, -⟩ := hσ
  exact (perm_shift_hom_iff _ _).1 ⟨f ≫ T'⟩

/-- Between two parallel 1-cells of `End` of the linearised permutations there are exactly two
2-cells, one for each scalar. -/
theorem perm_two_cells {X Y : LinearModuleEnd (ZMod 2) permModule} (T T' : X ⟶ Y) :
    Function.Bijective fun Γ : T ⟶ T' => scalar (Γ.hom.1.as.app ⟨⟨(1 : S₃)⟩⟩) :=
  ⟨fun _ _ e => (LinearModuleEnd.evalUnit_bijective T T').1 (hom_ext e), fun r => by
    obtain ⟨Γ, hΓ⟩ := (LinearModuleEnd.evalUnit_bijective T T').2
      ⟨r, Or.inr (Subsingleton.elim _ _)⟩
    exact ⟨Γ, congrArg scalar hΓ⟩⟩

end Linearised

end HigherFusion.LinearEndSanity
