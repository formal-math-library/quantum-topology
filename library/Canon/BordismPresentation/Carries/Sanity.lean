/-
Tests of the predicate that a homomorphism carries one model to another.
-/
import Canon.BordismPresentation.Carries
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Biequivalence
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.CategoryTheory.Bicategory.Monoidal.StrictHomomorphism
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence
import Canon.Lemmas.BordismPresentation.CarriesStrictness
import Canon.Lemmas.BordismPresentation.CarriesWitnesses
import Canon.Lemmas.BordismPresentation.Universal.Carries

/-!
# Tests of `CarriesTo`

A homomorphism which carries `κ` to `φ` gives tensor products of generating objects and composites
of generating 1-morphisms the composite values, and two such agree on the generators, hence on all
objects where those are the words.  The identity carries a model to itself and to no other: each of a
different object, a different 1-cell and a different 2-cell is detected.  For a strict
homomorphism the generating objects determine all words; without strictness, agreement on the
generators does not determine the unit, nor make the comparisons of tensor products and units
identities.  The free bicategory on the anomaly-free
modular presentation gives an example, and for every model of a presentation some strict
homomorphism out of a free bicategory carries its model to that one.
-/

namespace BordismPresentation.CarriesSanity

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

universe w₁ v₁ u₁ w₂ v₂ u₂ u

open CarriesWitnesses

variable {P : SymmetricMonoidalPresentation.{u}} {M : SymMonBicat.{w₁, v₁, u₁}}
  {N : SymMonBicat.{w₂, v₂, u₂}}

/-- The identity homomorphism carries every model to itself. -/
theorem carriesTo_idHom (κ : P.Model M) : CarriesTo (SymMonBicat.idHom M) κ κ :=
  have hs := SymBicatId.law_symId_isStrict (Sm := M.symmetric)
  ⟨⟨hs.mapId_eq, hs.mapComp_eq, hs.tensor_obj, hs.χ_app, hs.χ_naturality, hs.unit_obj, hs.ι_hom,
    hs.u_eq, hs.ω_eq, hs.γ_eq, hs.δ_eq⟩, fun _ => rfl, fun _ => HEq.rfl,
    fun _ => HEq.rfl, fun _ => HEq.rfl, fun _ => HEq.rfl⟩

/-- A homomorphism carrying `κ` to `φ` sends the value of every binary word to its value, as it
preserves tensor products and units on the nose. -/
theorem word_of {Z : SymmetricMonoidalHomomorphism M N} {κ : P.Model M} {φ : P.Model N}
    (h : CarriesTo Z κ φ) : ∀ a : FreeMonoidalCategory P.gen₀, Z.obj (κ.word a) = φ.word a
  | .of x => h.obj x
  | .unit => h.strict.unit_obj.symm
  | .tensor a b =>
    (h.strict.tensor_obj _ _).symm.trans
      (congrArg₂ N.monoidal.tensorObj (word_of h a) (word_of h b))

/-- A homomorphism carrying `κ` to `φ` sends the value of a word of two letters to the tensor
product of their values. -/
theorem tensor_of {Z : SymmetricMonoidalHomomorphism M N} {κ : P.Model M} {φ : P.Model N}
    (h : CarriesTo Z κ φ) (x y : P.gen₀) :
    Z.obj (M.monoidal.tensorObj (κ.obj x) (κ.obj y)) =
      N.monoidal.tensorObj (φ.obj x) (φ.obj y) :=
  word_of h (.tensor (.of x) (.of y))

/-- A homomorphism carrying `κ` to `φ` sends a composite of two generating 1-morphisms to the
composite of their values, although composites are no clause of the definition. -/
theorem comp_of {Z : SymmetricMonoidalHomomorphism M N} {κ : P.Model M} {φ : P.Model N}
    (h : CarriesTo Z κ φ) {a b c : FreeMonoidalCategory P.gen₀} (x : P.gen₁ a b)
    (y : P.gen₁ b c) : Z.map (κ.hom x ≫ κ.hom y) ≍ φ.hom x ≫ φ.hom y := by
  obtain ⟨e, -⟩ := h.strict.mapComp_eq (κ.hom x) (κ.hom y)
  refine (heq_of_eq e).trans ?_
  have comp_heq : ∀ {p q r p' q' r' : N.carrier} (_ : p = p') (_ : q = q') (_ : r = r')
      {f : p ⟶ q} {g : q ⟶ r} {f' : p' ⟶ q'} {g' : q' ⟶ r'}, f ≍ f' → g ≍ g' →
      f ≫ g ≍ f' ≫ g' := by
    intro p q r p' q' r' h₁ h₂ h₃ f g f' g' hf hg
    subst h₁ h₂ h₃
    rw [eq_of_heq hf, eq_of_heq hg]
  exact comp_heq (word_of h a) (word_of h b) (word_of h c) (h.hom x) (h.hom y)

/-- Two homomorphisms carrying `κ` to the same model agree on the generators. -/
theorem agree {Z Z' : SymmetricMonoidalHomomorphism M N} {κ : P.Model M} {φ : P.Model N}
    (h : CarriesTo Z κ φ) (h' : CarriesTo Z' κ φ) {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (x : P.gen₀) (y : P.gen₁ a b) (z : P.gen₂ f g) :
    Z.obj (κ.obj x) = Z'.obj (κ.obj x) ∧ Z.map (κ.hom y) ≍ Z'.map (κ.hom y) ∧
      Z.map₂ (κ.hom₂ z) ≍ Z'.map₂ (κ.hom₂ z) :=
  ⟨(h.obj x).trans (h'.obj x).symm, (h.hom y).trans (h'.hom y).symm,
    (h.hom₂ z).trans (h'.hom₂ z).symm⟩

/-- The free bicategory on the anomaly-free modular presentation has a model which the identity
carries to itself, its objects being exactly the binary words. -/
theorem exists_example :
    ∃ (F : SymMonBicat.{0, 0, 0}) (κ : anomalyFreeModularPresentation.{0}.Model F),
      Function.Bijective κ.word ∧ CarriesTo (SymMonBicat.idHom F) κ κ := by
  obtain ⟨F, _, ⟨κ, _, _, h, -⟩, -⟩ := anomalyFreeModularPresentation.{0}.exists_isFree
  exact ⟨F, κ, h, carriesTo_idHom κ⟩

/-- Every assignment of values to the generators which satisfies the relations extends: a free
bicategory on the presentation has a generating model, bijective on words, which some homomorphism
carries to that assignment. -/
theorem exists_carriesTo_free (φ : P.Model N) :
    ∃ (F : SymMonBicat.{u, u, u}) (κ : P.Model F) (Z : SymmetricMonoidalHomomorphism F N),
      κ.IsBiequivalence ∧ Function.Bijective κ.word ∧ CarriesTo Z κ φ := by
  obtain ⟨F, hF⟩ := P.exists_isFree
  obtain ⟨κ, Z, hκ', hZ, hκ, -⟩ := Universal.exists_model_homomorphism_carriesTo hF φ
  exact ⟨F, κ, Z, hκ', hκ, hZ.toCarriesTo⟩

/-- A homomorphism other than the identity carries the model on the second object to a different
model, that on the first object. -/
theorem carriesTo_collapse :
    CarriesTo collapseHom (arrowModel PUnit.{1} true 0) (arrowModel PUnit.{1} false 0) where
  strict := collapseHom_isStrict
  obj _ := rfl
  hom _ := heq_of_as _ _ rfl
  source _ := heq_of_as _ _ rfl
  target _ := heq_of_as _ _ rfl
  hom₂ _ := heq₂ _ _

/-- Two homomorphisms out of a bicategory whose objects are the binary words, as those of a free
bicategory are, agree on every object if they carry its generators to one model. -/
theorem agree_obj {Z Z' : SymmetricMonoidalHomomorphism M N} {κ : P.Model M} {φ : P.Model N}
    (h : CarriesTo Z κ φ) (h' : CarriesTo Z' κ φ) (hκ : Function.Surjective κ.word)
    (x : M.carrier) : Z.obj x = Z'.obj x := by
  obtain ⟨a, rfl⟩ := hκ x
  exact (word_of h a).trans (word_of h' a).symm

/-- Agreement on the generators alone is not enough: a homomorphism which sends the generating
object and loop of one model to those of another, but the unit to the second object, is not strict
and does not carry the one to the other. -/
theorem not_carriesTo_shift :
    ¬ CarriesTo shiftHom (arrowModel PUnit.{1} false 0) (arrowModel PUnit.{1} true 0) := fun h =>
  Bool.false_ne_true (congrArg (fun X : LocallyDiscrete (TwoObject PUnit.{1}) => X.as.second)
    ((word_of h .unit))).symm

/-- The identity does not carry a model to one with the other object, although over the trivial
monoid the two objects are equivalent and all 1-cells and 2-cells agree. -/
theorem not_carriesTo_object :
    ¬ CarriesTo (SymMonBicat.idHom (twoObjectBicat PUnit.{1}))
      (arrowModel PUnit.{1} false 0) (arrowModel PUnit.{1} true 0) := fun h =>
  Bool.false_ne_true (congrArg (fun X : LocallyDiscrete (TwoObject PUnit.{1}) => X.as.second)
    (h.obj PUnit.unit))

/-- The identity does not carry a model to one with another loop on the same object. -/
theorem not_carriesTo_loop :
    ¬ CarriesTo (SymMonBicat.idHom (twoObjectBicat ℤ))
      (arrowModel ℤ false 0) (arrowModel ℤ false 1) := fun h =>
  absurd (congrArg Discrete.as (eq_of_heq (h.hom Loop.loop))) (show (0 : ℤ) ≠ 1 by decide)

/-- The identity does not carry a model to one with another 2-cell between the same 1-cells. -/
theorem not_carriesTo_cell :
    ¬ CarriesTo (SymMonBicat.idHom integerBicat) (cellModel 0) (cellModel 1) := fun h =>
  absurd (congrArg ConnectedIntegerModel.val (eq_of_heq (h.hom₂ Cell.cell)))
    (show (0 : ℤ) ≠ 1 by decide)

/-- Strictness is part of carrying: the identity of objects and cells with comparison `1` of
tensor products and `-1` of units sends the generators under a model to themselves, but does not
carry that model to itself. -/
theorem not_carriesTo_offset :
    ¬ CarriesTo offsetHom (arrowModel ℤ false 0) (arrowModel ℤ false 0) := fun h =>
  not_isStrict_offsetHom h.strict

/-- A strict homomorphism carrying `κ` to `φ` takes the unit object to the unit object. -/
theorem unit_of {Z : SymmetricMonoidalHomomorphism M N} {κ : P.Model M} {φ : P.Model N}
    (h : CarriesTo Z κ φ) :
    Z.obj M.monoidal.tensorUnit.unit = N.monoidal.tensorUnit.unit :=
  (word_of h .unit)

/-- The comparison of units is an identity. -/
theorem comparison_unit {Z : SymmetricMonoidalHomomorphism M N} {κ : P.Model M} {φ : P.Model N}
    (h : CarriesTo Z κ φ) :
    Z.toSyllepticMonoidalHomomorphismData.ι.hom = eqToHom (unit_of h).symm :=
  h.strict.ι_hom

/-- The comparison of tensor products is an identity at every pair of objects. -/
theorem comparison_tensor {Z : SymmetricMonoidalHomomorphism M N} {κ : P.Model M}
    {φ : P.Model N} (h : CarriesTo Z κ φ) (x y : M.carrier) :
    ∃ e, Z.toSyllepticMonoidalHomomorphismData.χ.hom.app (x, y) = eqToHom e :=
  ⟨_, h.strict.χ_app x y⟩

end BordismPresentation.CarriesSanity
