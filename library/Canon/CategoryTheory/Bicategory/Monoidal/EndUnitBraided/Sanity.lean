import Canon.CategoryTheory.Bicategory.Monoidal.EndUnitBraided
import Canon.Lemmas.Bicategory.BicharacterGray
import Canon.Lemmas.Bicategory.GradedWords.Semisimple
import Canon.Lemmas.Bicategory.GradedWords.Semistrict
import Canon.Lemmas.Bicategory.Semistrict.Basic
import Canon.Lemmas.Checks.MonoidalBicategory.EndUnitBraided
import Canon.TensorCat.DrinfeldCenter.Rigid
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.NormNum.Inv

/-!
# Tests for the braided category of endomorphisms of the unit of a Gray monoid

* In every Gray monoid the braiding goes from the composite `f` after `g` to the composite `g`
  after `f`, it is the inverse of the isomorphism `M.interchange f g`, and it is the inverse of
  the isomorphism `M.endUnitBraiding f g`.
* In the Gray monoid of a bicharacter `c` the braiding of `a` and `b` is the inverse of `c a b`.
  For the bicharacter `2 ^ (m * n)` of the integers the braiding of `1` with itself is `1 / 2`
  and the square of the braiding is not the identity, so the braiding is not a symmetry and it
  is not the isomorphism `M.interchange g f`.  For the sign `(-1) ^ (m * n)` the braiding of `1`
  with itself is `-1` and the braiding is a symmetry.
* In the delooping of the braided category of words of `G`-graded finite sets, a skeleton of the
  `G`-graded vector spaces braided by a bicharacter `c` (a pointed braided fusion category when
  `G` is finite), the braiding that is returned is the braiding `GradedWords.swap c` that the
  category was given, not its inverse: that of the lines of `a` and `b` has the value `c a b`.
* Every braided monoidal category with right duals, for instance a braided fusion category or the
  Drinfeld centre of a fusion category, is the braided category of endomorphisms of the unit object
  of a monoidal 2-category, up to a braided equivalence.
-/

namespace CategoryTheory.Bicategory.GrayMonoid.EndUnitBraidedSanity

open MonoidalCategory MonoidalOpposite BicharacterGray

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : GrayMonoid B)

/-- The braiding of `f` and `g` is a 2-morphism from `g ≫ f`, the composite `f` after `g`, to
`f ≫ g`, the composite `g` after `f`. -/
theorem exists_braiding_hom_eq_mop (f g : M.tensorUnit ⟶ M.tensorUnit) :
    ∃ φ : g ≫ f ⟶ f ≫ g, (M.endUnitBraided.braiding (mop f) (mop g)).hom = φ.mop :=
  ⟨_, rfl⟩

/-- The braiding of `f` and `g` is the inverse of the interchange isomorphism
`M.interchange f g`, which goes from `(f ⊗ 1) ≫ (1 ⊗ g)` to `(1 ⊗ g) ≫ (f ⊗ 1)`. -/
theorem braiding_hom_unmop_heq (f g : M.tensorUnit ⟶ M.tensorUnit) :
    HEq (M.endUnitBraided.braiding (mop f) (mop g)).hom.unmop (M.interchange f g).inv :=
  M.endUnitBraiding_inv f g

/-- The inverse of the braiding of `f` and `g` is the interchange isomorphism
`M.interchange f g`. -/
theorem braiding_inv_unmop_heq (f g : M.tensorUnit ⟶ M.tensorUnit) :
    HEq (M.endUnitBraided.braiding (mop f) (mop g)).inv.unmop (M.interchange f g).hom :=
  M.endUnitBraiding_hom f g

/-- The braiding of `f` and `g` is the inverse of the isomorphism `M.endUnitBraiding f g`. -/
theorem braiding_unmop (f g : M.tensorUnit ⟶ M.tensorUnit) :
    (M.endUnitBraided.braiding (mop f) (mop g)).unmop = (M.endUnitBraiding f g).symm :=
  rfl

/-- The braiding is natural in its first argument: it commutes with horizontal composites of a
2-morphism `η` and an identity. -/
theorem whiskerRight_comp_braiding_hom {f f' : M.tensorUnit ⟶ M.tensorUnit} (η : f ⟶ f')
    (g : M.tensorUnit ⟶ M.tensorUnit) :
    (Bicategory.whiskerLeft g η).mop ≫ (M.endUnitBraided.braiding (mop f') (mop g)).hom =
      (M.endUnitBraided.braiding (mop f) (mop g)).hom ≫ (Bicategory.whiskerRight η g).mop :=
  letI := M.endUnitBraided
  BraidedCategory.braiding_naturality_left (C := (EndMonoidal M.tensorUnit)ᴹᵒᵖ) η.mop (mop g)

/-- The monoidal category of endomorphisms of the unit object is strict: its associator is an
identity. -/
theorem associator_eq_eqToIso (x y z : (EndMonoidal M.tensorUnit)ᴹᵒᵖ) :
    ∃ h : (x ⊗ y) ⊗ z = x ⊗ y ⊗ z, α_ x y z = eqToIso h := by
  have key : ∀ {X Y : (EndMonoidal M.tensorUnit)ᴹᵒᵖ} (h : X = Y),
      (eqToHom h).unmop = eqToHom (congrArg unmop h) := by
    rintro X _ rfl
    rfl
  refine ⟨congrArg mop (Bicategory.Strict.assoc z.unmop y.unmop x.unmop).symm, ?_⟩
  apply Iso.ext
  apply Quiver.Hom.unmop_inj
  have h1 : (α_ x y z).hom.unmop = (Bicategory.associator z.unmop y.unmop x.unmop).inv := rfl
  rw [h1, Bicategory.Strict.associator_eqToIso, eqToIso.hom, key]
  rfl

end General

section Bicharacter

variable {A K : Type} [AddCommMonoid A] [CommMonoid K] (c : A → A → Kˣ)
  (hl : ∀ a a' b, c (a + a') b = c a b * c a' b) (hr : ∀ a b b', c a (b + b') = c a b * c a b')

/-- In the Gray monoid of a bicharacter the tensor product of the endomorphisms `a` and `b` of
the unit object is `b + a`. -/
theorem tensorObj_hom (a b : A) :
    (mop (hom c a) ⊗ mop (hom c b) : (EndMonoidal (gray c hl hr).tensorUnit)ᴹᵒᵖ) =
      mop (hom c (b + a)) :=
  rfl

/-- In the Gray monoid of a bicharacter `c` the braiding of `a` and `b` is the inverse of
`c a b`. -/
theorem braiding_hom_elt (a b : A) :
    Hom₂.elt ((gray c hl hr).endUnitBraided.braiding (mop (hom c a)) (mop (hom c b))).hom.unmop =
      ((c a b)⁻¹ : Kˣ) := by
  have h := (gray c hl hr).endUnitBraiding_inv (hom c a) (hom c b)
  have h' := eq_of_heq h
  change Hom₂.elt ((gray c hl hr).endUnitBraiding (hom c a) (hom c b)).inv = _
  rw [h']
  rfl

end Bicharacter

/-- For the bicharacter `2 ^ (m * n)` of the integers, the braiding of `1` with itself is
`1 / 2`. -/
theorem braiding_hom_elt_twoPow_one_one :
    Hom₂.elt ((gray twoPow twoPow_add_left twoPow_add_right).endUnitBraided.braiding
      (mop (hom twoPow 1)) (mop (hom twoPow 1))).hom.unmop = (2 : ℚ)⁻¹ := by
  rw [braiding_hom_elt]
  simp [twoPow]

/-- For the bicharacter `2 ^ (m * n)` of the integers the braiding is not a symmetry: the square
of the braiding of `1` with itself is not the identity. -/
theorem braiding_comp_braiding_twoPow_ne_id :
    ((gray twoPow twoPow_add_left twoPow_add_right).endUnitBraided.braiding
        (mop (hom twoPow 1)) (mop (hom twoPow 1))).hom ≫
      ((gray twoPow twoPow_add_left twoPow_add_right).endUnitBraided.braiding
        (mop (hom twoPow 1)) (mop (hom twoPow 1))).hom ≠ 𝟙 _ := by
  intro h
  have h' := congrArg (fun φ => Hom₂.elt φ.unmop) h
  simp only [unmop_comp, comp_elt, braiding_hom_elt_twoPow_one_one] at h'
  have h'' : (2 : ℚ)⁻¹ * (2 : ℚ)⁻¹ = 1 := h'
  norm_num at h''

/-- For the sign `(-1) ^ (m * n)` of the integers, the braiding of `1` with itself is `-1`. -/
theorem braiding_hom_elt_sign_one_one :
    Hom₂.elt ((gray sign sign_add_left sign_add_right).endUnitBraided.braiding
      (mop (hom sign 1)) (mop (hom sign 1))).hom.unmop = (-1 : ℤ) := by
  rw [braiding_hom_elt]
  simp

/-- For the sign `(-1) ^ (m * n)` of the integers the braiding is a symmetry. -/
theorem braiding_comp_braiding_sign (a b : ℤ) :
    ((gray sign sign_add_left sign_add_right).endUnitBraided.braiding
        (mop (hom sign a)) (mop (hom sign b))).hom ≫
      ((gray sign sign_add_left sign_add_right).endUnitBraided.braiding
        (mop (hom sign b)) (mop (hom sign a))).hom = 𝟙 _ := by
  apply Quiver.Hom.unmop_inj
  apply elt_injective
  rw [unmop_comp, comp_elt, braiding_hom_elt, braiding_hom_elt, ← Units.val_mul, ← mul_inv,
    sign_mul_sign_comm]
  rfl

section Delooping

open GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]
  (c : Bichar G k)

/-- The endomorphisms of the unit object of the delooping of a braided category of words get its
braiding back: at `mop f` and `mop g`, whose tensor product is `mop (g ≫ f)`, it is the braiding
of the word `g` past the word `f`. -/
theorem braiding_hom_unmop_words (f g : Word G k) :
    ((semistrict c).toGrayMonoid.endUnitBraided.braiding (mop f) (mop g)).hom.unmop =
      GradedWords.swap c g f :=
  (eq_of_heq ((semistrict c).toGrayMonoid.endUnitBraiding_inv f g)).trans rfl

/-- Of the lines of `a` and `b` the braiding has the entry `c a b`. -/
theorem braiding_hom_unmop_lines (a b : G) :
    (GradedWords.Hom.toFun
        ((semistrict c).toGrayMonoid.endUnitBraided.braiding
          (mop (line b : Word G k)) (mop (line a : Word G k))).hom.unmop)
        ([(a, 0)] ++ [(b, 0)]) ([(b, 0)] ++ [(a, 0)]) = c a b := by
  rw [braiding_hom_unmop_words]
  have ha : [(a, 0)] ∈ Ix (line a : Word G k).letters := mem_Ix_line.2 rfl
  have hb : [(b, 0)] ∈ Ix (line b : Word G k).letters := mem_Ix_line.2 rfl
  rw [swap_toFun_append c ha hb, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    deg_singleton, deg_singleton]

/-- **Example.** For every braided monoidal category `C` with right duals, for instance a braided
fusion category, there is a monoidal 2-category with one object, the delooping of `C`, whose braided
category of endomorphisms of the unit object is equivalent to `C` by a braided functor. -/
theorem exists_delooping (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    [BraidedCategory C] :
    ∃ (B : Type u) (_ : Bicategory.{v, u} B) (_ : Bicategory.Strict B) (_ : Unique B)
      (M : GrayMonoid B) (F : C ⥤ (EndMonoidal M.tensorUnit)ᴹᵒᵖ),
      F.IsEquivalence ∧ Nonempty (@Functor.Braided C _ _ _ _ _ _ M.endUnitBraided F) :=
  Checks.MonoidalBicategory.exists_braided_isEquivalence C

/-- **Example.** The Drinfeld centre of a rigid monoidal category `C`, for instance of a fusion
category, is the braided category of endomorphisms of the unit object of a monoidal 2-category, as
it is of the 2-category of `C`-bimodule categories, whose unit object is `C`. -/
theorem exists_endUnitBraided_drinfeldCenter (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] :
    ∃ (B : Type (max u v)) (_ : Bicategory.{v, max u v} B) (_ : Bicategory.Strict B) (_ : Unique B)
      (M : GrayMonoid B) (F : TensorCat.DrinfeldCenter C ⥤ (EndMonoidal M.tensorUnit)ᴹᵒᵖ),
      F.IsEquivalence ∧
        Nonempty (@Functor.Braided (TensorCat.DrinfeldCenter C) _ _ _ _ _ _ M.endUnitBraided F) :=
  exists_delooping (TensorCat.DrinfeldCenter C)

end Delooping

end CategoryTheory.Bicategory.GrayMonoid.EndUnitBraidedSanity
