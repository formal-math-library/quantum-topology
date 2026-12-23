/-
The monoidal functor induced by a homomorphism of generating families is braided when the
homomorphism respects the braidings of the members.
-/
import Canon.Lemmas.CategoryTheory.RetractFamily.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braided functor induced by a homomorphism of generating families

* `CategoryTheory.MonoidalFamily.braid`: the braiding of two members, as a morphism between
  members; `braid_mul_left`, `braid_mul_right`, `braid_one_left`, `braid_one_right` express the
  braidings with a product or with the unit index through the associators, the unitors and the
  braidings of the factors.
* `CategoryTheory.MonoidalFamilyHom.map_braid_mul_left`, `map_braid_mul_right`,
  `map_braid_one_left`, `map_braid_one_right`: so the pairs of indices whose braiding is
  respected are closed under products and contain the pairs with the unit index.
* `CategoryTheory.MonoidalFamilyHom.exists_braided_functor`: if the first family generates and
  all braidings of members are respected, there is a braided functor that carries the members of the
  first family to those of the second.
* `CategoryTheory.MonoidalFamilyHom.exists_braided_equivalence`: if both families generate and
  all braidings of members are respected, the categories are equivalent as linear braided monoidal
  categories.
-/

namespace CategoryTheory

open MonoidalCategory Limits

universe w v u v' u' uM

namespace MonoidalFamily

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type uM} {mul : M → M → M}
  {one : M} (P : MonoidalFamily C mul one)

/-- The inverse associator of three members, as a morphism between members. -/
def assocInv (m n l : M) : P.obj (mul m (mul n l)) ⟶ P.obj (mul (mul m n) l) :=
  (P.μ m (mul n l)).inv ≫ P.obj m ◁ (P.μ n l).inv ≫ (α_ (P.obj m) (P.obj n) (P.obj l)).inv ≫
    (P.μ m n).hom ▷ P.obj l ≫ (P.μ (mul m n) l).hom

/-- The associator of three members followed by its inverse is the identity. -/
theorem assoc_comp_assocInv (m n l : M) :
    P.assoc m n l ≫ P.assocInv m n l = 𝟙 _ := by
  simp [assoc, assocInv]

/-- The inverse left unitor of a member, as a morphism between members. -/
def leftUnitInv (m : M) : P.obj m ⟶ P.obj (mul one m) :=
  (λ_ (P.obj m)).inv ≫ P.ε.hom ▷ P.obj m ≫ (P.μ one m).hom

/-- The inverse right unitor of a member, as a morphism between members. -/
def rightUnitInv (m : M) : P.obj m ⟶ P.obj (mul m one) :=
  (ρ_ (P.obj m)).inv ≫ P.obj m ◁ P.ε.hom ≫ (P.μ m one).hom

/-- The left unitor of a member followed by its inverse is the identity. -/
theorem leftUnit_comp_leftUnitInv (m : M) : P.leftUnit m ≫ P.leftUnitInv m = 𝟙 _ := by
  simp [leftUnit, leftUnitInv]

/-- The right unitor of a member followed by its inverse is the identity. -/
theorem rightUnit_comp_rightUnitInv (m : M) : P.rightUnit m ≫ P.rightUnitInv m = 𝟙 _ := by
  simp [rightUnit, rightUnitInv]

variable [BraidedCategory C]

/-- The braiding of two members, as a morphism between members. -/
def braid (m n : M) : P.obj (mul m n) ⟶ P.obj (mul n m) :=
  (P.μ m n).inv ≫ (β_ (P.obj m) (P.obj n)).hom ≫ (P.μ n m).hom

/-- The braiding of a product of two members with a third, by the second hexagon. -/
theorem braid_mul_left (m n l : M) :
    P.braid (mul m n) l = P.assoc m n l ≫ P.tensorHom (𝟙 _) (P.braid n l) ≫ P.assocInv m l n ≫
      P.tensorHom (P.braid m l) (𝟙 _) ≫ P.assoc l m n := by
  have h : (β_ (P.obj (mul m n)) (P.obj l)).hom = (P.μ m n).inv ▷ P.obj l ≫
      (β_ (P.obj m ⊗ P.obj n) (P.obj l)).hom ≫ P.obj l ◁ (P.μ m n).hom := by
    rw [BraidedCategory.braiding_naturality_left_assoc]
    simp
  simp only [braid, assoc, assocInv, tensorHom, h, BraidedCategory.braiding_tensor_left_hom,
    id_tensorHom, tensorHom_id, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  simp

/-- The braiding of a member with a product of two members, by the first hexagon. -/
theorem braid_mul_right (m n l : M) :
    P.braid m (mul n l) = P.assocInv m n l ≫ P.tensorHom (P.braid m n) (𝟙 _) ≫ P.assoc n m l ≫
      P.tensorHom (𝟙 _) (P.braid m l) ≫ P.assocInv n l m := by
  have h : (β_ (P.obj m) (P.obj (mul n l))).hom = P.obj m ◁ (P.μ n l).inv ≫
      (β_ (P.obj m) (P.obj n ⊗ P.obj l)).hom ≫ (P.μ n l).hom ▷ P.obj m := by
    rw [BraidedCategory.braiding_naturality_right_assoc]
    simp
  simp only [braid, assoc, assocInv, tensorHom, h, BraidedCategory.braiding_tensor_right_hom,
    id_tensorHom, tensorHom_id, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  simp

/-- The braiding of the unit member with a member. -/
theorem braid_one_left (m : M) : P.braid one m = P.leftUnit m ≫ P.rightUnitInv m := by
  have h : (β_ (P.obj one) (P.obj m)).hom = P.ε.inv ▷ P.obj m ≫
      (β_ (𝟙_ C) (P.obj m)).hom ≫ P.obj m ◁ P.ε.hom := by
    rw [BraidedCategory.braiding_naturality_left_assoc]
    simp
  simp [braid, leftUnit, rightUnitInv, h]

/-- The braiding of a member with the unit member. -/
theorem braid_one_right (m : M) : P.braid m one = P.rightUnit m ≫ P.leftUnitInv m := by
  have h : (β_ (P.obj m) (P.obj one)).hom = P.obj m ◁ P.ε.inv ≫
      (β_ (P.obj m) (𝟙_ C)).hom ≫ P.ε.hom ▷ P.obj m := by
    rw [BraidedCategory.braiding_naturality_right_assoc]
    simp
  simp [braid, rightUnit, leftUnitInv, h]

end MonoidalFamily

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {C' : Type u'} [Category.{v'} C']
  [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  {M : Type uM} {mul : M → M → M} {one : M} {P : MonoidalFamily C mul one}
  {P' : MonoidalFamily C' mul one}

namespace FamilyHom

omit [MonoidalCategory C] [MonoidalCategory C'] in
/-- A right inverse of a morphism goes to the inverse of its image, when the latter has one. -/
theorem map_eq_of_comp_eq_id {N : Type uM} {Q : N → C} {Q' : N → C'} (Φ : FamilyHom k Q Q')
    {a b : N} {f : Q a ⟶ Q b} {g : Q b ⟶ Q a} {g' : Q' b ⟶ Q' a} (h : f ≫ g = 𝟙 (Q a))
    (h' : g' ≫ Φ.hom a b f = 𝟙 (Q' b)) : Φ.hom b a g = g' :=
  calc Φ.hom b a g = (g' ≫ Φ.hom a b f) ≫ Φ.hom b a g := by rw [h', Category.id_comp]
    _ = g' ≫ Φ.hom a a (f ≫ g) := by rw [Category.assoc, Φ.map_comp]
    _ = g' := by rw [h, Φ.map_id, Category.comp_id]

end FamilyHom

namespace MonoidalFamilyHom

variable (Φ : MonoidalFamilyHom k P P')

/-- Inverse associators of members correspond. -/
theorem map_assocInv (m n l : M) : Φ.hom _ _ (P.assocInv m n l) = P'.assocInv m n l :=
  Φ.toFamilyHom.map_eq_of_comp_eq_id (P.assoc_comp_assocInv m n l) <| by
    rw [Φ.map_assoc]
    simp [MonoidalFamily.assoc, MonoidalFamily.assocInv]

/-- Inverse left unitors of members correspond. -/
theorem map_leftUnitInv (m : M) : Φ.hom _ _ (P.leftUnitInv m) = P'.leftUnitInv m :=
  Φ.toFamilyHom.map_eq_of_comp_eq_id (P.leftUnit_comp_leftUnitInv m) <| by
    rw [Φ.map_leftUnit]
    simp [MonoidalFamily.leftUnit, MonoidalFamily.leftUnitInv]

/-- Inverse right unitors of members correspond. -/
theorem map_rightUnitInv (m : M) : Φ.hom _ _ (P.rightUnitInv m) = P'.rightUnitInv m :=
  Φ.toFamilyHom.map_eq_of_comp_eq_id (P.rightUnit_comp_rightUnitInv m) <| by
    rw [Φ.map_rightUnit]
    simp [MonoidalFamily.rightUnit, MonoidalFamily.rightUnitInv]

variable [BraidedCategory C] [BraidedCategory C']

/-- The braidings with a product on the left correspond when those with the factors do. -/
theorem map_braid_mul_left {m n l : M} (h₁ : Φ.hom _ _ (P.braid m l) = P'.braid m l)
    (h₂ : Φ.hom _ _ (P.braid n l) = P'.braid n l) :
    Φ.hom _ _ (P.braid (mul m n) l) = P'.braid (mul m n) l := by
  simp only [MonoidalFamily.braid_mul_left, Φ.map_comp, Φ.map_assoc, Φ.map_tensorHom,
    Φ.map_assocInv, Φ.map_id, h₁, h₂]

/-- The braidings with a product on the right correspond when those with the factors do. -/
theorem map_braid_mul_right {m n l : M} (h₁ : Φ.hom _ _ (P.braid m n) = P'.braid m n)
    (h₂ : Φ.hom _ _ (P.braid m l) = P'.braid m l) :
    Φ.hom _ _ (P.braid m (mul n l)) = P'.braid m (mul n l) := by
  simp only [MonoidalFamily.braid_mul_right, Φ.map_comp, Φ.map_assoc, Φ.map_tensorHom,
    Φ.map_assocInv, Φ.map_id, h₁, h₂]

/-- The braidings of the unit member with a member correspond. -/
theorem map_braid_one_left (m : M) : Φ.hom _ _ (P.braid one m) = P'.braid one m := by
  rw [MonoidalFamily.braid_one_left, MonoidalFamily.braid_one_left, Φ.map_comp, Φ.map_leftUnit,
    Φ.map_rightUnitInv]

/-- The braidings of a member with the unit member correspond. -/
theorem map_braid_one_right (m : M) : Φ.hom _ _ (P.braid m one) = P'.braid m one := by
  rw [MonoidalFamily.braid_one_right, MonoidalFamily.braid_one_right, Φ.map_comp,
    Φ.map_rightUnit, Φ.map_leftUnitInv]

variable [MonoidalPreadditive C] [MonoidalPreadditive C']

/-- The matrix of a braiding: its entries are the braidings of the members, followed by the
tensor products of the entries of the two idempotent matrices. -/
theorem _root_.CategoryTheory.RetractPres.entry_braiding {I J : Type} [Fintype I] [Fintype J]
    {d : I → M} {e : J → M} {Y Z : C} (p : RetractPres P.obj d Y) (q : RetractPres P.obj e Z)
    (x : I × J) (y : J × I) :
    (p.tensor P q).entry (q.tensor P p) (β_ Y Z).hom x y =
      P.braid (d x.1) (e x.2) ≫
        P.tensorHom (q.entry q (𝟙 Z) x.2 y.1) (p.entry p (𝟙 Y) x.1 y.2) := by
  simp only [RetractPres.entry, RetractPres.tensor, MonoidalFamily.braid, MonoidalFamily.tensorHom,
    Category.assoc, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc]

variable {I J : Type} [Fintype I] [Fintype J] {d : I → M} {e : J → M}
  {Y Z : C} {Y' Z' : C'} {p : RetractPres P.obj d Y} {q : RetractPres P.obj e Z}
  {p' : RetractPres P'.obj d Y'} {q' : RetractPres P'.obj e Z'}

/-- The braidings of objects with matched presentations correspond, when those of members do. -/
theorem rel_braiding (hβ : ∀ m n, Φ.hom _ _ (P.braid m n) = P'.braid m n)
    (hp : Φ.Rel p p p' p' (𝟙 Y) (𝟙 Y')) (hq : Φ.Rel q q q' q' (𝟙 Z) (𝟙 Z')) :
    Φ.Rel (p.tensor P q) (q.tensor P p) (p'.tensor P' q') (q'.tensor P' p') (β_ Y Z).hom
      (β_ Y' Z').hom := by
  intro x y
  rw [RetractPres.entry_braiding, RetractPres.entry_braiding, Φ.map_comp, hβ,
    Φ.map_tensorHom, hq x.2 y.1, hp x.1 y.2]

section Extension

variable [HasFiniteBiproducts C'] [IsIdempotentComplete C'] (g : RetractPres.Generates P.obj)
  (hβ : ∀ m n, Φ.hom _ _ (P.braid m n) = P'.braid m n)

/-- The extension of a functor that respects the braidings of the members is braided. -/
noncomputable abbrev transferFunctorBraided : (Φ.transferFunctor g).Braided where
  toMonoidal := (Φ.transferFunctorCoreMonoidal g).toMonoidal
  braided Y Z := by
    have h1 := (Φ.rel_transferFunctorμ g Y Z).comp
      (Φ.toFamilyHom.rel_transferFunctor_map g (β_ Y Z).hom)
    have h2 := (Φ.rel_braiding hβ (Φ.toFamilyHom.rel_id g Y)
      (Φ.toFamilyHom.rel_id g Z)).comp (Φ.rel_transferFunctorμ g Z Y)
    rw [Category.id_comp] at h1
    rw [Category.comp_id] at h2
    exact h1.unique h2

include g hβ in
/-- A linear functor between the full subcategories on two families of objects closed under the
tensor product, compatible with the tensor products and with the braidings of the members, extends
to a braided functor when the first family generates its category. -/
theorem exists_braided_functor :
    ∃ (F : C ⥤ C') (_ : F.Braided) (_ : F.Additive) (e : ∀ m, F.obj (P.obj m) ≅ P'.obj m),
      F.Linear k ∧ ∀ m n (f : P.obj m ⟶ P.obj n),
        F.map f ≫ (e n).hom = (e m).hom ≫ Φ.hom m n f := by
  have hs : ∀ m n (f : P.obj m ⟶ P.obj n), Φ.toFamilyHom.Rel (RetractPres.single P.obj m)
      (RetractPres.single P.obj n) (RetractPres.single P'.obj m) (RetractPres.single P'.obj n) f
      (Φ.hom m n f) := fun m n f i j => by
    rw [RetractPres.entry_single, RetractPres.entry_single]
  have hid : ∀ m, Φ.toFamilyHom.Rel (RetractPres.single P.obj m) (RetractPres.single P.obj m)
      (RetractPres.single P'.obj m) (RetractPres.single P'.obj m) (𝟙 _) (𝟙 _) := fun m =>
    (Φ.map_id m) ▸ hs m m (𝟙 _)
  refine ⟨Φ.transferFunctor g, Φ.transferFunctorBraided g hβ, inferInstance,
    fun m => Φ.toFamilyHom.transferFunctorObjIso g _ _ (hid m), inferInstance, fun m n f => ?_⟩
  have h1 := (Φ.toFamilyHom.rel_transferFunctor_map g f).comp
    (FamilyHom.rel_transferIso_hom (Φ.toFamilyHom.rel_id g (P.obj n)) (hid n) (Iso.refl _))
  have h2 := (FamilyHom.rel_transferIso_hom (Φ.toFamilyHom.rel_id g (P.obj m)) (hid m)
    (Iso.refl _)).comp (hs m n f)
  rw [Iso.refl_hom, Category.comp_id] at h1
  rw [Iso.refl_hom, Category.id_comp] at h2
  exact h1.unique h2

end Extension

include Φ in
/-- Two linear braided monoidal categories with finite direct sums and split idempotents, each
generated under finite direct sums and retracts by a family of objects closed under the tensor
product, are equivalent when the full subcategories on the two families are isomorphic
compatibly with the tensor products and with the braidings of the members: there is a linear
braided equivalence carrying each member of the first family to the member of the second with
the same index, up to isomorphism. -/
theorem exists_braided_equivalence [HasFiniteBiproducts C] [IsIdempotentComplete C]
    [HasFiniteBiproducts C'] [IsIdempotentComplete C'] (g : RetractPres.Generates P.obj)
    (g' : RetractPres.Generates P'.obj) (hΦ : ∀ m n, Function.Bijective (Φ.hom m n))
    (hβ : ∀ m n, Φ.hom _ _ (P.braid m n) = P'.braid m n) :
    ∃ (F : C ⥤ C') (_ : F.Braided) (_ : F.Additive), F.Linear k ∧ F.IsEquivalence ∧
      ∀ m, Nonempty (F.obj (P.obj m) ≅ P'.obj m) :=
  ⟨Φ.transferFunctor g, Φ.transferFunctorBraided g hβ, inferInstance, inferInstance,
    Φ.toFamilyHom.transferFunctor_isEquivalence g hΦ g',
    Φ.toFamilyHom.nonempty_transferFunctor_obj_iso g⟩

end MonoidalFamilyHom

end CategoryTheory
