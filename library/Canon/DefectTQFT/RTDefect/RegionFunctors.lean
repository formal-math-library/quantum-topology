/-
Functors between the products of the ribbon categories of regions.
-/
import Canon.DefectTQFT.RTDefect.FoldedCategory
import Canon.DefectTQFT.RTDefect.RegionCategory
import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.Lemmas.FurtherTheory.RTDefect.FamilyFunctors
import Canon.Lemmas.FurtherTheory.RTDefect.MatFunctor
import Canon.Lemmas.TensorCat.ProdBraided

/-!
# Functors between products of regions

The labels around a defect lie in the product of the categories of the regions that meet there.
An object of the product of fewer regions is one of this product, with units in the further places,
and the algebra of a surface between two of the regions becomes an algebra of it when the factors
of its two sides are put into the places of their regions.  Both are monoidal functors.

## Main definitions

* `FurtherTheory.RTDefect.inclusion hθ h`: the functor `⊠_{s ∈ S} C s ⥤ ⊠_{t ∈ T} C t`, for `S ⊆ T`.
* `FurtherTheory.RTDefect.sides hθ hi hj`: the functor `C i ⊠ (C j)^rev ⥤ ⊠_{s ∈ S} C s`, for
  `i, j ∈ S`.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal

noncomputable section

universe w v u

namespace FurtherTheory.RTDefect

section Members

variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]

/-- The member `j` of a family over `S` continued by units, as a functor of the family. -/
def memberFunctor (S : Finset ι) (j : ι) : Decidable (j ∈ S) → ((∀ s : S, C s) ⥤ C j)
  | .isTrue h => Pi.eval (fun s : S => C s) ⟨j, h⟩
  | .isFalse _ => (Functor.const _).obj (𝟙_ (C j))

/-- The members of a continued family are multiplicative: outside `S` the product of two units is
the unit. -/
instance memberFunctorMonoidal (S : Finset ι) (j : ι) :
    ∀ d : Decidable (j ∈ S), (memberFunctor (C := C) S j d).Monoidal
  | .isTrue h => (inferInstance : (Pi.eval (fun s : S => C s) ⟨j, h⟩).Monoidal)
  | .isFalse _ => Functor.constUnitMonoidalB _

/-- The factor in the region `s` of a pair of objects of the regions `i` and `j`: their tensor
product if `s` is both regions, the object that lies in `s` if `s` is one of them, and the unit if
`s` is neither. -/
def sideFunctor : ∀ {i j s : ι}, Decidable (i = s) → Decidable (j = s) → (C i × C j ⥤ C s)
  | _, _, _, .isTrue rfl, .isTrue rfl => tensor (C _)
  | _, _, _, .isTrue rfl, .isFalse _ => CategoryTheory.Prod.fst _ _
  | _, _, _, .isFalse _, .isTrue rfl => CategoryTheory.Prod.snd _ _
  | _, _, s, .isFalse _, .isFalse _ => (Functor.const _).obj (𝟙_ (C s))

/-- The factors of pairs are multiplicative: in a region on both sides the braiding carries the
second object of the first pair past the first object of the second. -/
instance sideFunctorMonoidal [∀ i, BraidedCategory (C i)] :
    ∀ {i j s : ι} (d : Decidable (i = s)) (d' : Decidable (j = s)),
      (sideFunctor (C := C) d d').Monoidal
  | i, _, _, .isTrue rfl, .isTrue rfl => (inferInstance : (tensor (C i)).Monoidal)
  | _, _, _, .isTrue rfl, .isFalse _ => prodFstMonoidal
  | _, _, _, .isFalse _, .isTrue rfl => prodSndMonoidal
  | _, _, _, .isFalse _, .isFalse _ => Functor.constUnitMonoidalB _

/-- The factor of a pair in a region of `S` is that in the same region among more of them. -/
theorem memberFunctor_obj_sideFunctor_obj {S : Finset ι} {i j t : ι} (hi : i ∈ S) (hj : j ∈ S)
    (p : C i × C j) (d : Decidable (t ∈ S)) (e : Decidable (i = t)) (e' : Decidable (j = t)) :
    (memberFunctor S t d).obj (fun s : S =>
      (sideFunctor (C := C) (Classical.dec (i = s)) (Classical.dec (j = s))).obj p) =
      (sideFunctor e e').obj p := by
  obtain rfl := Subsingleton.elim (Classical.dec (i = t)) e
  obtain rfl := Subsingleton.elim (Classical.dec (j = t)) e'
  cases d with
  | isTrue _ => rfl
  | isFalse h =>
    rw [Subsingleton.elim (Classical.dec (i = t)) (isFalse fun h' => h (h' ▸ hi)),
      Subsingleton.elim (Classical.dec (j = t)) (isFalse fun h' => h (h' ▸ hj))]
    rfl

/-- Another member than the one that is changed stays. -/
theorem memberFunctor_map_update {S : Finset ι} {X Y : ∀ s : S, C s} (f : X ⟶ Y) [DecidableEq S]
    (s : S) (x : X s ⟶ Y s) {i : ι} (hi : i ≠ s) (d : Decidable (i ∈ S)) :
    (memberFunctor (C := C) S i d).map (Y := Y) (show X ⟶ Y from Function.update f s x) =
      (memberFunctor S i d).map f := by
  cases d with
  | isFalse h => rfl
  | isTrue h => exact Function.update_of_ne (fun h' => hi (congrArg Subtype.val h')) _ _

section Linear

variable [∀ i, Preadditive (C i)]

/-- The continued family is additive in each of its members. -/
theorem memberFunctor_map_update_add {S : Finset ι} {X Y : ∀ s : S, C s} (f : X ⟶ Y)
    [DecidableEq S] (s : S) (x y : X s ⟶ Y s) (d : Decidable ((s : ι) ∈ S)) :
    (memberFunctor (C := C) S s d).map (Y := Y) (show X ⟶ Y from Function.update f s (x + y)) =
      (memberFunctor S s d).map (Y := Y) (show X ⟶ Y from Function.update f s x) +
        (memberFunctor S s d).map (Y := Y) (show X ⟶ Y from Function.update f s y) := by
  cases d with
  | isFalse h => exact absurd s.2 h
  | isTrue h =>
    change Function.update f s (x + y) s = Function.update f s x s + Function.update f s y s
    simp only [Function.update_self]

/-- The continued family is linear in each of its members. -/
theorem memberFunctor_map_update_smul {k : Type v} [Field k] [∀ i, Linear k (C i)] {S : Finset ι}
    {X Y : ∀ s : S, C s} (f : X ⟶ Y) [DecidableEq S] (s : S) (a : k) (x : X s ⟶ Y s)
    (d : Decidable ((s : ι) ∈ S)) :
    (memberFunctor (C := C) S s d).map (Y := Y) (show X ⟶ Y from Function.update f s (a • x)) =
      a • (memberFunctor S s d).map (Y := Y) (show X ⟶ Y from Function.update f s x) := by
  cases d with
  | isFalse h => exact absurd s.2 h
  | isTrue h =>
    change Function.update f s (a • x) s = a • Function.update f s x s
    simp only [Function.update_self]

end Linear

section Bilinear

variable {k : Type v} [Field k] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]

omit [∀ i, Linear k (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- In the first region the factor of a pair is additive in the first morphism. -/
theorem sideFunctor_map_add_left {i j : ι} (d : Decidable (i = i)) (d' : Decidable (j = i))
    {p q : C i × C j} (f f' : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    (sideFunctor d d').map (Prod.mkHom (f + f') g : p ⟶ q) =
      (sideFunctor d d').map (Prod.mkHom f g : p ⟶ q) +
        (sideFunctor d d').map (Prod.mkHom f' g : p ⟶ q) := by
  cases d with
  | isFalse h => exact absurd rfl h
  | isTrue _ =>
    cases d' with
    | isFalse _ => rfl
    | isTrue h =>
      subst h
      exact MonoidalPreadditive.add_tensor f f' g

/-- In the first region the factor of a pair is linear in the first morphism. -/
theorem sideFunctor_map_smul_left {i j : ι} (d : Decidable (i = i)) (d' : Decidable (j = i))
    {p q : C i × C j} (a : k) (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    (sideFunctor d d').map (Prod.mkHom (a • f) g : p ⟶ q) =
      a • (sideFunctor d d').map (Prod.mkHom f g : p ⟶ q) := by
  cases d with
  | isFalse h => exact absurd rfl h
  | isTrue _ =>
    cases d' with
    | isFalse _ => rfl
    | isTrue h =>
      subst h
      exact LinearMap.map_smul₂ (tensorHomₗ k p.1 q.1 p.2 q.2) a f g

omit [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] in
/-- In the other regions the factor of a pair does not depend on the first morphism. -/
theorem sideFunctor_map_eq_left {i j s : ι} (h : i ≠ s) (d : Decidable (i = s))
    (d' : Decidable (j = s)) {p q : C i × C j} (f f' : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    (sideFunctor d d').map (Prod.mkHom f g : p ⟶ q) =
      (sideFunctor d d').map (Prod.mkHom f' g : p ⟶ q) := by
  cases d with
  | isTrue h' => exact absurd h' h
  | isFalse _ =>
    cases d' with
    | isFalse _ => rfl
    | isTrue h' =>
      subst h'
      rfl

omit [∀ i, Linear k (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- In the second region the factor of a pair is additive in the second morphism. -/
theorem sideFunctor_map_add_right {i j : ι} (d : Decidable (i = j)) (d' : Decidable (j = j))
    {p q : C i × C j} (f : p.1 ⟶ q.1) (g g' : p.2 ⟶ q.2) :
    (sideFunctor d d').map (Prod.mkHom f (g + g') : p ⟶ q) =
      (sideFunctor d d').map (Prod.mkHom f g : p ⟶ q) +
        (sideFunctor d d').map (Prod.mkHom f g' : p ⟶ q) := by
  cases d' with
  | isFalse h => exact absurd rfl h
  | isTrue _ =>
    cases d with
    | isFalse _ => rfl
    | isTrue h =>
      subst h
      exact MonoidalPreadditive.tensor_add f g g'

/-- In the second region the factor of a pair is linear in the second morphism. -/
theorem sideFunctor_map_smul_right {i j : ι} (d : Decidable (i = j)) (d' : Decidable (j = j))
    {p q : C i × C j} (a : k) (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    (sideFunctor d d').map (Prod.mkHom f (a • g) : p ⟶ q) =
      a • (sideFunctor d d').map (Prod.mkHom f g : p ⟶ q) := by
  cases d' with
  | isFalse h => exact absurd rfl h
  | isTrue _ =>
    cases d with
    | isFalse _ => rfl
    | isTrue h =>
      subst h
      exact (tensorHomₗ k p.1 q.1 p.2 q.2 f).map_smul a g

omit [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] in
/-- In the other regions the factor of a pair does not depend on the second morphism. -/
theorem sideFunctor_map_eq_right {i j s : ι} (h : j ≠ s) (d : Decidable (i = s))
    (d' : Decidable (j = s)) {p q : C i × C j} (f : p.1 ⟶ q.1) (g g' : p.2 ⟶ q.2) :
    (sideFunctor d d').map (Prod.mkHom f g : p ⟶ q) =
      (sideFunctor d d').map (Prod.mkHom f g' : p ⟶ q) := by
  cases d' with
  | isTrue h' => exact absurd h' h
  | isFalse _ =>
    cases d with
    | isFalse _ => rfl
    | isTrue h' =>
      subst h'
      rfl

end Bilinear

end Members

section Inclusion

variable {k : Type v} [Field k] {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)]

/-- For `S ⊆ T` the linear map that continues tensors of morphisms over `S` by the identities of the
units. -/
def continueMap {S T : Finset ι} (h : S ⊆ T) (X Y : FamilyProduct k fun s : S => C s) :
    (X ⟶ Y) →ₗ[k] ((FamilyProduct.mk fun t : T => (memberFunctor S t (Classical.dec _)).obj X.obj :
        FamilyProduct k fun t : T => C t) ⟶
      FamilyProduct.mk fun t : T => (memberFunctor S t (Classical.dec _)).obj Y.obj) :=
  PiTensorProduct.lift
    { toFun := fun f => FamilyProduct.homMk fun t =>
        (memberFunctor S t (Classical.dec _)).map (X := X.obj) (Y := Y.obj) f
      map_update_add' := fun f s x y =>
        FamilyProduct.homMk_eq_add ⟨s, h s.2⟩ (memberFunctor_map_update_add f s x y _)
          (fun _ ht => (memberFunctor_map_update f s _ (fun h' => ht (Subtype.ext h')) _).trans
            (memberFunctor_map_update f s _ (fun h' => ht (Subtype.ext h')) _).symm)
          (fun _ ht => (memberFunctor_map_update f s _ (fun h' => ht (Subtype.ext h')) _).trans
            (memberFunctor_map_update f s _ (fun h' => ht (Subtype.ext h')) _).symm)
      map_update_smul' := fun f s a x =>
        FamilyProduct.homMk_eq_smul a ⟨s, h s.2⟩ (memberFunctor_map_update_smul f s a x _)
          (fun _ ht => (memberFunctor_map_update f s _ (fun h' => ht (Subtype.ext h')) _).trans
            (memberFunctor_map_update f s _ (fun h' => ht (Subtype.ext h')) _).symm) }

/-- A pure tensor of morphisms is continued factor by factor. -/
theorem continueMap_homMk {S T : Finset ι} (h : S ⊆ T) {X Y : FamilyProduct k fun s : S => C s}
    (f : ∀ s, X.obj s ⟶ Y.obj s) :
    continueMap h X Y (FamilyProduct.homMk f) = FamilyProduct.homMk fun t : T =>
      (memberFunctor S t (Classical.dec _)).map (X := X.obj) (Y := Y.obj) f :=
  PiTensorProduct.lift.tprod _

/-- Identities of families are continued to identities. -/
theorem continueMap_id {S T : Finset ι} (h : S ⊆ T) (X : FamilyProduct k fun s : S => C s) :
    continueMap h X X (𝟙 X) = 𝟙 _ :=
  (continueMap_homMk h _).trans
    (congrArg _ (funext fun t => (memberFunctor S t _).map_id X.obj))

/-- Composites of tensors of morphisms are continued to composites. -/
theorem continueMap_comp {S T : Finset ι} (h : S ⊆ T) {X Y Z : FamilyProduct k fun s : S => C s}
    (s : X ⟶ Y) (t : Y ⟶ Z) :
    continueMap h X Z (s ≫ t) = continueMap h X Y s ≫ continueMap h Y Z t := by
  induction s using FamilyProduct.hom_induction with
  | add s s' hs hs' => rw [Preadditive.add_comp, map_add, map_add, Preadditive.add_comp, hs, hs']
  | smul_homMk a f =>
    induction t using FamilyProduct.hom_induction with
    | add t t' ht ht' => rw [Preadditive.comp_add, map_add, map_add, Preadditive.comp_add, ht, ht']
    | smul_homMk b g =>
      rw [Linear.smul_comp, Linear.comp_smul, map_smul, map_smul, map_smul, map_smul,
        Linear.smul_comp, Linear.comp_smul]
      refine congrArg (fun z => a • b • z) ((congrArg _ (FamilyProduct.homMk_comp_homMk f g)).trans
        ((continueMap_homMk h _).trans (Eq.trans (congrArg _ (funext fun t => ?_))
          ((congrArg₂ (· ≫ ·) (continueMap_homMk h f) (continueMap_homMk h g)).trans
            (FamilyProduct.homMk_comp_homMk _ _)).symm)))
      exact (memberFunctor S t _).map_comp (X := X.obj) (Y := Y.obj) (Z := Z.obj) f g

variable [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]

/-- The comparison of a continued family with tensor products: outside `S` the product of two units
is the unit. -/
def continueTensor (S T : Finset ι) (X Y : FamilyProduct k fun s : S => C s) :
    (FamilyProduct.mk fun t : T => (memberFunctor S t (Classical.dec _)).obj X.obj :
        FamilyProduct k fun t : T => C t) ⊗
        (FamilyProduct.mk fun t : T => (memberFunctor S t (Classical.dec _)).obj Y.obj) ⟶
      FamilyProduct.mk fun t : T => (memberFunctor S t (Classical.dec _)).obj (X ⊗ Y).obj :=
  FamilyProduct.homMk fun t => μ (memberFunctor S t (Classical.dec _)) X.obj Y.obj

/-- The comparisons with tensor products are natural for all morphisms of the linear product. -/
theorem continueMap_tensorHom {S T : Finset ι} (h : S ⊆ T)
    {X X' Y Y' : FamilyProduct k fun s : S => C s} (s : X ⟶ X') (t : Y ⟶ Y') :
    (continueMap h X X' s ⊗ₘ continueMap h Y Y' t) ≫ continueTensor S T X' Y' =
      continueTensor S T X Y ≫ continueMap h (X ⊗ Y) (X' ⊗ Y') (s ⊗ₘ t) := by
  induction s using FamilyProduct.hom_induction with
  | add s s' hs hs' =>
    rw [map_add, MonoidalPreadditive.add_tensor, Preadditive.add_comp, hs, hs',
      MonoidalPreadditive.add_tensor, map_add, Preadditive.comp_add]
  | smul_homMk a f =>
    induction t using FamilyProduct.hom_induction with
    | add t t' ht ht' =>
      rw [map_add, MonoidalPreadditive.tensor_add, Preadditive.add_comp, ht, ht',
        MonoidalPreadditive.tensor_add, map_add, Preadditive.comp_add]
    | smul_homMk b g =>
      rw [map_smul, map_smul, smul_tensorHom_smul, smul_tensorHom_smul, Linear.smul_comp,
        Linear.smul_comp, map_smul, map_smul, Linear.comp_smul, Linear.comp_smul]
      refine congrArg (fun z => a • b • z) ?_
      refine (congrArg (· ≫ _) ((congrArg₂ (· ⊗ₘ ·) (continueMap_homMk h f)
        (continueMap_homMk h g)).trans (FamilyProduct.tensorHomₗ_homMk _ _))).trans
        ((FamilyProduct.homMk_comp_homMk _ _).trans (Eq.trans (congrArg _ (funext fun t => ?_))
          ((congrArg (_ ≫ ·) ((congrArg _ (FamilyProduct.tensorHomₗ_homMk _ _)).trans
            (continueMap_homMk h _))).trans (FamilyProduct.homMk_comp_homMk _ _)).symm))
      exact μ_natural (memberFunctor S t _) (X := X.obj) (Y := X'.obj) (X' := Y.obj) (Y' := Y'.obj)
        f g

/-- The comparisons are natural in the first family. -/
theorem continueTensor_natural_left {S T : Finset ι} (h : S ⊆ T)
    {X Y : FamilyProduct k fun s : S => C s} (f : X ⟶ Y) (Z : FamilyProduct k fun s : S => C s) :
    continueMap h X Y f ▷ _ ≫ continueTensor S T Y Z =
      continueTensor S T X Z ≫ continueMap h (X ⊗ Z) (Y ⊗ Z) (f ▷ Z) := by
  have := continueMap_tensorHom h f (𝟙 Z)
  rwa [continueMap_id, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id] at this

/-- The comparisons are natural in the second family. -/
theorem continueTensor_natural_right {S T : Finset ι} (h : S ⊆ T)
    {X Y : FamilyProduct k fun s : S => C s} (Z : FamilyProduct k fun s : S => C s) (f : X ⟶ Y) :
    _ ◁ continueMap h X Y f ≫ continueTensor S T Z Y =
      continueTensor S T Z X ≫ continueMap h (Z ⊗ X) (Z ⊗ Y) (Z ◁ f) := by
  have := continueMap_tensorHom h (𝟙 Z) f
  rwa [continueMap_id, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom] at this

/-- The comparisons are associative. -/
theorem continueTensor_associativity {S T : Finset ι} (h : S ⊆ T)
    (X Y Z : FamilyProduct k fun s : S => C s) :
    continueTensor S T X Y ▷ _ ≫ continueTensor S T (X ⊗ Y) Z ≫ continueMap h _ _ (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ _ ◁ continueTensor S T Y Z ≫ continueTensor S T X (Y ⊗ Z) :=
  (congrArg (fun z => _ ≫ _ ≫ z) (continueMap_homMk h _)).trans
    ((FamilyProduct.ofFactors k fun t : T =>
      memberFunctor (C := C) S t (Classical.dec _)).laxMonoidal.associativity X Y Z)

/-- The comparison of the unit of a continued family. -/
def continueUnit (k : Type v) [Field k] [∀ i, Linear k (C i)] [∀ i, MonoidalLinear k (C i)]
    (S T : Finset ι) :
    𝟙_ (FamilyProduct k fun t : T => C t) ⟶
      FamilyProduct.mk fun t : T => (memberFunctor S t (Classical.dec _)).obj (𝟙_ (∀ s : S, C s)) :=
  FamilyProduct.homMk fun t => ε (memberFunctor S t (Classical.dec _))

/-- The comparisons are unital on the left. -/
theorem continueTensor_left_unitality {S T : Finset ι} (h : S ⊆ T)
    (X : FamilyProduct k fun s : S => C s) :
    (λ_ _).hom = continueUnit k S T ▷ _ ≫
      continueTensor S T (𝟙_ (FamilyProduct k fun s : S => C s)) X ≫
        continueMap h _ _ (λ_ X).hom :=
  ((FamilyProduct.ofFactors k fun t : T =>
    memberFunctor (C := C) S t (Classical.dec _)).laxMonoidal.left_unitality X).trans
      (congrArg (fun z => _ ≫ _ ≫ z) (continueMap_homMk h _)).symm

/-- The comparisons are unital on the right. -/
theorem continueTensor_right_unitality {S T : Finset ι} (h : S ⊆ T)
    (X : FamilyProduct k fun s : S => C s) :
    (ρ_ _).hom = _ ◁ continueUnit k S T ≫
      continueTensor S T X (𝟙_ (FamilyProduct k fun s : S => C s)) ≫
        continueMap h _ _ (ρ_ X).hom :=
  ((FamilyProduct.ofFactors k fun t : T =>
    memberFunctor (C := C) S t (Classical.dec _)).laxMonoidal.right_unitality X).trans
      (congrArg (fun z => _ ≫ _ ≫ z) (continueMap_homMk h _)).symm

variable [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsRibbon (θ i))

/-- The monoidal functor on families that continues a family over `S` by units. -/
def familyInclusion {S T : Finset ι} (h : S ⊆ T) :
    LaxMonoidalFunctor (familyCategory k hθ S).Obj (familyCategory k hθ T).Obj where
  obj X := FamilyProduct.mk fun t : T => (memberFunctor S t (Classical.dec _)).obj X
  map {X Y} s := continueMap h X Y s
  map_id := continueMap_id h
  map_comp := continueMap_comp h
  laxMonoidal :=
    { ε := FamilyProduct.homMk (p := 𝟙_ (familyCategory k hθ T).Obj) fun t =>
        ε (memberFunctor S t (Classical.dec _))
      μ := fun X Y => FamilyProduct.homMk fun t => μ (memberFunctor S t (Classical.dec _)) X Y
      μ_natural_left := continueTensor_natural_left h
      μ_natural_right := continueTensor_natural_right h
      associativity := continueTensor_associativity h
      left_unitality := continueTensor_left_unitality h
      right_unitality := continueTensor_right_unitality h }

instance familyInclusion_additive {S T : Finset ι} (h : S ⊆ T) :
    (familyInclusion (k := k) hθ h).toFunctor.Additive where
  map_add {X Y f g} := map_add (continueMap h X Y) f g

/-- The monoidal functor **from the product of the regions in `S` to that of the regions in a larger
set `T`** that continues the families of objects by unit objects: `X ↦ X ⊠ 𝟙 ⊠ ⋯ ⊠ 𝟙`.

See more: kong-anyon-condensation-tensor p.29
Convention: for products of any number of regions, where the source has one region and a second. -/
def inclusion {S T : Finset ι} (h : S ⊆ T) :
    LaxMonoidalFunctor (regionCategory k hθ S).Obj (regionCategory k hθ T).Obj :=
  completedFunctor (C := ⟨(familyCategory k hθ S).Obj⟩) (D := ⟨(familyCategory k hθ T).Obj⟩)
    (familyInclusion hθ h).toFunctor

end Inclusion

section Sides

variable {k : Type v} [Field k] {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)]
  [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]

/-- The linear map that carries a tensor of two morphisms, one in each of the regions `i` and `j`,
to the tensor of its factors in the regions of `S`. -/
def sideMap {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (p q : LinearProduct k (C i) (C j)) :
    (p ⟶ q) →ₗ[k] ((FamilyProduct.mk fun s : S =>
        (sideFunctor (Classical.dec (i = s)) (Classical.dec (j = s))).obj p :
          FamilyProduct k fun s : S => C s) ⟶
      FamilyProduct.mk fun s : S =>
        (sideFunctor (Classical.dec (i = s)) (Classical.dec (j = s))).obj q) :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun f g => FamilyProduct.homMk fun _ =>
      (sideFunctor _ _).map (X := p) (Y := q) (Prod.mkHom f g))
    (fun f f' g => FamilyProduct.homMk_eq_add ⟨i, hi⟩ (sideFunctor_map_add_left _ _ f f' g)
      (fun _ hs => sideFunctor_map_eq_left (fun h => hs (Subtype.ext h.symm)) _ _ _ _ g)
      (fun _ hs => sideFunctor_map_eq_left (fun h => hs (Subtype.ext h.symm)) _ _ _ _ g))
    (fun a f g => FamilyProduct.homMk_eq_smul a ⟨i, hi⟩ (sideFunctor_map_smul_left _ _ a f g)
      (fun _ hs => sideFunctor_map_eq_left (fun h => hs (Subtype.ext h.symm)) _ _ _ _ g))
    (fun f g g' => FamilyProduct.homMk_eq_add ⟨j, hj⟩ (sideFunctor_map_add_right _ _ f g g')
      (fun _ hs => sideFunctor_map_eq_right (fun h => hs (Subtype.ext h.symm)) _ _ f _ _)
      (fun _ hs => sideFunctor_map_eq_right (fun h => hs (Subtype.ext h.symm)) _ _ f _ _))
    (fun a f g => FamilyProduct.homMk_eq_smul a ⟨j, hj⟩ (sideFunctor_map_smul_right _ _ a f g)
      (fun _ hs => sideFunctor_map_eq_right (fun h => hs (Subtype.ext h.symm)) _ _ f _ _)))

/-- Identities of pairs are carried to identities. -/
theorem sideMap_id {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (p : LinearProduct k (C i) (C j)) : sideMap hi hj p p (𝟙 p) = 𝟙 _ :=
  congrArg FamilyProduct.homMk (funext fun _ => (sideFunctor _ _).map_id p)

/-- Composites of tensors of two morphisms are carried to composites. -/
theorem sideMap_comp {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    {p q r : LinearProduct k (C i) (C j)} (s : p ⟶ q) (t : q ⟶ r) :
    sideMap hi hj p r (s ≫ t) = sideMap hi hj p q s ≫ sideMap hi hj q r t := by
  induction s using LinearProduct.hom_induction with
  | add s s' hs hs' => rw [Preadditive.add_comp, map_add, map_add, Preadditive.add_comp, hs, hs']
  | homMk f g =>
    induction t using LinearProduct.hom_induction with
    | add t t' ht ht' => rw [Preadditive.comp_add, map_add, map_add, Preadditive.comp_add, ht, ht']
    | homMk f' g' =>
      rw [LinearProduct.homMk_comp_homMk]
      exact (congrArg FamilyProduct.homMk (funext fun _ => (sideFunctor _ _).map_comp
        (X := p) (Y := q) (Z := r) (Prod.mkHom f g) (Prod.mkHom f' g'))).trans
          (FamilyProduct.homMk_comp_homMk _ _).symm

variable [∀ i, BraidedCategory (C i)]

/-- The comparison with tensor products of pairs: in a region on both sides the braiding carries the
second member of the first pair past the first member of the second. -/
def sideTensor (S : Finset ι) {i j : ι} (p q : LinearProduct k (C i) (C j)) :
    (FamilyProduct.mk fun s : S =>
        (sideFunctor (Classical.dec (i = s)) (Classical.dec (j = s))).obj p :
          FamilyProduct k fun s : S => C s) ⊗ (FamilyProduct.mk fun s : S =>
        (sideFunctor (Classical.dec (i = s)) (Classical.dec (j = s))).obj q) ⟶
      FamilyProduct.mk fun s : S =>
        (sideFunctor (Classical.dec (i = s)) (Classical.dec (j = s))).obj (p ⊗ q) :=
  FamilyProduct.homMk fun _ => μ (sideFunctor _ _) p q

/-- The comparisons with tensor products are natural for all morphisms of pairs. -/
theorem sideMap_tensorHom {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    {p p' q q' : LinearProduct k (C i) (C j)} (s : p ⟶ p') (t : q ⟶ q') :
    (sideMap hi hj p p' s ⊗ₘ sideMap hi hj q q' t) ≫ sideTensor S p' q' =
      sideTensor S p q ≫ sideMap hi hj (p ⊗ q) (p' ⊗ q') (s ⊗ₘ t) := by
  induction s using LinearProduct.hom_induction with
  | add s s' hs hs' =>
    rw [map_add, MonoidalPreadditive.add_tensor, Preadditive.add_comp, hs, hs',
      MonoidalPreadditive.add_tensor, map_add, Preadditive.comp_add]
  | homMk f g =>
    induction t using LinearProduct.hom_induction with
    | add t t' ht ht' =>
      rw [map_add, MonoidalPreadditive.tensor_add, Preadditive.add_comp, ht, ht',
        MonoidalPreadditive.tensor_add, map_add, Preadditive.comp_add]
    | homMk f' g' =>
      refine (congrArg (· ≫ _) (FamilyProduct.tensorHomₗ_homMk _ _)).trans
        ((FamilyProduct.homMk_comp_homMk _ _).trans (Eq.trans (congrArg _ (funext fun s => ?_))
          (FamilyProduct.homMk_comp_homMk _ _).symm))
      exact μ_natural (sideFunctor _ _) (X := p) (Y := p') (X' := q) (Y' := q') (Prod.mkHom f g)
        (Prod.mkHom f' g')

/-- The comparisons are natural in the first pair. -/
theorem sideTensor_natural_left {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    {p q : LinearProduct k (C i) (C j)} (s : p ⟶ q) (r : LinearProduct k (C i) (C j)) :
    sideMap hi hj p q s ▷ _ ≫ sideTensor S q r =
      sideTensor S p r ≫ sideMap hi hj (p ⊗ r) (q ⊗ r) (s ▷ r) := by
  have := sideMap_tensorHom hi hj s (𝟙 r)
  rwa [sideMap_id, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id] at this

/-- The comparisons are natural in the second pair. -/
theorem sideTensor_natural_right {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    {p q : LinearProduct k (C i) (C j)} (r : LinearProduct k (C i) (C j)) (s : p ⟶ q) :
    _ ◁ sideMap hi hj p q s ≫ sideTensor S r q =
      sideTensor S r p ≫ sideMap hi hj (r ⊗ p) (r ⊗ q) (r ◁ s) := by
  have := sideMap_tensorHom hi hj (𝟙 r) s
  rwa [sideMap_id, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom] at this

/-- The comparison of the unit. -/
def sideUnit (k : Type v) [Field k] [∀ i, Linear k (C i)] [∀ i, MonoidalLinear k (C i)]
    (S : Finset ι) (i j : ι) :
    𝟙_ (FamilyProduct k fun s : S => C s) ⟶ FamilyProduct.mk fun s : S =>
      (sideFunctor (Classical.dec (i = s)) (Classical.dec (j = s))).obj (𝟙_ (C i × C j)) :=
  FamilyProduct.homMk fun _ => ε (sideFunctor _ _)

/-- The comparisons are associative. -/
theorem sideTensor_associativity {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (p q r : LinearProduct k (C i) (C j)) :
    sideTensor S p q ▷ _ ≫ sideTensor S (p ⊗ q) r ≫ sideMap hi hj _ _ (α_ p q r).hom =
      (α_ _ _ _).hom ≫ _ ◁ sideTensor S q r ≫ sideTensor S p (q ⊗ r) :=
  (FamilyProduct.ofFactors k fun s : S => sideFunctor (C := C) (Classical.dec (i = s))
    (Classical.dec (j = s))).laxMonoidal.associativity p q r

/-- The comparisons are unital on the left. -/
theorem sideTensor_left_unitality {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (p : LinearProduct k (C i) (C j)) :
    (λ_ _).hom = sideUnit k S i j ▷ _ ≫ sideTensor S (𝟙_ (LinearProduct k (C i) (C j))) p ≫
      sideMap hi hj _ _ (λ_ p).hom :=
  (FamilyProduct.ofFactors k fun s : S => sideFunctor (C := C) (Classical.dec (i = s))
    (Classical.dec (j = s))).laxMonoidal.left_unitality p

/-- The comparisons are unital on the right. -/
theorem sideTensor_right_unitality {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (p : LinearProduct k (C i) (C j)) :
    (ρ_ _).hom = _ ◁ sideUnit k S i j ≫ sideTensor S p (𝟙_ (LinearProduct k (C i) (C j))) ≫
      sideMap hi hj _ _ (ρ_ p).hom :=
  (FamilyProduct.ofFactors k fun s : S => sideFunctor (C := C) (Classical.dec (i = s))
    (Classical.dec (j = s))).laxMonoidal.right_unitality p

end Sides

section Folded

variable {k : Type v} [Field k] {ι : Type w} {C : ι → Type (v + 1)} [∀ i, Category.{v} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)]
  [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)]
  [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsRibbon (θ i))

/-- The monoidal functor that puts the two objects of a pair into the places of their regions. -/
def familySides {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    LaxMonoidalFunctor (foldedPairs k (C i) (C j)) (familyCategory k hθ S).Obj where
  obj p := FamilyProduct.mk fun s : S =>
    (sideFunctor (Classical.dec (i = s)) (Classical.dec (j = s))).obj p
  map {p q} s := sideMap hi hj p q s
  map_id := sideMap_id hi hj
  map_comp := sideMap_comp hi hj
  laxMonoidal :=
    { ε := FamilyProduct.homMk (p := 𝟙_ (familyCategory k hθ S).Obj) fun _ => ε (sideFunctor _ _)
      μ := fun p q => FamilyProduct.homMk fun _ => μ (sideFunctor _ _) p q
      μ_natural_left := sideTensor_natural_left hi hj
      μ_natural_right := sideTensor_natural_right hi hj
      associativity := sideTensor_associativity hi hj
      left_unitality := sideTensor_left_unitality hi hj
      right_unitality := sideTensor_right_unitality hi hj }

instance familySides_additive {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    (familySides (k := k) hθ hi hj).toFunctor.Additive where
  map_add {p q s t} := map_add (sideMap hi hj p q) s t

/-- The monoidal functor **of the two sides of a surface** between the regions `i` and `j`, from the
category of its algebras to the product of the regions in a set `S` that contains both.

It carries `X ⊠ Y` to the family with `X` in the place of `i`, `Y` in that of `j` and units in the
others, or, if `i = j`, with `X ⊗ Y` in this place.  There the product of `X ⊗ Y` and `X' ⊗ Y'` is
compared with `(X ⊗ X') ⊗ (Y ⊗ Y')` by the braiding of `Y` and `X'`, so that the algebra `A ⊠ B`
becomes the tensor product of the algebras `A` and `B`.

See more: kong-anyon-condensation-tensor p.46
Convention: the source has one region, for which this is the tensor product; the comparison takes the braiding `Y ⊗ X' ⟶ X' ⊗ Y`, as Mathlib's tensor product of monoids does, the second side of a surface lying in front; half-braidings that put the first side in front give the other crossing. -/
def sides {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    LaxMonoidalFunctor (foldedCategory k (hθ i) (hθ j)).Obj (regionCategory k hθ S).Obj :=
  completedFunctor (D := ⟨(familyCategory k hθ S).Obj⟩) (familySides hθ hi hj).toFunctor

/-- The sides of a surface among more regions. -/
theorem inclusion_obj_sides_obj {S T : Finset ι} (h : S ⊆ T) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (A : (foldedCategory k (hθ i) (hθ j)).Obj) :
    (inclusion hθ h).obj ((sides hθ hi hj).obj A) = (sides hθ (h hi) (h hj)).obj A :=
  completedFunctor_obj_obj (C := foldedPairs k (C i) (C j)) (D := ⟨(familyCategory k hθ S).Obj⟩)
    (E := ⟨(familyCategory k hθ T).Obj⟩) (F := (familySides hθ hi hj).toFunctor)
    (G := (familyInclusion hθ h).toFunctor) (H := (familySides hθ (h hi) (h hj)).toFunctor)
    (fun p => funext fun _ => memberFunctor_obj_sideFunctor_obj hi hj p _ _ _) A

end Folded

end FurtherTheory.RTDefect

end
