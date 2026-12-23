import Canon.DefectTQFT.RTDefect.RegionProduct
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.RegionProduct
import Canon.Lemmas.DefectTQFT.RTDefect.SplitSemisimple
import Canon.Lemmas.DefectTQFT.RTDefect.NonSemisimpleRibbon
import Canon.Lemmas.TensorCat.PointedBalance
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.TensorCat.Deligne.Sanity
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.ProdTwist
import Canon.Lemmas.FurtherTheory.DefectTQFT.ZeroRegion
import Canon.Lemmas.FurtherTheory.RTDefect.ChargedLines
import Canon.Lemmas.FurtherTheory.RTDefect.ConjugateLines
import Canon.Lemmas.FurtherTheory.RTDefect.NaturalLines
import Canon.Lemmas.FurtherTheory.RTDefect.RegionProductUnique
import Canon.Lemmas.FurtherTheory.RTDefect.RegionRibbon
import Canon.Lemmas.FurtherTheory.RTDefect.TwoRegions
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Tests for products of the categories of regions

* Every finite family of semisimple ribbon categories with scalar endomorphisms of simples has
  such a product; for example two copies of the pointed category of `2 ^ (x y)` on `ℤ/3` over `ℤ/7`.
* The product of no regions is the category of finite-dimensional vector spaces: its objects are
  classified by the dimension of the space of morphisms from the unit, and the plane is one of them.
* A single region is a full subcategory of its product.  If it is closed under direct sums it is
  equivalent to its product.  The odd line of super vector spaces keeps its braiding.
* A product has duals, and the functors of the factors carry duals to duals.
* Two products of the same regions, also in different orders, are equivalent as braided categories
  with a twist, by an equivalence that carries the functors of the factors to each other.
* The twist of a tensor product of objects of the regions is the tensor product of the twists.  So
  two copies of the lines with a parity and trivial twist have a product with trivial twist, and
  the toric code is none.
* For two regions the product is the Deligne product of the two categories with its twist, and its
  braiding is the pair of the two braidings: `(X, Y) ↦ X ⊗ Y` is braided.  It is universal for
  bilinear functors of two variables, and the product of two modular regions is modular.
* Two regions stay apart in their product, also when they are copies of one category.
* For ribbon regions the twist of a product is a ribbon structure and the functors of the factors
  are ribbon functors, so the product is one of ribbon categories, as in the source.
* A family with an automorphism that is no twist has no product, also when another region is the
  zero category.  Neither has the linear category of the ordered group of the integers, which is
  ribbon and not semisimple, nor that of the lines graded by the natural numbers, which is
  semisimple and without duals, nor the complex line over the real numbers, which has more
  endomorphisms than scalars, nor lines whose tensor product is not bilinear.
-/

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

open CategoryTheory MonoidalCategory TensorCat PiTensorProduct Functor.LaxMonoidal
open scoped TensorProduct

variable {k : Type v} [Field k] {n : ℕ}

/-- Every finite family of semisimple ribbon categories with scalar endomorphisms of simples has a
product. -/
theorem nonempty_regionProduct {C : Fin n → Type (v + 1)} [∀ i, Category.{v} (C i)]
    [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)]
    [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)]
    [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (h : ∀ i, IsTwist (θ i))
    (hs : ∀ i, IsSplitSemisimple k (C i)) :
    Nonempty (RegionProduct k θ) :=
  ⟨constructedRegionProduct h hs⟩

section Properties

variable {C : Fin n → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}

/-- Any two products of the same regions are related by a linear braided equivalence that carries
the functors of the factors, and the twist, of one to those of the other. -/
theorem exists_braidedEquivalence (E E' : RegionProduct k θ) :
    ∃ (F : E.carrier ⥤ E'.carrier) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k),
      F.IsEquivalence ∧ (∀ i, Nonempty (E.slot i ⋙ F ≅ E'.slot i)) ∧
        ∀ Z, F.map (E.twist.hom.app Z) = E'.twist.hom.app (F.obj Z) :=
  FurtherTheory.RTDefect.exists_braidedEquivalence (Equiv.refl _) E E'

/-- So are a product of the regions and one of the same regions in another order. -/
theorem exists_braidedEquivalence_order {m : ℕ} (σ : Fin m ≃ Fin n) (E : RegionProduct k θ)
    (E' : RegionProduct k fun a => θ (σ a)) :
    ∃ (F : E.carrier ⥤ E'.carrier) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k),
      F.IsEquivalence ∧ (∀ a, Nonempty (E.slot (σ a) ⋙ F ≅ E'.slot a)) ∧
        ∀ Z, F.map (E.twist.hom.app Z) = E'.twist.hom.app (F.obj Z) :=
  FurtherTheory.RTDefect.exists_braidedEquivalence σ E E'

/-- The twist of objects of two different regions has no monodromy. -/
theorem twist_slot_tensor_slot (E : RegionProduct k θ) {i j : Fin n} (hij : i ≠ j) (X : C i)
    (Y : C j) :
    E.twist.hom.app ((E.slot i).obj X ⊗ (E.slot j).obj Y) =
      (E.slot i).map ((θ i).hom.app X) ⊗ₘ (E.slot j).map ((θ j).hom.app Y) := by
  rw [E.isTwist, ← Category.assoc, E.braiding_slot i j hij, Category.id_comp, E.twist_slot,
    E.twist_slot]

/-- The twist of a product of objects of the regions is the product of their twists. -/
theorem twist_orderedTensor_slot (E : RegionProduct k θ) (X : ∀ i, C i) :
    E.twist.hom.app (orderedTensor fun i => (E.slot i).obj (X i)) =
      orderedTensorHom fun i => (E.slot i).map ((θ i).hom.app (X i)) :=
  (FurtherTheory.RTDefect.twist_orderedTensor E.isTwist fun i j hij =>
    E.braiding_slot i j hij _ _).trans
      (congrArg orderedTensorHom (funext fun i => E.twist_slot i _))

/-- Regions with trivial twists have a product with trivial twist. -/
theorem twist_eq_refl (E : RegionProduct k fun i => Iso.refl (𝟭 (C i))) :
    E.twist = Iso.refl (𝟭 E.carrier) := by
  ext Z
  obtain ⟨m, X, b, ⟨hb⟩, ⟨e⟩⟩ := E.exists_biproduct Z
  have h (a : Fin m) : E.twist.hom.app (orderedTensor fun i => (E.slot i).obj (X a i)) = 𝟙 _ :=
    (twist_orderedTensor_slot E (X a)).trans <| (congrArg orderedTensorHom <| funext fun i =>
      (E.slot i).map_id _).trans (FurtherTheory.RTDefect.orderedTensorHom_id _)
  have hb' : E.twist.hom.app b.pt = 𝟙 b.pt := by
    refine (Category.comp_id _).symm.trans ((congrArg (E.twist.hom.app b.pt ≫ ·)
      (Limits.IsBilimit.total hb).symm).trans ((Preadditive.comp_sum _ _ _).trans
        ((Finset.sum_congr rfl fun a _ => ?_).trans (Limits.IsBilimit.total hb))))
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b.ι a) ?_)
    exact (E.twist.hom.naturality (b.π a)).symm.trans
      ((congrArg (b.π a ≫ ·) (h a)).trans (Category.comp_id _))
  exact (cancel_epi e.hom).1 (((E.twist.hom.naturality e.hom).trans
    ((congrArg (· ≫ e.hom) hb').trans (Category.id_comp _))).trans (Category.comp_id _).symm)

/-- The functor `(X, Y) ↦ X ⊗ Y` of two different regions is braided for the pairs of braidings,
whatever the braiding of an object of one region with an object of the other is. -/
theorem isProdBraided_sides (E : RegionProduct k θ) {i j : Fin n} (hij : i ≠ j) :
    IsProdBraided (E.sides i j) :=
  isProdBraided_prod_comp_tensor (E.slot i) (E.slot j) (E.braiding_slot i j hij)

/-- A product has duals on both sides. -/
theorem nonempty_rigidCategory (E : RegionProduct k θ) : Nonempty (RigidCategory E.carrier) :=
  ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩

/-- The functors of the factors carry duals to duals, whichever duals are chosen. -/
theorem nonempty_iso_rightDual_slot (E : RegionProduct k θ) {i : Fin n} (X Y : C i)
    [ExactPairing X Y] :
    Nonempty (((E.slot i).obj X)ᘁ ≅ (E.slot i).obj Y) :=
  ⟨rightDualIso inferInstance (Functor.Monoidal.mapExactPairing (E.slot i) X Y)⟩

end Properties

section Ribbon

variable {C : Fin n → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
  [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}

/-- For ribbon regions the product is a ribbon category. -/
theorem isRibbon_twist_of_regions (E : RegionProduct k θ) (h : ∀ i, IsRibbon (θ i)) :
    IsRibbon E.twist :=
  FurtherTheory.RTDefect.isRibbon_regionProduct E h

/-- For ribbon regions the functors of the factors are ribbon functors. -/
theorem isRibbonFunctor_slot (E : RegionProduct k θ) (h : ∀ i, IsRibbon (θ i)) (i : Fin n) :
    IsRibbonFunctor (E.slot i) (θ i) E.twist :=
  ⟨h i, isRibbon_twist_of_regions E h, fun X => (E.twist_slot i X).symm⟩

end Ribbon

section None

attribute [local instance] RegionProduct.hasFiniteBiproducts

variable {C : Fin 0 → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}

/-- In a product of no regions the morphisms from the unit to a sum of `m` units have dimension
`m`. -/
theorem finrank_hom_sum_of_units (E : RegionProduct k θ) (m : ℕ) :
    Module.finrank k (𝟙_ E.carrier ⟶ ⨁ fun _ : Fin m => 𝟙_ E.carrier) = m := by
  obtain ⟨e, -⟩ := E.exists_homEquiv (fun i => i.elim0) fun i => i.elim0
  let s : (𝟙_ E.carrier ⟶ ⨁ fun _ : Fin m => 𝟙_ E.carrier) ≃ₗ[k] (Fin m → k) :=
    (Semisimple.homBiproductEquiv _ _).trans
      (LinearEquiv.piCongrRight fun _ => ((isEmptyEquiv (Fin 0)).symm.trans e).symm)
  rw [s.finrank_eq, Module.finrank_fin_fun]

/-- Every object of a product of no regions is a sum of units. -/
theorem nonempty_iso_sum_of_units (E : RegionProduct k θ) (Z : E.carrier) :
    Nonempty (Z ≅ ⨁ fun _ : Fin (Module.finrank k (𝟙_ E.carrier ⟶ Z)) => 𝟙_ E.carrier) := by
  obtain ⟨m, X, b, ⟨hb⟩, ⟨e⟩⟩ := E.exists_biproduct Z
  let i : Z ≅ ⨁ fun _ : Fin m => 𝟙_ E.carrier := e.symm ≪≫ Limits.biproduct.uniqueUpToIso _ hb
  rw [(Linear.homCongr k (Iso.refl _) i).finrank_eq, finrank_hom_sum_of_units]
  exact ⟨i⟩

/-- The product of no regions is the category of finite-dimensional vector spaces: its objects are
classified by the dimension of the space of morphisms from the unit. -/
theorem nonempty_iso_iff_finrank (E : RegionProduct k θ) (Z W : E.carrier) :
    Nonempty (Z ≅ W) ↔
      Module.finrank k (𝟙_ E.carrier ⟶ Z) = Module.finrank k (𝟙_ E.carrier ⟶ W) := by
  refine ⟨fun ⟨e⟩ => (Linear.homCongr k (Iso.refl _) e).finrank_eq, fun h => ?_⟩
  obtain ⟨i⟩ := nonempty_iso_sum_of_units E Z
  obtain ⟨j⟩ := nonempty_iso_sum_of_units E W
  rw [← h] at j
  exact ⟨i ≪≫ j.symm⟩

/-- Every natural number is a dimension: the plane is an object of a product of no regions. -/
theorem exists_finrank_eq_two :
    ∀ E : RegionProduct ℚ (C := fun _ : Fin 0 => FurtherTheory.RTDefect.ParityLines)
        fun _ => Iso.refl _,
      ∃ Z : E.carrier, Module.finrank ℚ (𝟙_ E.carrier ⟶ Z) = 2 :=
  fun E => ⟨_, finrank_hom_sum_of_units E 2⟩

end None

section Single

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {θ : 𝟭 D ≅ 𝟭 D}

/-- The functor of a single region is bijective on morphisms. -/
theorem bijective_map_slot (E : RegionProduct k fun _ : Fin 1 => θ) (X Y : D) :
    Function.Bijective ((E.slot 0).map : (X ⟶ Y) → ((E.slot 0).obj X ⟶ (E.slot 0).obj Y)) := by
  obtain ⟨e, he⟩ := E.exists_homEquiv (fun _ => X) fun _ => Y
  let j (A : D) : (orderedTensor fun i : Fin 1 => (E.slot i).obj A) ≅ (E.slot 0).obj A := ρ_ _
  let s := ((subsingletonEquiv (R := k) (s := fun _ => X ⟶ Y) (0 : Fin 1)).symm.trans e).trans
    (Linear.homCongr k (j X) (j Y))
  have hs : (s : (X ⟶ Y) → _) = (E.slot 0).map := funext fun f => by
    change ((ρ_ _).inv ≫ e ((subsingletonEquiv (0 : Fin 1)).symm f)) ≫ (ρ_ _).hom = _
    rw [subsingletonEquiv_symm_apply', he]
    change ((ρ_ _).inv ≫ ((E.slot 0).map f ⊗ₘ 𝟙 _)) ≫ (ρ_ _).hom = _
    simp
  exact hs ▸ s.bijective

/-- The product of a single region that is closed under direct sums is this region. -/
theorem isEquivalence_slot [Limits.HasFiniteBiproducts D]
    (E : RegionProduct k fun _ : Fin 1 => θ) : (E.slot 0).IsEquivalence where
  faithful := ⟨fun h => (bijective_map_slot E _ _).1 h⟩
  full := ⟨fun f => (bijective_map_slot E _ _).2 f⟩
  essSurj := ⟨fun Z => by
    obtain ⟨m, X, b, ⟨hb⟩, ⟨e⟩⟩ := E.exists_biproduct Z
    have := E.hasFiniteBiproducts
    exact ⟨⨁ fun a => X a 0, ⟨(E.slot 0).mapBiproduct (fun a => X a 0) ≪≫
      Limits.biproduct.mapIso (fun a => (ρ_ ((E.slot 0).obj (X a 0))).symm) ≪≫
        (Limits.biproduct.uniqueUpToIso _ hb).symm ≪≫ e⟩⟩⟩

end Single

section Pair

variable {C : Fin 2 → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
    {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}

/-- For two regions `(X, Y) ↦ X ⊠ Y` exhibits the product as the Deligne product of the two
categories. -/
theorem isDeligneProduct_sides (E : RegionProduct k θ) : IsDeligneProduct k (E.sides 0 1) :=
  FurtherTheory.RTDefect.isDeligneProduct_sides E

/-- The universal property for two regions: a functor of two variables that is bilinear on
morphisms extends along `(X, Y) ↦ X ⊠ Y`, uniquely up to isomorphism. -/
theorem exists_extension_sides (E : RegionProduct k θ) {A : Type u} [Category.{v} A]
    [Preadditive A] [Linear k A] [Limits.HasFiniteBiproducts A] (B : C 0 × C 1 ⥤ A)
    (hB : ∀ (X X' : C 0) (Y Y' : C 1),
      ∃ b : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (B.obj (X, Y) ⟶ B.obj (X', Y')),
        ∀ (f : X ⟶ X') (g : Y ⟶ Y'), b (f ⊗ₜ[k] g) = B.map (Prod.mkHom f g)) :
    ∃ (F : E.carrier ⥤ A) (_ : F.Additive) (_ : F.Linear k), Nonempty (E.sides 0 1 ⋙ F ≅ B) ∧
      ∀ (F' : E.carrier ⥤ A) [F'.Additive], Nonempty (E.sides 0 1 ⋙ F' ≅ B) →
        Nonempty (F' ≅ F) := by
  obtain ⟨F, hA, hL, ⟨i⟩⟩ := (isDeligneProduct_sides E).exists_lift B hB
  exact ⟨F, hA, hL, ⟨i⟩, fun F' _ ⟨j⟩ =>
    (isDeligneProduct_sides E).nonempty_iso_of_comp_iso (j ≪≫ i.symm)⟩

/-- Two regions stay apart in their product: an object of the first without morphisms to the unit
has none to the objects of the second. -/
theorem subsingleton_slot_hom (E : RegionProduct k θ) (X : C 0) (Y : C 1)
    [Subsingleton (X ⟶ 𝟙_ (C 0))] : Subsingleton ((E.slot 0).obj X ⟶ (E.slot 1).obj Y) := by
  obtain ⟨e, -⟩ := (isDeligneProduct_sides E).exists_homEquiv X (𝟙_ (C 0)) (𝟙_ (C 1)) Y
  let a : (E.slot 0).obj X ≅ (E.sides 0 1).obj (X, 𝟙_ (C 1)) :=
    (ρ_ _).symm ≪≫ whiskerLeftIso _ (Functor.Monoidal.εIso (E.slot 1))
  let b : (E.slot 1).obj Y ≅ (E.sides 0 1).obj (𝟙_ (C 0), Y) :=
    (λ_ _).symm ≪≫ whiskerRightIso (Functor.Monoidal.εIso (E.slot 0)) _
  exact ((a.homCongr b).trans e.symm.toEquiv).subsingleton

/-- For two regions the twist is that of the Deligne product. -/
theorem isProdTwist_sides (E : RegionProduct k θ) :
    IsProdTwist (E.sides 0 1) (θ 0) (θ 1) E.twist := fun X Y => by
  refine (E.isTwist ((E.slot 0).obj X) ((E.slot 1).obj Y)).trans ?_
  rw [← Category.assoc, E.braiding_slot 0 1 (by decide), Category.id_comp, E.twist_slot,
    E.twist_slot]
  rfl

/-- The product of two modular regions is modular. -/
theorem isModular_twist_of_pair [IsAlgClosed k] [∀ i, RightRigidCategory (C i)]
    (E : RegionProduct k θ) (h : ∀ i, IsModular k (θ i)) : IsModular k E.twist :=
  isModular_of_isDeligneProduct (h 0) (h 1) (isDeligneProduct_sides E)
    (isProdBraided_sides E (by decide)) (isProdTwist_sides E)

end Pair

section Cubic

attribute [local instance] Pointed.fact_prime_seven

/-- The bicharacter `2 ^ (x y)` on `ℤ/3` in the universe of the objects. -/
private def cubic : Bicharacter (ULift.{1} (ZMod 3)) (ZMod 7) where
  toFun x y := Pointed.bicharThree.toFun x.down y.down
  map_add_left x y z := Pointed.bicharThree.map_add_left x.down y.down z.down
  map_add_right x y z := Pointed.bicharThree.map_add_right x.down y.down z.down

/-- The twist of the quadratic form. -/
private def cubicTwist : 𝟭 (Pointed cubic) ≅ 𝟭 (Pointed cubic) :=
  Pointed.autOfUnits fun x => cubic.toFun x x

/-- The quadratic form gives a twist. -/
private theorem isTwist_cubicTwist : IsTwist cubicTwist := fun X Y => Pointed.hom_ext (by
  rw [cubicTwist, Pointed.autOfUnits_quadratic_tensor]
  simp only [Pointed.scalar_comp, Pointed.scalar_tensorHom]
  ring)

/-- One copy of the pointed category has a product. -/
theorem nonempty_regionProduct_cubic :
    Nonempty (RegionProduct (ZMod 7) fun _ : Fin 1 => cubicTwist) :=
  nonempty_regionProduct (fun _ => isTwist_cubicTwist) fun _ => IsSplitSemisimple.pointed _

/-- Two copies of the pointed category have a product. -/
theorem nonempty_regionProduct_cubic_pair :
    Nonempty (RegionProduct (ZMod 7) fun _ : Fin 2 => cubicTwist) :=
  nonempty_regionProduct (fun _ => isTwist_cubicTwist) fun _ => IsSplitSemisimple.pointed _

/-- The quadratic form is a ribbon structure of one region, and every product of two copies is a
ribbon category. -/
theorem isRibbon_twist_cubic_pair
    (E : RegionProduct (ZMod 7) fun _ : Fin 2 => cubicTwist) : IsRibbon E.twist :=
  isRibbon_twist_of_regions E fun _ => Pointed.isRibbon_quadraticTwist cubic

/-- The identity is no twist of this category. -/
private theorem not_isTwist_id : ¬ IsTwist (Iso.refl (𝟭 (Pointed cubic))) := fun h => by
  have h₁ := congrArg Pointed.scalar (h ⟨⟨1⟩⟩ ⟨⟨1⟩⟩)
  simp [cubic] at h₁
  revert h₁
  decide

/-- The identity, which is no twist of this category, has no product. -/
theorem isEmpty_regionProduct_id :
    IsEmpty (RegionProduct (ZMod 7) fun _ : Fin 1 => Iso.refl (𝟭 (Pointed cubic))) :=
  ⟨fun E => not_isTwist_id (E.isTwist_regions 0)⟩

/-- The identity has no product even beside the zero category, where every law of the product is
empty. -/
theorem isEmpty_regionProduct_id_zero :
    IsEmpty (RegionProduct (ZMod 7)
      (FurtherTheory.WithZeroRegion.idTwist (Pointed cubic))) :=
  ⟨fun E => not_isTwist_id (E.isTwist_regions 0)⟩

end Cubic

/-- Two copies of the lines with a parity, with trivial braiding and twist, have a product with
trivial twist.  So the toric code, which is generated by its electric and its magnetic lines, is
none. -/
theorem twist_parity_pair :
    ∀ E : RegionProduct ℚ fun _ : Fin 2 =>
        Iso.refl (𝟭 FurtherTheory.RTDefect.ParityLines),
      E.twist = Iso.refl (𝟭 E.carrier) :=
  twist_eq_refl

/-- In a product of two copies of these lines the odd lines of the copies have no morphisms to each
other.  So the lines themselves, taken for both copies at once, are none. -/
theorem subsingleton_hom_parity_pair :
    ∀ E : RegionProduct ℚ fun _ : Fin 2 =>
        Iso.refl (𝟭 FurtherTheory.RTDefect.ParityLines),
      Subsingleton ((E.slot 0).obj ⟨⟨1⟩⟩ ⟶ (E.slot 1).obj ⟨⟨1⟩⟩) :=
  have : Subsingleton ((⟨⟨1⟩⟩ : FurtherTheory.RTDefect.ParityLines) ⟶ 𝟙_ _) :=
    subsingleton_of_forall_eq 0 fun f => Pointed.eq_zero_of_deg_ne f (by decide)
  fun E => subsingleton_slot_hom E _ _

/-- The functors of the regions are braided.  So the odd line of super vector spaces keeps its
braiding in a product. -/
theorem braiding_slot_superLines :
    ∀ E : RegionProduct ℚ fun _ : Fin 1 => Iso.refl (𝟭 FurtherTheory.RTDefect.SuperLines),
      (β_ ((E.slot 0).obj ⟨⟨1⟩⟩) ((E.slot 0).obj ⟨⟨1⟩⟩)).hom = -𝟙 _ := fun E => by
  let X : FurtherTheory.RTDefect.SuperLines := ⟨⟨1⟩⟩
  have h : (β_ X X).hom = -𝟙 (X ⊗ X) := Pointed.hom_ext (by
    change (((Pointed.superBicharacter ℚ).toFun 1 1 : ℚˣ) : ℚ) = -1
    norm_num [Pointed.superBicharacter, Pointed.superSign, Bicharacter.ofSign])
  have h₁ := Functor.LaxBraided.braided (F := E.slot 0) X X
  rw [h, Functor.map_neg, CategoryTheory.Functor.map_id, Preadditive.comp_neg,
    Category.comp_id] at h₁
  rw [← cancel_mono (μ (E.slot 0) X X), ← h₁, Preadditive.neg_comp, Category.id_comp]

/-- The lines of the ordered integers, symmetric with duals and not semisimple, have no
product. -/
theorem isEmpty_regionProduct_ofLE :
    IsEmpty (RegionProduct ℚ fun _ : Fin 1 => Iso.refl (𝟭 OrderedLines)) :=
  ⟨fun E => not_isSemisimple_orderedLines (E.isSplitSemisimple 0).1⟩

/-- The lines graded by the natural numbers, symmetric and semisimple, have no duals, so no
product. -/
theorem isEmpty_regionProduct_naturalLines :
    IsEmpty (RegionProduct ℚ fun _ : Fin 1 => Iso.refl (𝟭 FurtherTheory.RTDefect.NaturalLines)) :=
  ⟨fun E => (E.nonempty_rightRigidCategory 0).elim
    FurtherTheory.RTDefect.isEmpty_rightRigidCategory_naturalLines.false⟩

/-- The complex line, linear over the real numbers, is symmetric and semisimple with duals.  Its
endomorphisms are the complex numbers, so it has no product. -/
theorem isEmpty_regionProduct_complexLine :
    IsEmpty (RegionProduct ℝ fun _ : Fin 1 => Iso.refl (𝟭 FurtherTheory.RTDefect.ComplexLine)) :=
  ⟨fun E => FurtherTheory.RTDefect.not_isSplitSemisimple_complexLine (E.isSplitSemisimple 0)⟩

/-- The tensor product of a region is bilinear, also beside the zero category.  So the lines whose
odd morphisms have conjugate scalars have no product. -/
theorem isEmpty_regionProduct_conjugateLines :
    IsEmpty (RegionProduct ℂ
      (FurtherTheory.WithZeroRegion.idTwist FurtherTheory.RTDefect.ConjugateLines)) :=
  ⟨fun E => FurtherTheory.RTDefect.ConjugateLines.not_monoidalLinear (E.monoidalLinear_regions 0)⟩

end DefectTQFT.RTDefect

end
