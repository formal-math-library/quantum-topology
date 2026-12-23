import Canon.CategoryTheory.Monoidal.Fusion.BraidedAutoequivalence
import Canon.CategoryTheory.Monoidal.Center.Unitary
import Canon.CategoryTheory.Monoidal.Fusion.Braided
import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.LinearTwist
import Canon.Lemmas.TensorCat.PointedSkelSignBraided
import Canon.Lemmas.TensorCat.Picard.InversionExample
import Canon.CategoryTheory.Monoidal.Fusion.BraidedEquivalenceBicategory
import Canon.TensorCat.BraidedEquivalence

universe v u v₂ u₂

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Limits

/-- Objects of the helper braided category: `ℤ × ℤ`. -/
structure BraidedToy where
  /-- The underlying group element. -/
  as : ℤ × ℤ

/-- Morphisms `X ⟶ Y` of `BraidedToy`: an integer scalar, only when `X = Y`. -/
@[ext] structure BraidedToyHom (X Y : BraidedToy) where
  /-- The scalar. -/
  s : ℤ
  /-- Source and target agree. -/
  h : X.as = Y.as

instance : CategoryStruct BraidedToy where
  Hom := BraidedToyHom
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.s + g.s, f.h.trans g.h⟩

lemma BraidedToy.hom_ext {X Y : BraidedToy} {f g : X ⟶ Y}
    (h : BraidedToyHom.s f = BraidedToyHom.s g) : f = g := BraidedToyHom.ext h

@[simp] lemma BraidedToy.id_s (X : BraidedToy) : BraidedToyHom.s (𝟙 X) = 0 := rfl

@[simp] lemma BraidedToy.comp_s {X Y Z : BraidedToy} (f : X ⟶ Y) (g : Y ⟶ Z) :
    BraidedToyHom.s (f ≫ g) = BraidedToyHom.s f + BraidedToyHom.s g := rfl

instance : Category BraidedToy where
  id_comp _ := BraidedToy.hom_ext (by simp)
  comp_id _ := BraidedToy.hom_ext (by simp)
  assoc _ _ _ := BraidedToy.hom_ext (by simp only [BraidedToy.comp_s]; omega)

instance : MonoidalCategoryStruct BraidedToy where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X _ _ f := ⟨BraidedToyHom.s f, congrArg (X.as + ·) (BraidedToyHom.h f)⟩
  whiskerRight f Y := ⟨BraidedToyHom.s f, congrArg (· + Y.as) (BraidedToyHom.h f)⟩
  tensorHom f g := ⟨BraidedToyHom.s f + BraidedToyHom.s g,
    congrArg₂ (· + ·) (BraidedToyHom.h f) (BraidedToyHom.h g)⟩
  tensorUnit := ⟨0⟩
  associator X Y Z := ⟨⟨0, add_assoc X.as Y.as Z.as⟩, ⟨0, (add_assoc X.as Y.as Z.as).symm⟩,
    BraidedToy.hom_ext (by simp), BraidedToy.hom_ext (by simp)⟩
  leftUnitor X := ⟨⟨0, zero_add X.as⟩, ⟨0, (zero_add X.as).symm⟩,
    BraidedToy.hom_ext (by simp), BraidedToy.hom_ext (by simp)⟩
  rightUnitor X := ⟨⟨0, add_zero X.as⟩, ⟨0, (add_zero X.as).symm⟩,
    BraidedToy.hom_ext (by simp), BraidedToy.hom_ext (by simp)⟩

@[simp] lemma BraidedToy.tensorObj_as (X Y : BraidedToy) : (X ⊗ Y).as = X.as + Y.as := rfl
@[simp] lemma BraidedToy.tensorUnit_as : (𝟙_ BraidedToy).as = 0 := rfl
@[simp] lemma BraidedToy.whiskerLeft_s (X : BraidedToy) {Y Z : BraidedToy} (f : Y ⟶ Z) :
    BraidedToyHom.s (X ◁ f) = BraidedToyHom.s f := rfl
@[simp] lemma BraidedToy.whiskerRight_s {X Y : BraidedToy} (f : X ⟶ Y) (Z : BraidedToy) :
    BraidedToyHom.s (f ▷ Z) = BraidedToyHom.s f := rfl
@[simp] lemma BraidedToy.tensorHom_s {X Y X' Y' : BraidedToy} (f : X ⟶ Y) (g : X' ⟶ Y') :
    BraidedToyHom.s (f ⊗ₘ g) = BraidedToyHom.s f + BraidedToyHom.s g := rfl
@[simp] lemma BraidedToy.associator_hom_s (X Y Z : BraidedToy) :
    BraidedToyHom.s (α_ X Y Z).hom = 0 := rfl
@[simp] lemma BraidedToy.associator_inv_s (X Y Z : BraidedToy) :
    BraidedToyHom.s (α_ X Y Z).inv = 0 := rfl
@[simp] lemma BraidedToy.leftUnitor_hom_s (X : BraidedToy) : BraidedToyHom.s (λ_ X).hom = 0 := rfl
@[simp] lemma BraidedToy.leftUnitor_inv_s (X : BraidedToy) : BraidedToyHom.s (λ_ X).inv = 0 := rfl
@[simp] lemma BraidedToy.rightUnitor_hom_s (X : BraidedToy) : BraidedToyHom.s (ρ_ X).hom = 0 := rfl
@[simp] lemma BraidedToy.rightUnitor_inv_s (X : BraidedToy) : BraidedToyHom.s (ρ_ X).inv = 0 := rfl

instance : MonoidalCategory BraidedToy where
  tensorHom_def _ _ := BraidedToy.hom_ext (by simp)
  id_tensorHom_id _ _ := BraidedToy.hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := BraidedToy.hom_ext (by
    simp only [BraidedToy.comp_s, BraidedToy.tensorHom_s]; omega)
  whiskerLeft_id _ _ := BraidedToy.hom_ext (by simp)
  id_whiskerRight _ _ := BraidedToy.hom_ext (by simp)
  associator_naturality _ _ _ := BraidedToy.hom_ext (by
    simp only [BraidedToy.comp_s, BraidedToy.tensorHom_s, BraidedToy.associator_hom_s]; omega)
  leftUnitor_naturality _ := BraidedToy.hom_ext (by simp)
  rightUnitor_naturality _ := BraidedToy.hom_ext (by simp)
  pentagon _ _ _ _ := BraidedToy.hom_ext (by simp)
  triangle _ _ := BraidedToy.hom_ext (by simp)

/-- The braiding of `BraidedToy`, with scalar `c(X, Y) = X₁ Y₂`. -/
def BraidedToy.braidingIso (X Y : BraidedToy) : X ⊗ Y ≅ Y ⊗ X :=
  ⟨⟨X.as.1 * Y.as.2, add_comm X.as Y.as⟩, ⟨-(X.as.1 * Y.as.2), add_comm Y.as X.as⟩,
    BraidedToy.hom_ext (by simp), BraidedToy.hom_ext (by simp)⟩

@[simp] lemma BraidedToy.braidingIso_hom_s (X Y : BraidedToy) :
    BraidedToyHom.s (BraidedToy.braidingIso X Y).hom = X.as.1 * Y.as.2 := rfl

instance : BraidedCategory BraidedToy where
  braiding := BraidedToy.braidingIso
  braiding_naturality_right X Y Z f := BraidedToy.hom_ext (by
    rw [BraidedToy.comp_s, BraidedToy.comp_s, BraidedToy.whiskerLeft_s,
      BraidedToy.whiskerRight_s, BraidedToy.braidingIso_hom_s,
      BraidedToy.braidingIso_hom_s, ← BraidedToyHom.h f, add_comm])
  braiding_naturality_left f Z := BraidedToy.hom_ext (by
    rw [BraidedToy.comp_s, BraidedToy.comp_s, BraidedToy.whiskerLeft_s,
      BraidedToy.whiskerRight_s, BraidedToy.braidingIso_hom_s,
      BraidedToy.braidingIso_hom_s, ← BraidedToyHom.h f, add_comm])
  hexagon_forward _ _ _ := BraidedToy.hom_ext (by simp [mul_add])
  hexagon_reverse _ _ _ := BraidedToy.hom_ext (by simp [add_mul, add_comm])

@[simp] lemma BraidedToy.braiding_hom_s (X Y : BraidedToy) :
    BraidedToyHom.s (β_ X Y).hom = X.as.1 * Y.as.2 := rfl

/-- The strict monoidal automorphism of `BraidedToy` negating every scalar; it is not braided. -/
def BraidedToy.negFunctor : BraidedToy ⥤ BraidedToy where
  obj X := X
  map f := BraidedToyHom.mk (-BraidedToyHom.s f) (BraidedToyHom.h f)
  map_id _ := BraidedToy.hom_ext neg_zero
  map_comp _ _ := BraidedToy.hom_ext (neg_add _ _)

@[simp] lemma BraidedToy.negFunctor_map_s {X Y : BraidedToy} (f : X ⟶ Y) :
    BraidedToyHom.s (BraidedToy.negFunctor.map f) = -BraidedToyHom.s f := rfl

instance : BraidedToy.negFunctor.LaxMonoidal where
  ε := BraidedToyHom.mk 0 rfl
  μ _ _ := BraidedToyHom.mk 0 rfl
  μ_natural_left _ _ := BraidedToy.hom_ext (by simp)
  μ_natural_right _ _ := BraidedToy.hom_ext (by simp)
  associativity _ _ _ := BraidedToy.hom_ext (by simp)
  left_unitality _ := BraidedToy.hom_ext (by simp)
  right_unitality _ := BraidedToy.hom_ext (by simp)

/-- The isomorphism of `BraidedToy` with scalar `n` between objects with equal group element. -/
def BraidedToy.isoOfEq {X Y : BraidedToy} (h : X.as = Y.as) (n : ℤ) : X ≅ Y :=
  ⟨⟨n, h⟩, ⟨-n, h.symm⟩, BraidedToy.hom_ext (by simp), BraidedToy.hom_ext (by simp)⟩

@[simp] lemma BraidedToy.isoOfEq_hom_s {X Y : BraidedToy} (h : X.as = Y.as) (n : ℤ) :
    BraidedToyHom.s (BraidedToy.isoOfEq h n).hom = n := rfl
@[simp] lemma BraidedToy.isoOfEq_inv_s {X Y : BraidedToy} (h : X.as = Y.as) (n : ℤ) :
    BraidedToyHom.s (BraidedToy.isoOfEq h n).inv = -n := rfl

/-- The strict monoidal automorphism `x ↦ -x` of `BraidedToy`, scalars unchanged. -/
def BraidedToy.negObjFunctor : BraidedToy ⥤ BraidedToy where
  obj X := ⟨-X.as⟩
  map f := BraidedToyHom.mk (BraidedToyHom.s f) (congrArg Neg.neg (BraidedToyHom.h f))
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma BraidedToy.negObjFunctor_map_s {X Y : BraidedToy} (f : X ⟶ Y) :
    BraidedToyHom.s (BraidedToy.negObjFunctor.map f) = BraidedToyHom.s f := rfl

instance : BraidedToy.negObjFunctor.LaxMonoidal where
  ε := BraidedToyHom.mk 0 (by simp [BraidedToy.negObjFunctor])
  μ X Y := BraidedToyHom.mk 0 (by simp [BraidedToy.negObjFunctor, add_comm])
  μ_natural_left _ _ := BraidedToy.hom_ext (by simp)
  μ_natural_right _ _ := BraidedToy.hom_ext (by simp)
  associativity _ _ _ := BraidedToy.hom_ext (by simp)
  left_unitality _ := BraidedToy.hom_ext (by simp)
  right_unitality _ := BraidedToy.hom_ext (by simp)

/-- `x ↦ -x` is an involution, hence an autoequivalence of `BraidedToy`. -/
def BraidedToy.negObjEquivalence : BraidedToy ≌ BraidedToy where
  functor := BraidedToy.negObjFunctor
  inverse := BraidedToy.negObjFunctor
  unitIso := NatIso.ofComponents (fun X => BraidedToy.isoOfEq (neg_neg X.as).symm 0)
    (fun _ => BraidedToy.hom_ext (by simp [BraidedToy.isoOfEq]))
  counitIso := NatIso.ofComponents (fun X => BraidedToy.isoOfEq (neg_neg X.as) 0)
    (fun _ => BraidedToy.hom_ext (by simp [BraidedToy.isoOfEq]))
  functor_unitIso_comp _ := BraidedToy.hom_ext (by simp [BraidedToy.isoOfEq])

/-- The strict monoidal automorphism `(x₁, x₂) ↦ (x₂, x₁)` of `BraidedToy`; it is not braided. -/
def BraidedToy.swapFunctor : BraidedToy ⥤ BraidedToy where
  obj X := ⟨X.as.swap⟩
  map {X Y} f := BraidedToyHom.mk (BraidedToyHom.s f) (by
    change X.as.swap = Y.as.swap
    rw [BraidedToyHom.h f])
  map_id _ := rfl
  map_comp _ _ := rfl

instance : BraidedToy.swapFunctor.LaxMonoidal where
  ε := BraidedToyHom.mk 0 rfl
  μ _ _ := BraidedToyHom.mk 0 rfl
  μ_natural_left _ _ := BraidedToy.hom_ext (by simp [BraidedToy.swapFunctor])
  μ_natural_right _ _ := BraidedToy.hom_ext (by simp [BraidedToy.swapFunctor])
  associativity _ _ _ := BraidedToy.hom_ext (by simp [BraidedToy.swapFunctor])
  left_unitality _ := BraidedToy.hom_ext (by simp [BraidedToy.swapFunctor])
  right_unitality _ := BraidedToy.hom_ext (by simp [BraidedToy.swapFunctor])

section Centralizer

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The centralizer of the objects isomorphic to `𝟙` (the copy of `Vec`) is all of `C`. -/
theorem mugerCentralizer_isoUnit_eq_top :
    ObjectProperty.mugerCentralizer (fun X : C => Nonempty (X ≅ 𝟙_ C)) = ⊤ := by
  funext Y
  refine propext ⟨fun _ => trivial, fun _ X ⟨e⟩ => ?_⟩
  have h1 := BraidedCategory.braiding_naturality_left e.hom Y
  have h2 := BraidedCategory.braiding_naturality_right Y e.hom
  have hβ : (β_ X Y).hom = e.hom ▷ Y ≫ (β_ (𝟙_ C) Y).hom ≫ Y ◁ e.inv := by
    rw [reassoc_of% h1]; simp
  have hβ' : (β_ Y X).hom = Y ◁ e.hom ≫ (β_ Y (𝟙_ C)).hom ≫ e.inv ▷ Y := by
    rw [reassoc_of% h2]; simp
  rw [hβ, hβ']
  simp [braiding_tensorUnit_left, braiding_tensorUnit_right]

/-- Degenerate case: the centralizer of the empty subcategory is all of `C`. -/
theorem mugerCentralizer_bot : (⊥ : ObjectProperty C).mugerCentralizer = ⊤ := by
  funext Y
  exact propext ⟨fun _ => trivial, fun _ _ hX => False.elim hX⟩

/-- Agreement with qt: the Müger centralizer is qt's `BraidedCategory.centralizer`. -/
theorem mugerCentralizer_eq_centralizer (P : ObjectProperty C) :
    P.mugerCentralizer = BraidedCategory.centralizer P := by
  funext Y
  exact propext ⟨fun h X hX => h X hX, fun h X hX => h hX⟩

/-- Agreement with qt: the symmetric centre is qt's Müger centre `BraidedCategory.mugerCenter`
(written with the opposite monodromy orientation). -/
theorem symmetricCenter_eq_mugerCenter :
    BraidedCategory.symmetricCenter C = BraidedCategory.mugerCenter C := by
  funext Y
  refine propext ⟨fun h X => ?_, fun h X _ => ?_⟩
  · have := h X trivial
    rw [← cancel_epi (β_ X Y).hom, ← Category.assoc, this]; simp
  · have := h X
    rw [← cancel_epi (β_ Y X).hom, ← Category.assoc, this]; simp

/-- Test in the module's own encoding of `Vec` (the objects `≅ 𝟙^{⊕ n}`, as in
`IsMugerNondegenerate`): its Müger centralizer is all of `C`. -/
theorem mugerCentralizer_vec_eq_top [Preadditive C] [HasFiniteBiproducts C]
    [MonoidalPreadditive C] :
    ObjectProperty.mugerCentralizer
      (fun X : C => ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ C)) = ⊤ := by
  funext Y
  refine propext ⟨fun _ => trivial, fun _ X ⟨n, ⟨e⟩⟩ => ?_⟩
  have hB : (β_ (⨁ fun _ : Fin n => 𝟙_ C) Y).hom ≫ (β_ Y (⨁ fun _ : Fin n => 𝟙_ C)).hom =
      𝟙 _ := by
    have hj : ∀ j, (biproduct.ι (fun _ : Fin n => 𝟙_ C) j ▷ Y) ≫ (β_ _ Y).hom ≫ (β_ Y _).hom =
        biproduct.ι (fun _ : Fin n => 𝟙_ C) j ▷ Y := fun j => by
      rw [BraidedCategory.braiding_naturality_left_assoc,
        BraidedCategory.braiding_naturality_right]
      simp [braiding_tensorUnit_left, braiding_tensorUnit_right]
    rw [← Category.id_comp ((β_ _ Y).hom ≫ _), ← MonoidalCategory.id_whiskerRight,
      ← biproduct.total, sum_whiskerRight, Preadditive.sum_comp]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, hj]
  have h1 := BraidedCategory.braiding_naturality_left e.hom Y
  have h2 := BraidedCategory.braiding_naturality_right Y e.hom
  have hβ : (β_ X Y).hom = e.hom ▷ Y ≫ (β_ _ Y).hom ≫ Y ◁ e.inv := by
    rw [reassoc_of% h1]; simp
  have hβ' : (β_ Y X).hom = Y ◁ e.hom ≫ (β_ Y _).hom ≫ e.inv ▷ Y := by
    rw [reassoc_of% h2]; simp
  rw [hβ, hβ']
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% hB]
  simp

end Centralizer

/-- Non-instance: in `BraidedToy`, `(1, 1)` does not centralize itself (monodromy scalar `2`). -/
theorem toy_not_mem_mugerCentralizer_self :
    ¬ ObjectProperty.mugerCentralizer (fun X : BraidedToy => X = ⟨(1, 1)⟩) ⟨(1, 1)⟩ := by
  intro h
  have := congrArg BraidedToyHom.s (h ⟨(1, 1)⟩ rfl)
  change (1 : ℤ) * 1 + 1 * 1 = 0 at this
  norm_num at this

/-- The Müger centre of `BraidedToy` is `{0}`: `BraidedToy` is non-degenerate in the non-additive
sense. -/
theorem toy_symmetricCenter_iff (X : BraidedToy) :
    BraidedCategory.symmetricCenter BraidedToy X ↔ X.as = 0 := by
  constructor
  · intro h
    have h1 := congrArg BraidedToyHom.s (h ⟨(1, 0)⟩ trivial)
    have h2 := congrArg BraidedToyHom.s (h ⟨(0, 1)⟩ trivial)
    change (1 : ℤ) * X.as.2 + X.as.1 * 0 = 0 at h1
    change (0 : ℤ) * X.as.2 + X.as.1 * 1 = 0 at h2
    exact _root_.Prod.ext (by simpa using h2) (by simpa using h1)
  · intro h Y _
    apply BraidedToy.hom_ext
    simp [h]

/-- In a symmetric category every object is transparent: `C' = C`. -/
theorem symmetricCenter_eq_top_of_symmetric (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : BraidedCategory.symmetricCenter C = ⊤ := by
  funext Y
  exact propext ⟨fun _ => trivial, fun _ X _ => SymmetricCategory.symmetry X Y⟩

/-- Characterisation in its easiest instance: a symmetric category whose objects are all finite
biproducts of `𝟙` (a copy of `Vec`) is non-degenerate. -/
theorem isMugerNondegenerate_of_symmetric (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [Preadditive C] [HasFiniteBiproducts C]
    (h : ∀ X : C, ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ C)) :
    BraidedCategory.IsMugerNondegenerate C := by
  show BraidedCategory.symmetricCenter C = _
  funext X
  exact propext ⟨fun _ => h X, fun _ Y _ => SymmetricCategory.symmetry Y X⟩

/-- Non-instance: all `ℚ`-vector spaces form a degenerate category: the infinite-dimensional
`ℚ^{(ℕ)}` is transparent but not a finite biproduct of copies of `𝟙 = ℚ`. -/
theorem not_isMugerNondegenerate_moduleCat :
    ¬ BraidedCategory.IsMugerNondegenerate (ModuleCat.{0} ℚ) := by
  intro h
  have h' : BraidedCategory.symmetricCenter (ModuleCat.{0} ℚ) = _ := h
  have hV : BraidedCategory.symmetricCenter (ModuleCat.{0} ℚ) (ModuleCat.of ℚ (ℕ →₀ ℚ)) :=
    fun X _ => SymmetricCategory.symmetry X _
  rw [h'] at hV
  obtain ⟨n, ⟨e⟩⟩ := hV
  have hfin : Module.Finite ℚ (ℕ →₀ ℚ) :=
    Module.Finite.equiv (e ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv.symm
  rcases (Module.finite_finsupp_iff).1 hfin with h | h | ⟨_, h⟩
  · exact not_isEmpty_of_nonempty ℕ h
  · exact not_subsingleton ℚ h
  · exact not_finite ℕ

/-- In `BraidedToy` the subcategory `{x₂ = 0}` is its own centralizer. -/
theorem toy_mugerCentralizer_snd_eq_zero :
    ObjectProperty.mugerCentralizer (fun X : BraidedToy => X.as.2 = 0) = fun X => X.as.2 = 0 := by
  funext Y
  refine propext ⟨fun h => ?_, fun hY X hX => BraidedToy.hom_ext (by simp [hX, hY])⟩
  have := congrArg BraidedToyHom.s (h ⟨(1, 0)⟩ rfl)
  change (1 : ℤ) * Y.as.2 + Y.as.1 * 0 = 0 at this
  linarith

/-- In `BraidedToy`, `q(Z) = Z₁ Z₂` (the self-braiding, not its square). -/
theorem toy_selfBraidingScalar (Z : BraidedToy) :
    BraidedToyHom.s (BraidedCategory.selfBraidingScalarEnd BraidedToy Z) = Z.as.1 * Z.as.2 := by
  have hex : ∃ s : 𝟙_ BraidedToy ⟶ 𝟙_ BraidedToy,
      (β_ Z Z).hom = (λ_ (Z ⊗ Z)).inv ≫ s ▷ (Z ⊗ Z) ≫ (λ_ (Z ⊗ Z)).hom :=
    ⟨BraidedToyHom.mk (Z.as.1 * Z.as.2) rfl, BraidedToy.hom_ext (by simp)⟩
  rw [BraidedCategory.selfBraidingScalarEnd, dif_pos hex]
  have hspec := hex.choose_spec
  generalize hex.choose = s at hspec ⊢
  have := congrArg BraidedToyHom.s hspec
  simp at this
  exact this.symm

/-- In `BraidedToy`, `b(Y, Z) = Y₁ Z₂ + Z₁ Y₂`, so `b(Z, Z) = 2 q(Z)`. -/
theorem toy_monodromyScalar (Y Z : BraidedToy) :
    BraidedToyHom.s (BraidedCategory.monodromyScalar BraidedToy Y Z) =
      Y.as.1 * Z.as.2 + Z.as.1 * Y.as.2 := by
  have hex : ∃ s : 𝟙_ BraidedToy ⟶ 𝟙_ BraidedToy, (β_ Y Z).hom ≫ (β_ Z Y).hom =
      (λ_ (Y ⊗ Z)).inv ≫ s ▷ (Y ⊗ Z) ≫ (λ_ (Y ⊗ Z)).hom :=
    ⟨BraidedToyHom.mk (Y.as.1 * Z.as.2 + Z.as.1 * Y.as.2) rfl, BraidedToy.hom_ext (by simp)⟩
  rw [BraidedCategory.monodromyScalar, dif_pos hex]
  have hspec := hex.choose_spec
  generalize hex.choose = s at hspec ⊢
  have := congrArg BraidedToyHom.s hspec
  simp at this
  exact this.symm

/-- On the group `A` of `BraidedToy`, `q(a) = a₁ a₂` for the representative `a`. -/
theorem toy_pointedQuadraticForm (a : (Skeleton BraidedToy)ˣ) :
    BraidedToyHom.s (BraidedCategory.pointedQuadraticForm BraidedToy a) =
      ((fromSkeleton BraidedToy).obj a.val).as.1 * ((fromSkeleton BraidedToy).obj a.val).as.2 :=
  toy_selfBraidingScalar _

/-- On the group `A` of `BraidedToy`, `b(a, a) = 2 a₁ a₂ = 2 q(a)`. -/
theorem toy_pointedBilinearForm_self (a : (Skeleton BraidedToy)ˣ) :
    BraidedToyHom.s (BraidedCategory.pointedBilinearForm BraidedToy a a) =
      2 * BraidedToyHom.s (BraidedCategory.pointedQuadraticForm BraidedToy a) := by
  rw [toy_pointedQuadraticForm, BraidedCategory.pointedBilinearForm, toy_monodromyScalar]
  ring

/-- Non-instance: the monoidal automorphism of `BraidedToy` negating scalars is not braided. -/
theorem toy_negFunctor_not_isBraided :
    ¬ LaxMonoidalFunctor.isBraidedEndo BraidedToy
      (LaxMonoidalFunctor.of BraidedToy.negFunctor) := by
  intro h
  have := congrArg BraidedToyHom.s (h ⟨(1, 1)⟩ ⟨(1, 1)⟩)
  change (0 : ℤ) + -(1 * 1) = 1 * 1 + 0 at this
  norm_num at this

/-- A braided autoequivalence of `BraidedToy` other than the identity: `x ↦ -x` preserves
`c(x, y) = x₁ y₂`, is an equivalence, and is not isomorphic to `𝟭` (it moves `(1, 0)`). -/
theorem toy_negObj_isBraidedEndo :
    LaxMonoidalFunctor.isBraidedEndo BraidedToy
        (LaxMonoidalFunctor.of BraidedToy.negObjFunctor) ∧
      BraidedToy.negObjFunctor.IsEquivalence ∧ IsEmpty (BraidedToy.negObjFunctor ≅ 𝟭 _) := by
  refine ⟨fun X Y => BraidedToy.hom_ext ?_, BraidedToy.negObjEquivalence.isEquivalence_functor,
    ⟨fun e => ?_⟩⟩
  · change (0 : ℤ) + X.as.1 * Y.as.2 = (-X.as).1 * (-Y.as).2 + 0
    simp
  · have := congrArg _root_.Prod.fst (BraidedToyHom.h (e.hom.app ⟨(1, 0)⟩))
    change (-1 : ℤ) = 1 at this
    norm_num at this

/-- Non-instance: the monoidal automorphism `(x₁, x₂) ↦ (x₂, x₁)` is not braided (it sends
`c(x, y) = x₁ y₂` to `x₂ y₁`), although it preserves the monodromy `x₁ y₂ + y₁ x₂`. -/
theorem toy_swap_not_isBraidedEndo :
    ¬ LaxMonoidalFunctor.isBraidedEndo BraidedToy
      (LaxMonoidalFunctor.of BraidedToy.swapFunctor) := by
  intro h
  have := congrArg BraidedToyHom.s (h ⟨(1, 0)⟩ ⟨(0, 1)⟩)
  change (0 : ℤ) + 1 * 1 = 0 * 0 + 0 at this
  norm_num at this

section LaxBraided

/-- Agreement with Mathlib: a lax monoidal endofunctor is braided (`isBraidedEndo`) iff its lax
monoidal structure extends to a `Functor.LaxBraided` structure. -/
theorem isBraidedEndo_iff_exists_laxBraided (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (F : LaxMonoidalFunctor C C) :
    LaxMonoidalFunctor.isBraidedEndo C F ↔
      ∃ h : F.toFunctor.LaxBraided, h.toLaxMonoidal = F.laxMonoidal := by
  refine ⟨fun hF => ⟨{ F.laxMonoidal with braided := hF }, rfl⟩, ?_⟩
  rintro ⟨h, hh⟩
  have := h.braided
  rw [hh] at this
  exact this

/-- Agreement with Mathlib: the braided clause of `isBraidedEquivalence` is Mathlib's
`Functor.LaxBraided` on the given lax monoidal structure of `F : C ⥤ D`. -/
theorem isBraidedEquivalence_iff_exists_laxBraided (k : Type) [Semiring k] (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C]
    (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] [Preadditive D]
    [Linear k D] (F : LaxMonoidalFunctor C D) :
    LaxMonoidalFunctor.isBraidedEquivalence k C D F ↔
      (IsIso (ε F.toFunctor) ∧ ∀ X Y : C, IsIso (μ F.toFunctor X Y)) ∧
        (∃ _ : F.toFunctor.Additive, F.toFunctor.Linear k) ∧ F.toFunctor.IsEquivalence ∧
          ∃ h : F.toFunctor.LaxBraided, h.toLaxMonoidal = F.laxMonoidal := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun hF => ⟨{ F.laxMonoidal with braided := hF }, rfl⟩, ?_⟩))
  rintro ⟨h, hh⟩
  have := h.braided
  rw [hh] at this
  exact this

end LaxBraided

section Linear

variable (k : Type) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- The chosen representative of a class in `EqBr(C)`. -/
noncomputable def LinearBraidedTensorAut.rep (x : MonoidalCategory.LinearBraidedTensorAut k C) :
    (LaxMonoidalFunctor.isStrong C ⊓ LaxMonoidalFunctor.isLinear k C ⊓
      LaxMonoidalFunctor.isBraidedEndo C).FullSubcategory :=
  (fromSkeleton _).obj x.val

/-- A monoidal isomorphism of lax monoidal endofunctors gives an isomorphism of functors. -/
def LinearBraidedTensorAut.natIsoOfIso {F G : LaxMonoidalFunctor C C} (e : F ≅ G) :
    F.toFunctor ≅ G.toFunctor where
  hom := e.hom.hom
  inv := e.inv.hom
  hom_inv_id := by rw [← LaxMonoidalFunctor.comp_hom, e.hom_inv_id]; rfl
  inv_hom_id := by rw [← LaxMonoidalFunctor.comp_hom, e.inv_hom_id]; rfl

/-- Characterisation: the representative of an element of `EqBr(C)` is an equivalence of
categories (the representative of `x⁻¹` is a quasi-inverse); it is braided by construction. -/
theorem LinearBraidedTensorAut.rep_isEquivalence
    (x : MonoidalCategory.LinearBraidedTensorAut k C) :
    (LinearBraidedTensorAut.rep k C x).obj.toFunctor.IsEquivalence := by
  obtain ⟨e1⟩ := toSkeleton_eq_toSkeleton_iff.1 x.val_inv
  obtain ⟨e2⟩ := toSkeleton_eq_toSkeleton_iff.1 x.inv_val
  have η := LinearBraidedTensorAut.natIsoOfIso C ((ObjectProperty.ι _).mapIso e2)
  have ε := LinearBraidedTensorAut.natIsoOfIso C ((ObjectProperty.ι _).mapIso e1)
  exact (CategoryTheory.Equivalence.mk (LinearBraidedTensorAut.rep k C x).obj.toFunctor
    (LinearBraidedTensorAut.rep k C x⁻¹).obj.toFunctor η.symm ε).isEquivalence_functor

/-- The forgetful homomorphism `EqBr(C) → Aut_⊗(C)`: a class of braided autoequivalences to its
class of tensor autoequivalences. -/
noncomputable def LinearBraidedTensorAut.forget :
    MonoidalCategory.LinearBraidedTensorAut k C →* MonoidalCategory.LinearTensorAut k C :=
  Units.map (Skeleton.monoidHom (ObjectProperty.ιOfLE
    (inf_le_left : LaxMonoidalFunctor.isStrong C ⊓ LaxMonoidalFunctor.isLinear k C ⊓
      LaxMonoidalFunctor.isBraidedEndo C ≤ _)))

/-- Characterisation: the forgetful homomorphism `EqBr(C) → Aut_⊗(C)` is injective (braided
autoequivalences are a full subcategory of tensor autoequivalences: two braided ones isomorphic as
tensor autoequivalences are isomorphic as braided ones). -/
theorem LinearBraidedTensorAut.forget_injective :
    Function.Injective (LinearBraidedTensorAut.forget k C) :=
  Units.map_injective (Functor.mapSkeleton_injective _)

/-- Composition in `EqBr`: the composite of a 1-cell with the identity 1-cell is isomorphic to it
(the composite `μ` and `ε` are those of `F`). -/
theorem BraidedEquivalenceGroupoid.nonempty_comp_id_iso
    (F : MonoidalCategory.BraidedEquivalenceGroupoid k C C) :
    Nonempty (MonoidalCategory.BraidedEquivalenceGroupoid.comp C F
      (MonoidalCategory.BraidedEquivalenceGroupoid.id k C) ≅ F) :=
  ⟨Core.isoMk (ObjectProperty.isoMk _
    (LaxMonoidalFunctor.isoOfComponents (fun X => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _))
      (fun X Y => by
        erw [Category.comp_id, id_tensorHom_id, Category.id_comp]
        exact Category.id_comp _)))⟩

/-- In the truncation `BraidedEquivalenceClasses k C C`, composing with the identity 1-cell does not
change the class: `[F ∘ id] = [F]`. -/
theorem BraidedEquivalenceClasses.toSkeleton_comp_id
    (F : MonoidalCategory.BraidedEquivalenceGroupoid k C C) :
    (toSkeleton (MonoidalCategory.BraidedEquivalenceGroupoid.comp C F
      (MonoidalCategory.BraidedEquivalenceGroupoid.id k C)) :
        MonoidalCategory.BraidedEquivalenceClasses k C C) = toSkeleton F :=
  toSkeleton_eq_toSkeleton_iff.2 (BraidedEquivalenceGroupoid.nonempty_comp_id_iso k C F)

end Linear

/-- The zero endofunctor of `ℚ`-vector spaces. -/
noncomputable def zeroFunctorModuleCat : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ where
  obj _ := ModuleCat.of ℚ PUnit
  map _ := 𝟙 _

lemma isZero_moduleCat_punit : IsZero (ModuleCat.of ℚ PUnit) :=
  ModuleCat.isZero_of_subsingleton _

/-- The zero functor is lax monoidal (with `ε = 0`), but not strong. -/
noncomputable instance : zeroFunctorModuleCat.LaxMonoidal where
  ε := isZero_moduleCat_punit.from_ _
  μ _ _ := isZero_moduleCat_punit.from_ _
  μ_natural_left _ _ := isZero_moduleCat_punit.eq_of_tgt _ _
  μ_natural_right _ _ := isZero_moduleCat_punit.eq_of_tgt _ _
  associativity _ _ _ := isZero_moduleCat_punit.eq_of_tgt _ _
  left_unitality _ := isZero_moduleCat_punit.eq_of_tgt _ _
  right_unitality _ := isZero_moduleCat_punit.eq_of_tgt _ _

/-- Non-instance: the zero functor of `ℚ`-vector spaces is lax monoidal and linear but not a
braided equivalence (`ε : ℚ ⟶ 0` is not invertible). -/
theorem zeroFunctor_not_isBraidedEquivalence :
    ¬ LaxMonoidalFunctor.isBraidedEquivalence ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
      (LaxMonoidalFunctor.of zeroFunctorModuleCat) := by
  rintro ⟨⟨hε, -⟩, -⟩
  have : IsZero (𝟙_ (ModuleCat.{0} ℚ)) :=
    isZero_moduleCat_punit.of_iso (@asIso _ _ _ _ (Functor.LaxMonoidal.ε zeroFunctorModuleCat) hε)
  have hs := ModuleCat.isZero_iff_subsingleton.1 this
  exact zero_ne_one (α := ℚ) (@Subsingleton.elim _ hs 0 1)

/-- The full monoidal subcategory of `ℚ`-vector spaces isomorphic to `𝟙 = ℚ` (the lines). -/
def moduleCatLines : ObjectProperty (ModuleCat.{0} ℚ) := fun X => Nonempty (X ≅ 𝟙_ _)

instance : moduleCatLines.IsMonoidal where
  prop_unit := ⟨Iso.refl _⟩
  prop_tensor _ _ hX hY := ⟨tensorIso hX.some hY.some ≪≫ λ_ _⟩

/-- Non-instance: the inclusion of the lines into `ℚ`-vector spaces is strong, linear and braided
but not an equivalence (`ℚ²` is not a line), so it is not a braided equivalence. -/
theorem moduleCatLines_ι_not_isBraidedEquivalence :
    ¬ LaxMonoidalFunctor.isBraidedEquivalence ℚ moduleCatLines.FullSubcategory (ModuleCat.{0} ℚ)
      (LaxMonoidalFunctor.of moduleCatLines.ι) := by
  rintro ⟨-, -, hE, -⟩
  have : moduleCatLines.ι.IsEquivalence := hE
  let V := ModuleCat.of ℚ (Fin 2 → ℚ)
  obtain ⟨e⟩ := (moduleCatLines.ι.objPreimage V).property
  let e' : V ≅ ModuleCat.of ℚ ℚ := (moduleCatLines.ι.objObjPreimageIso V).symm ≪≫ e
  have h := e'.toLinearEquiv.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_self] at h
  norm_num at h

/-- Non-instance: there is no braided equivalence from the lines to all `ℚ`-vector spaces, so
`BraidedEquivalenceClasses ℚ lines (ModuleCat ℚ)` is empty: a strong monoidal equivalence sends
every line (an object `≅ 𝟙`) to an object `≅ 𝟙 = ℚ`, so `ℚ²` is not in its essential image. -/
theorem braidedEquivalenceClasses_lines_isEmpty :
    IsEmpty (MonoidalCategory.BraidedEquivalenceClasses ℚ moduleCatLines.FullSubcategory
      (ModuleCat.{0} ℚ)) := by
  refine ⟨fun x => ?_⟩
  let F := ((fromSkeleton _).obj x).of.obj
  obtain ⟨⟨hε, -⟩, -, hE, -⟩ := ((fromSkeleton _).obj x).of.property
  have : F.toFunctor.IsEquivalence := hE
  have : IsIso (ε F.toFunctor) := hε
  let V := ModuleCat.of ℚ (Fin 2 → ℚ)
  obtain ⟨eY⟩ := (F.toFunctor.objPreimage V).property
  let e' : V ≅ ModuleCat.of ℚ ℚ := (F.toFunctor.objObjPreimageIso V).symm ≪≫
    F.toFunctor.mapIso (moduleCatLines.isoMk eY) ≪≫ (asIso (ε F.toFunctor)).symm
  have h := e'.toLinearEquiv.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_self] at h
  norm_num at h

section Center

variable (D : Type u) [Category.{v} D] [MonoidalCategory D]

/-- `T = Inv(Z(D))` is abelian for every monoidal `D` (the centre is braided). -/
theorem Center.InvGroup.mul_comm (a b : Center.InvGroup D) : a * b = b * a := _root_.mul_comm a b

variable {D} in
/-- The chosen representative in `Z(D)` of a class in `T = Inv(Z(D))`. -/
noncomputable def Center.InvGroup.rep (x : Center.InvGroup D) : Center D :=
  (fromSkeleton _).obj x.val

/-- Characterisation: for `D = Vec_N` (here `Discrete N`), the object `V_z` underlying an element
of `T` has `z` in the centre of `N`. -/
theorem Center.InvGroup.rep_mem_center {N : Type} [Group N] (x : Center.InvGroup (Discrete N)) :
    x.rep.1.as ∈ Subgroup.center N := by
  rw [Subgroup.mem_center_iff]
  intro g
  exact (Discrete.eq_of_hom (x.rep.2.β ⟨g⟩).hom).symm

/-- Non-instance: for `N = S₃`, the non-central `(0 1)` underlies no element of `T`. -/
theorem Center.InvGroup.rep_ne_swap (x : Center.InvGroup (Discrete (Equiv.Perm (Fin 3)))) :
    x.rep.1.as ≠ Equiv.swap 0 1 := by
  intro h
  have := Subgroup.mem_center_iff.1 (Center.InvGroup.rep_mem_center x) (Equiv.swap 1 2)
  rw [h] at this
  exact absurd this (by decide)

variable {N : Type} [CommGroup N]

/-- The central object `(k_z, id)` of `Vec_N` for `N` abelian. -/
def discreteCentralObj (z : N) : Center (Discrete N) :=
  ⟨⟨z⟩, { β := fun Y => eqToIso (Discrete.ext (_root_.mul_comm z Y.as))
          monoidal := fun _ _ => Subsingleton.elim _ _
          naturality := fun _ => Subsingleton.elim _ _ }⟩

/-- Objects of `Z(Vec_N)` over equal group elements are isomorphic. -/
def discreteCenterIso {X Y : Center (Discrete N)} (h : X.1.as = Y.1.as) : X ≅ Y where
  hom := ⟨eqToHom (Discrete.ext h), fun _ => Subsingleton.elim _ _⟩
  inv := ⟨eqToHom (Discrete.ext h).symm, fun _ => Subsingleton.elim _ _⟩
  hom_inv_id := Center.ext _ _ (Subsingleton.elim _ _)
  inv_hom_id := Center.ext _ _ (Subsingleton.elim _ _)

/-- The class of `(k_z, id)` in `T`, with inverse the class of `(k_{z⁻¹}, id)`. -/
noncomputable def discreteCentralUnit (z : N) : Center.InvGroup (Discrete N) where
  val := toSkeleton (discreteCentralObj z)
  inv := toSkeleton (discreteCentralObj z⁻¹)
  val_inv := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq, toSkeleton_eq_toSkeleton_iff]
    exact ⟨discreteCenterIso (mul_inv_cancel z)⟩
  inv_val := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq, toSkeleton_eq_toSkeleton_iff]
    exact ⟨discreteCenterIso (inv_mul_cancel z)⟩

/-- Positive element: for `N = ℤ/2` (written multiplicatively) the class of `(k_g, id)`, `g` the
generator, is an element of `T` whose underlying object is not the unit. -/
theorem Center.InvGroup.exists_rep_ne_one :
    ∃ x : Center.InvGroup (Discrete (Multiplicative (ZMod 2))), x.rep.1.as ≠ 1 := by
  refine ⟨discreteCentralUnit (Multiplicative.ofAdd 1), ?_⟩
  have h := Discrete.eq_of_hom (fromSkeletonToSkeletonIso
    (discreteCentralObj (N := Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1))).hom.f
  change ((fromSkeleton _).obj (toSkeleton (discreteCentralObj _))).1.as ≠ 1
  rw [h]
  decide

/-- The identity functor of a braided category carries a central structure (`X ↦ (X, c_{X,-})`). -/
theorem nonempty_centralStructure_id (M : Type u) [Category.{v} M] [MonoidalCategory M]
    [BraidedCategory M] : Nonempty (Functor.CentralLift (𝟭 M)) :=
  ⟨⟨Center.ofBraided M, Iso.refl _⟩⟩

/-- The identity functor of the non-symmetric braided category `BraidedToy` (the toric-code pattern
over `ℤ`) with its central structure `X ↦ (X, c_{X,-})`: the lift `BraidedToy ⥤ Z(BraidedToy)` is
Mathlib's `Center.ofBraided`, and it lies over `𝟭` on the nose.
See more: Bezrukavnikov–Finkelberg–Ostrik, §3.3 (central structure on a functor into `D`). -/
def centralLift_id_braidedToy : Functor.CentralLift (𝟭 BraidedToy) :=
  ⟨Center.ofBraided BraidedToy, Iso.refl _⟩

/-- The half-braiding the central structure of `centralLift_id_braidedToy` puts on `X` at `Y` is
the braiding `c_{X,Y}` of `BraidedToy`, of scalar `X₁ Y₂` (nonzero in general, e.g. `1` at
`X = (1, 0)`, `Y = (0, 1)`). -/
theorem centralLift_id_braidedToy_β (X Y : BraidedToy) :
    BraidedToyHom.s ((centralLift_id_braidedToy.lift.obj X).2.β Y).hom = X.as.1 * Y.as.2 := rfl

/-- Non-instance: the identity functor of `Discrete (Perm (Fin 3))` has no central structure,
since a half-braiding `x ⊗ y ≅ y ⊗ x` forces `x y = y x`. -/
theorem isEmpty_centralStructure_id_perm :
    IsEmpty (Functor.CentralLift (𝟭 (Discrete (Equiv.Perm (Fin 3))))) := by
  refine ⟨fun S => ?_⟩
  have key : ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by
    intro x y
    have h1 : (S.lift.obj ⟨x⟩).1.as * y = y * (S.lift.obj ⟨x⟩).1.as :=
      Discrete.eq_of_hom ((S.lift.obj ⟨x⟩).2.β ⟨y⟩).hom
    have h2 : (S.lift.obj ⟨x⟩).1.as = x := Discrete.eq_of_hom (S.iso.app ⟨x⟩).hom
    rwa [h2] at h1
  exact absurd (key (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)

end Center

/-- Non-instance: preserving the monodromy `c_{Y,X} c_{X,Y}` does not make a lax monoidal
endofunctor braided (the swap of `BraidedToy` preserves it and is not braided). -/
theorem not_forall_isBraidedEndo_of_monodromy :
    ¬ ∀ (C : Type) [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
      (F : LaxMonoidalFunctor C C),
      (∀ X Y : C, μ F.toFunctor X Y ≫ F.map ((β_ X Y).hom ≫ (β_ Y X).hom) =
        ((β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom) ≫ μ F.toFunctor X Y) →
      LaxMonoidalFunctor.isBraidedEndo C F := by
  intro h
  refine toy_swap_not_isBraidedEndo (h BraidedToy _ fun X Y => BraidedToy.hom_ext ?_)
  change (0 : ℤ) + (X.as.1 * Y.as.2 + Y.as.1 * X.as.2) =
    (X.as.2 * Y.as.1 + Y.as.2 * X.as.1) + 0
  ring

/-- Degenerate case in `Vec_ℚ`: the centralizer of the empty subcategory is everything. -/
theorem mugerCentralizer_bot_moduleCat :
    (⊥ : ObjectProperty (ModuleCat.{0} ℚ)).mugerCentralizer = ⊤ :=
  mugerCentralizer_bot

/-- Non-instance: not every braided category has Müger centre all of `C` (`BraidedToy` does not). -/
theorem not_forall_symmetricCenter_eq_top :
    ¬ ∀ (C : Type) [Category.{0} C] [MonoidalCategory C] [BraidedCategory C],
      BraidedCategory.symmetricCenter C = ⊤ := fun h =>
  absurd ((toy_symmetricCenter_iff ⟨(1, 0)⟩).1 (by rw [h BraidedToy]; trivial)) (by simp)

/-- Non-instance: `q(a)` is not the diagonal `b(a, a)` of the bilinear form in general (in
`BraidedToy`, `q = 1` and `b = 2` at the class of `(1, 1)`). -/
theorem not_forall_pointedQuadraticForm_eq_bilinear_self :
    ¬ ∀ (C : Type) [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
      (a : (Skeleton C)ˣ),
      BraidedCategory.pointedQuadraticForm C a = BraidedCategory.pointedBilinearForm C a a := by
  intro h
  let a : (Skeleton BraidedToy)ˣ :=
    { val := toSkeleton ⟨(1, 1)⟩
      inv := toSkeleton ⟨(-1, -1)⟩
      val_inv := by
        rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq, toSkeleton_eq_toSkeleton_iff]
        exact ⟨BraidedToy.isoOfEq (by simp) 0⟩
      inv_val := by
        rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq, toSkeleton_eq_toSkeleton_iff]
        exact ⟨BraidedToy.isoOfEq (by simp) 0⟩ }
  have hq := congrArg BraidedToyHom.s (h BraidedToy a)
  rw [toy_pointedBilinearForm_self, toy_pointedQuadraticForm] at hq
  have ha := BraidedToyHom.h (fromSkeletonToSkeletonIso (⟨(1, 1)⟩ : BraidedToy)).hom
  change ((fromSkeleton BraidedToy).obj a.val).as = (1, 1) at ha
  rw [ha] at hq
  norm_num at hq

/-- Non-instance: the monodromy scalar is not always trivial (in `BraidedToy`,
`b((1, 1), (1, 1)) = 2`). -/
theorem not_forall_monodromyScalar_trivial :
    ¬ ∀ (C : Type) [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] (Y Z : C),
      (λ_ (Y ⊗ Z)).inv ≫ BraidedCategory.monodromyScalar C Y Z ▷ (Y ⊗ Z) ≫ (λ_ (Y ⊗ Z)).hom =
        𝟙 (Y ⊗ Z) := by
  intro h
  have := congrArg BraidedToyHom.s (h BraidedToy ⟨(1, 1)⟩ ⟨(1, 1)⟩)
  simp [toy_monodromyScalar] at this

/-- For `D = Vec_{D₃}` (`D₃` has trivial centre), `T = Inv(Z(D))` is trivial: an invertible
central object lies over `k_z` with `z` central, so over `k_1`, with the unique half-braiding. -/
theorem card_invGroup_discrete_dihedralGroup_three :
    Nat.card (Center.InvGroup (Discrete (DihedralGroup 3))) = 1 := by
  have h1 : ∀ x : Center.InvGroup (Discrete (DihedralGroup 3)), x = 1 := by
    intro x
    have hz : x.rep.1.as = 1 := by
      have := Center.InvGroup.rep_mem_center x
      rwa [DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide)] at this
    ext
    rw [Units.val_one, Skeleton.one_eq, ← toSkeleton_fromSkeleton_obj x.val]
    exact toSkeleton_eq_toSkeleton_iff.2
      ⟨{ hom := ⟨eqToHom (Discrete.ext hz), fun _ => Subsingleton.elim _ _⟩
         inv := ⟨eqToHom (Discrete.ext hz).symm, fun _ => Subsingleton.elim _ _⟩
         hom_inv_id := Center.ext _ _ (Subsingleton.elim _ _)
         inv_hom_id := Center.ext _ _ (Subsingleton.elim _ _) }⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => (h1 x).trans (h1 y).symm⟩, ⟨1⟩⟩

/-- Non-instance: a strong, linear, faithful, braided functor need not be a braided equivalence
(the inclusion of the lines into `Vec_ℚ`). -/
theorem not_forall_isBraidedEquivalence_iff_faithful :
    ¬ ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
      [Linear ℚ C] (D : Type 1) [Category.{0} D] [MonoidalCategory D] [BraidedCategory D]
      [Preadditive D] [Linear ℚ D] (F : LaxMonoidalFunctor C D),
      LaxMonoidalFunctor.isBraidedEquivalence ℚ C D F ↔
        ((IsIso (ε F.toFunctor) ∧ ∀ X Y : C, IsIso (μ F.toFunctor X Y)) ∧
          (∃ _ : F.toFunctor.Additive, F.toFunctor.Linear ℚ) ∧ F.toFunctor.Faithful ∧
          ∀ X Y : C, μ F.toFunctor X Y ≫ F.map (β_ X Y).hom =
            (β_ (F.obj X) (F.obj Y)).hom ≫ μ F.toFunctor Y X) := by
  intro h
  refine moduleCatLines_ι_not_isBraidedEquivalence ((h _ _ _).2 ⟨⟨?_, fun X Y => ?_⟩,
    ⟨inferInstanceAs moduleCatLines.ι.Additive, inferInstanceAs (moduleCatLines.ι.Linear ℚ)⟩,
    inferInstanceAs moduleCatLines.ι.Faithful, fun X Y => ?_⟩)
  · exact inferInstanceAs (IsIso (ε moduleCatLines.ι))
  · exact inferInstanceAs (IsIso (μ moduleCatLines.ι X Y))
  · exact Functor.LaxBraided.braided (F := moduleCatLines.ι) X Y

/-- Characterisation: `EqBr(C)` is a group, so every element has a right inverse. Catches a
carrier that is the monoid of classes of strong linear braided endofunctors instead of its units
(it contains non-invertible classes, e.g. the zero functor of `ℚ`-vector spaces under `⨿`). -/
theorem linearBraidedTensorAut_exists_mul_eq_one :
    ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
      [Linear ℚ C] (x : MonoidalCategory.LinearBraidedTensorAut ℚ C), ∃ y, x * y = 1 :=
  fun _ _ _ _ _ _ x => ⟨x⁻¹, mul_inv_cancel x⟩

/-- `Vec` (finite-dimensional `ℚ`-vector spaces) is non-degenerate: it is symmetric and
every object is `ℚ^{⊕ n}`, `n` its dimension. Catches `C' = {X ≅ 𝟙}` in place of
`C' = Vec`: the zero space is transparent but not `≅ 𝟙`. -/
theorem isMugerNondegenerate_fgModuleCat :
    haveI : HasFiniteBiproducts (FGModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
    BraidedCategory.IsMugerNondegenerate (FGModuleCat.{0} ℚ) := by
  show BraidedCategory.symmetricCenter _ = _
  funext X
  refine propext ⟨fun _ => ?_, fun _ Y _ => SymmetricCategory.symmetry Y X⟩
  have : HasFiniteBiproducts (FGModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  let f := fun _ : Fin (Module.finrank ℚ X) => 𝟙_ (FGModuleCat.{0} ℚ)
  let e := (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).mapBiproduct f ≪≫
    ModuleCat.biproductIsoPi _
  have h : Module.finrank ℚ X = Module.finrank ℚ (⨁ f : FGModuleCat.{0} ℚ) :=
    (Module.finrank_fin_fun ℚ).symm.trans e.toLinearEquiv.finrank_eq.symm
  exact ⟨_, ⟨LinearEquiv.toFGModuleCatIso (LinearEquiv.ofFinrankEq _ _ h)⟩⟩

section BraidedEquivalenceSubstance

open TensorCat

/-- The braidings matter: the identity functor, a linear monoidal equivalence, is a braided
equivalence from the lines with the trivial braiding to themselves, but not to the lines with
the sign braiding. -/
theorem isBraidedEquivalence_id_lines_iff :
    @LaxMonoidalFunctor.isBraidedEquivalence ℚ _ (PointedSkel ℚ ℤˣ) _ _ PointedSkel.trivialBraided
        (PointedSkel ℚ ℤˣ) _ _ PointedSkel.trivialBraided _ _ _ _ (LaxMonoidalFunctor.of (𝟭 _)) ∧
      ¬ @LaxMonoidalFunctor.isBraidedEquivalence ℚ _ (PointedSkel ℚ ℤˣ) _ _ PointedSkel.trivialBraided
        (PointedSkel ℚ ℤˣ) _ _ PointedSkel.signBraided _ _ _ _ (LaxMonoidalFunctor.of (𝟭 _)) := by
  refine ⟨@LaxMonoidalFunctor.isBraidedEquivalence_id ℚ _ (PointedSkel ℚ ℤˣ) _ _
    PointedSkel.trivialBraided _ _, fun h => ?_⟩
  have e := congrArg Subtype.val (h.2.2.2 ⟨-1⟩ ⟨-1⟩)
  change (1 : ℚ) * ((1 : ℚˣ) : ℚ) = ((-1 : ℚˣ) : ℚ) * 1 at e
  norm_num at e

/-- The scalar `0` at two odd lines and `1` at every other pair. -/
def oddPairZero (a b : ℤˣ) : ℚ := if a = -1 ∧ b = -1 then 0 else 1

lemma oddPairZero_assoc (a b c : ℤˣ) :
    oddPairZero a b * oddPairZero (a * b) c = oddPairZero b c * oddPairZero a (b * c) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;>
      simp [oddPairZero, show (1 : ℤˣ) ≠ -1 by decide]

/-- The identity functor of the lines labelled by `ℤˣ`, on which a non-strong lax monoidal
structure is put below. -/
def oddZeroFunctor : PointedSkel ℚ ℤˣ ⥤ PointedSkel ℚ ℤˣ := 𝟭 _

instance : oddZeroFunctor.LaxMonoidal where
  ε := 𝟙 _
  μ X Y := PointedSkel.ofScalar rfl (oddPairZero X.as Y.as)
  μ_natural_left {X Y} f Z := PointedSkel.hom_ext (by
    by_cases h : X.as = Y.as
    · simp [oddZeroFunctor, h, mul_comm]; exact Or.inl rfl
    · simp [oddZeroFunctor, PointedSkel.val_eq_zero f h])
  μ_natural_right {X Y} Z f := PointedSkel.hom_ext (by
    by_cases h : X.as = Y.as
    · simp [oddZeroFunctor, h, mul_comm]; exact Or.inl rfl
    · simp [oddZeroFunctor, PointedSkel.val_eq_zero f h])
  associativity X Y Z := PointedSkel.hom_ext (by
    simp only [oddZeroFunctor, Functor.id_obj, Functor.id_map, PointedSkel.comp_val,
      PointedSkel.whiskerRight_val, PointedSkel.whiskerLeft_val, PointedSkel.associator_hom_val,
      mul_one, one_mul]
    exact oddPairZero_assoc X.as Y.as Z.as)
  left_unitality X := PointedSkel.hom_ext (by
    simp [oddZeroFunctor, oddPairZero, show (1 : ℤˣ) ≠ -1 by decide]; rfl)
  right_unitality X := PointedSkel.hom_ext (by
    simp [oddZeroFunctor, oddPairZero, show (1 : ℤˣ) ≠ -1 by decide]; rfl)

/-- Strength matters: a linear autoequivalence compatible with the braidings whose lax monoidal
structure vanishes at two odd lines is not a braided equivalence. -/
theorem oddZeroFunctor_not_isBraidedEquivalence :
    (oddZeroFunctor.IsEquivalence ∧
      ∀ X Y : PointedSkel ℚ ℤˣ,
        (μ oddZeroFunctor X Y).1 = (μ oddZeroFunctor Y X).1) ∧
      ¬ @LaxMonoidalFunctor.isBraidedEquivalence ℚ _ (PointedSkel ℚ ℤˣ) _ _
        PointedSkel.trivialBraided (PointedSkel ℚ ℤˣ) _ _ PointedSkel.trivialBraided _ _ _ _
        (LaxMonoidalFunctor.of oddZeroFunctor) := by
  refine ⟨⟨inferInstanceAs (𝟭 (PointedSkel ℚ ℤˣ)).IsEquivalence, fun X Y => ?_⟩, fun h => ?_⟩
  · change oddPairZero X.as Y.as = oddPairZero Y.as X.as
    simp only [oddPairZero, and_comm]
  · have : IsIso (μ oddZeroFunctor ⟨-1⟩ ⟨-1⟩) := h.1.2 ⟨-1⟩ ⟨-1⟩
    have e := congrArg Subtype.val (IsIso.hom_inv_id (μ oddZeroFunctor ⟨-1⟩ ⟨-1⟩))
    rw [PointedSkel.comp_val] at e
    change oddPairZero (-1) (-1) * _ = (1 : ℚ) at e
    simp [oddPairZero] at e

/-- Linearity matters: the identity functor from complex vector spaces to their copy with
conjugated scalars is a braided monoidal equivalence of categories, but it is not `ℂ`-linear, so
it is not a braided equivalence. -/
theorem toTwist_conj_not_isBraidedEquivalence :
    ¬ LaxMonoidalFunctor.isBraidedEquivalence ℂ (FGModuleCat.{0} ℂ)
      (LinearTwist (starRingEnd ℂ) (FGModuleCat.{0} ℂ))
      (LaxMonoidalFunctor.of (LinearTwist.toTwist (starRingEnd ℂ) (FGModuleCat.{0} ℂ))) :=
  fun ⟨_, ⟨_, h⟩, _⟩ => LinearTwist.not_linear_toTwist_conj h

/-- Agreement with `TensorCat.IsBraidedEquivalence`: over a field, a braided monoidal functor is
a braided equivalence in one sense exactly when it is one in the other. -/
theorem isBraidedEquivalence_iff_tensorCat {k : Type} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C] {D : Type u₂}
    [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] [Preadditive D] [Linear k D]
    (F : C ⥤ D) [F.Braided] :
    LaxMonoidalFunctor.isBraidedEquivalence k C D (LaxMonoidalFunctor.of F) ↔
      TensorCat.IsBraidedEquivalence k F := by
  constructor
  · rintro ⟨-, ⟨hA, hL⟩, hE, -⟩
    have : F.Additive := hA
    have : F.Linear k := hL
    have : F.IsEquivalence := hE
    exact ⟨IsTensorFunctor.of_isEquivalence F, this⟩
  · rintro ⟨⟨hA, hL, -⟩, hE⟩
    exact ⟨⟨inferInstanceAs (IsIso (ε F)), fun X Y => inferInstanceAs (IsIso (μ F X Y))⟩,
      ⟨hA, hL⟩, hE, fun X Y => Functor.LaxBraided.braided (F := F) X Y⟩

/-- Definition 8.1.7 is given back: for `k = ℕ` and finite biproducts the linear clause is
automatic, so a braided equivalence is exactly a strong monoidal functor that is braided and an
equivalence of categories. -/
theorem isBraidedEquivalence_nat_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear ℕ C] [HasBinaryBiproducts C] [HasZeroObject C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] [Preadditive D]
    [Linear ℕ D] (F : LaxMonoidalFunctor C D) :
    LaxMonoidalFunctor.isBraidedEquivalence ℕ C D F ↔
      (IsIso (ε F.toFunctor) ∧ ∀ X Y : C, IsIso (μ F.toFunctor X Y)) ∧
        F.toFunctor.IsEquivalence ∧
          ∀ X Y : C, μ F.toFunctor X Y ≫ F.map (β_ X Y).hom =
            (β_ (F.obj X) (F.obj Y)).hom ≫ μ F.toFunctor Y X := by
  refine ⟨fun ⟨hs, _, he, hb⟩ => ⟨hs, he, hb⟩, fun ⟨hs, he, hb⟩ => ⟨hs, ?_, he, hb⟩⟩
  have : F.toFunctor.IsEquivalence := he
  have : F.toFunctor.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  have : PreservesBinaryBiproducts F.toFunctor :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  have : F.toFunctor.Additive := Functor.additive_of_preservesBinaryBiproducts _
  refine ⟨this, ⟨fun f r => ?_⟩⟩
  rw [← Nat.cast_id r, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact F.toFunctor.mapAddHom.map_nsmul r f

end BraidedEquivalenceSubstance

section SourceKind

open TensorCat TensorCat.InversionExample groupCohomology

attribute [local instance] linesBraided lines_isFusion

/-- A real example of the source's kind: on the non-degenerate braided fusion category of the lines
of `ℤ/3`, inversion of the group is a braided equivalence not isomorphic to the identity. -/
theorem exists_isBraidedEquivalence_lines_not_iso_id :
    ∃ F : LaxMonoidalFunctor lines.carrier lines.carrier,
      LaxMonoidalFunctor.isBraidedEquivalence ℂ lines.carrier lines.carrier F ∧
        IsEmpty (F ≅ LaxMonoidalFunctor.of (𝟭 lines.carrier)) := by
  refine ⟨inversionAut.of.obj, inversionAut.of.property, ⟨fun e => inversionAut_ne_one ?_⟩⟩
  exact congr_toSkeleton_of_iso (Core.isoMk (ObjectProperty.isoMk _ e))

/-- The lines of `ℤ/3` are not symmetric: a double braiding differs from the identity. -/
theorem lines_exists_double_braiding_ne_id :
    ∃ X Y : lines.carrier, (β_ X Y).hom ≫ (β_ Y X).hom ≠ 𝟙 (X ⊗ Y) := by
  refine ⟨VecG.single ℂ _ (Multiplicative.ofAdd 1), VecG.single ℂ _ (Multiplicative.ofAdd 1),
    fun h => ?_⟩
  have h' := (VecG.double_braiding_single (ζ := cocycle) (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1)).symm.trans h
  have hs : ((cocycle.1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) *
      cocycle.1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℂˣ) : ℂ) = 1 := by
    have hmat := congrArg (fun φ => VecG.mat φ (PUnit.unit, PUnit.unit)
      (PUnit.unit, PUnit.unit)) h'
    have hone : VecG.mat (𝟙 (VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle)
        (Multiplicative.ofAdd 1) ⊗ VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle)
          (Multiplicative.ofAdd 1))) (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) = 1 :=
      VecG.mat_id_apply_self _ _
    simp at hmat ⊢
    exact hmat.trans hone
  have h2 : root ^ (2 : ℕ) = 1 := by
    have h3 : character (1 * 1) * character (1 * 1) = 1 := Units.ext hs
    rw [one_mul, ← AddChar.map_add_eq_mul, character, AddChar.zmodChar_apply] at h3
    exact h3
  exact absurd ((isPrimitiveRoot_root.pow_eq_one_iff_dvd 2).1 h2) (by decide)

/-- The direction of the crossing matters: the identity is no braided equivalence from the lines
of `ℤ/3` to the same fusion category with the reversed braiding `(β_ Y X)⁻¹`. -/
theorem id_lines_reverse_not_isBraidedEquivalence :
    ¬ @LaxMonoidalFunctor.isBraidedEquivalence ℂ _ lines.carrier _ _ linesBraided lines.carrier
      _ _ (reverseBraiding lines.carrier) _ _ _ _
      (LaxMonoidalFunctor.of (𝟭 lines.carrier)) := by
  intro h
  obtain ⟨X, Y, hXY⟩ := lines_exists_double_braiding_ne_id
  refine hXY ?_
  have hb := h.2.2.2 X Y
  change 𝟙 _ ≫ (β_ X Y).hom = (β_ Y X).inv ≫ 𝟙 _ at hb
  rw [Category.id_comp, Category.comp_id] at hb
  rw [hb, Iso.inv_hom_id]

end SourceKind

section TwoGroupoid

variable {k : Type} [Field k] {A B D : BraidedFusionCat.{0, v, u} k}

/-- The braided equivalences of braided fusion categories are exactly the 1-morphisms of the
2-groupoid `BraidedEquivalenceBicategory`. -/
theorem isBraidedEquivalence_iff_exists_hom (F : LaxMonoidalFunctor A.carrier B.carrier) :
    LaxMonoidalFunctor.isBraidedEquivalence k A.carrier B.carrier F ↔
      ∃ f : A ⟶ B, f.of.obj = F :=
  ⟨fun h => ⟨⟨⟨F, h⟩⟩, rfl⟩, fun ⟨f, hf⟩ => hf ▸ f.of.property⟩

/-- The 2-morphisms between two of them are exactly the monoidal natural isomorphisms. -/
theorem nonempty_twoHom_iff (f g : A ⟶ B) :
    Nonempty (f ⟶ g) ↔ ∃ τ : f.of.obj.toFunctor ≅ g.of.obj.toFunctor,
      NatTrans.IsMonoidal τ.hom :=
  ⟨fun ⟨η⟩ => ⟨asIso (BraidedEquivalenceGroupoid.natTrans η), η.iso.hom.hom.isMonoidal⟩,
    fun ⟨τ, hτ⟩ => ⟨(BraidedEquivalenceGroupoid.isoMk τ hτ).hom⟩⟩

/-- Every braided equivalence of braided fusion categories has a quasi-inverse which is one. -/
theorem exists_inverse_isBraidedEquivalence (F : LaxMonoidalFunctor A.carrier B.carrier)
    (hF : LaxMonoidalFunctor.isBraidedEquivalence k A.carrier B.carrier F) :
    ∃ G : LaxMonoidalFunctor B.carrier A.carrier,
      LaxMonoidalFunctor.isBraidedEquivalence k B.carrier A.carrier G ∧
        Nonempty (F.toFunctor ⋙ G.toFunctor ≅ 𝟭 A.carrier) ∧
        Nonempty (G.toFunctor ⋙ F.toFunctor ≅ 𝟭 B.carrier) :=
  let f : BraidedEquivalenceGroupoid k A.carrier B.carrier := ⟨⟨F, hF⟩⟩
  ⟨(BraidedEquivalenceGroupoid.inv f).of.obj, (BraidedEquivalenceGroupoid.inv f).of.property,
    ⟨(BraidedEquivalenceGroupoid.equivalence f).unitIso.symm⟩,
    ⟨(BraidedEquivalenceGroupoid.equivalence f).counitIso⟩⟩

end TwoGroupoid

end CategoryTheory
