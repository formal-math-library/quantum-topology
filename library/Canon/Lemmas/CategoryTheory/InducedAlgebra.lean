/-
Structure maps induced by a monoidal functor with values in modules: products, units,
coproducts and counits on the image of an object, their relations, and their compatibility
with monoidal natural transformations.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Structure maps induced by a monoidal functor

Let `F : C ⥤ D` be a monoidal functor and `S` an object of `C` with morphisms
`m : S ⊗ S ⟶ S`, `u : 𝟙_ C ⟶ S`, `c : S ⟶ S ⊗ S`, `e : S ⟶ 𝟙_ C`.  Composing their images
with the structure morphisms of `F` gives

* a product `μ F S S ≫ F.map m : F.obj S ⊗ F.obj S ⟶ F.obj S`,
* a unit `ε F ≫ F.map u : 𝟙_ D ⟶ F.obj S`,
* a coproduct `F.map c ≫ δ F S S : F.obj S ⟶ F.obj S ⊗ F.obj S`,
* a counit `F.map e ≫ η F : F.obj S ⟶ 𝟙_ D`.

Every relation among `m`, `u`, `c`, `e` of the kind that defines a (commutative) Frobenius
object passes to these four morphisms: associativity and the unit laws (for a lax monoidal
functor), commutativity (lax braided), coassociativity and the counit laws (oplax monoidal),
cocommutativity (braided), and the two Frobenius laws (monoidal).  A monoidal natural transformation `τ : F ⟶ G` has a
component `τ.app S` that commutes with all four.

For `D = ModuleCat k` the four morphisms are linear maps on the module `F.obj S`, named
`Functor.inducedMul`, `Functor.inducedUnit`, `Functor.inducedComul`, `Functor.inducedCounit`,
and the relations are restated in the form of the axioms of Mathlib's `Coalgebra` and of an
associative unital product on a module.

## Main definitions

* `CategoryTheory.Functor.inducedMul`, `inducedUnit`, `inducedComul`, `inducedCounit`.

## Main results

* `CategoryTheory.Functor.inducedMul_assoc`, `inducedMul_inducedUnit_left`,
  `inducedMul_inducedUnit_right`, `inducedMul_comm`: the induced product is associative,
  unital, commutative when `m` is.
* `CategoryTheory.Functor.inducedComul_coassoc`, `rTensor_inducedCounit_comp_inducedComul`,
  `lTensor_inducedCounit_comp_inducedComul`, `inducedComul_comm`: the induced coproduct is
  coassociative, counital, cocommutative when `c` is.
* `CategoryTheory.Functor.inducedComul_comp_inducedMul_eq_rTensor`,
  `inducedComul_comp_inducedMul_eq_lTensor`: the Frobenius laws.
* `CategoryTheory.NatTrans.IsMonoidal.app_comp_inducedMul` and its three companions: the
  component at `S` of a monoidal natural transformation preserves product, unit, coproduct
  and counit.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ u₁ v₂ u₂ w

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace Functor

section General

variable (F : C ⥤ D) {S : C}

/-- A lax monoidal functor carries an associative product `m : S ⊗ S ⟶ S` to an associative
product `μ F S S ≫ F.map m` on `F.obj S`. -/
theorem LaxMonoidal.map_mul_assoc [F.LaxMonoidal] (m : S ⊗ S ⟶ S)
    (h : m ▷ S ≫ m = (α_ S S S).hom ≫ S ◁ m ≫ m) :
    (μ F S S ≫ F.map m) ▷ F.obj S ≫ μ F S S ≫ F.map m =
      (α_ _ _ _).hom ≫ F.obj S ◁ (μ F S S ≫ F.map m) ≫ μ F S S ≫ F.map m := by
  simp_rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc]
  slice_lhs 3 4 => rw [← F.map_comp, h]
  simp

/-- A lax monoidal functor carries a left unit `u : 𝟙_ C ⟶ S` of a product `m` to a left unit
`ε F ≫ F.map u` of the product `μ F S S ≫ F.map m`. -/
theorem LaxMonoidal.map_one_mul [F.LaxMonoidal] (m : S ⊗ S ⟶ S) (u : 𝟙_ C ⟶ S)
    (h : u ▷ S ≫ m = (λ_ S).hom) :
    (ε F ≫ F.map u) ▷ F.obj S ≫ μ F S S ≫ F.map m = (λ_ (F.obj S)).hom := by
  simp [← F.map_comp, h]

/-- A lax monoidal functor carries a right unit `u : 𝟙_ C ⟶ S` of a product `m` to a right
unit `ε F ≫ F.map u` of the product `μ F S S ≫ F.map m`. -/
theorem LaxMonoidal.map_mul_one [F.LaxMonoidal] (m : S ⊗ S ⟶ S) (u : 𝟙_ C ⟶ S)
    (h : S ◁ u ≫ m = (ρ_ S).hom) :
    F.obj S ◁ (ε F ≫ F.map u) ≫ μ F S S ≫ F.map m = (ρ_ (F.obj S)).hom := by
  simp [← F.map_comp, h]

/-- A lax braided functor carries a commutative product `m : S ⊗ S ⟶ S` to a commutative
product `μ F S S ≫ F.map m`. -/
theorem LaxBraided.map_mul_comm [BraidedCategory C] [BraidedCategory D] [F.LaxBraided]
    (m : S ⊗ S ⟶ S) (h : (β_ S S).hom ≫ m = m) :
    (β_ (F.obj S) (F.obj S)).hom ≫ μ F S S ≫ F.map m = μ F S S ≫ F.map m := by
  rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp, h]

/-- An oplax monoidal functor carries a coassociative coproduct `c : S ⟶ S ⊗ S` to a
coassociative coproduct `F.map c ≫ δ F S S` on `F.obj S`. -/
theorem OplaxMonoidal.map_comul_assoc [F.OplaxMonoidal] (c : S ⟶ S ⊗ S)
    (h : c ≫ S ◁ c = c ≫ c ▷ S ≫ (α_ S S S).hom) :
    (F.map c ≫ δ F S S) ≫ F.obj S ◁ (F.map c ≫ δ F S S) =
      (F.map c ≫ δ F S S) ≫ (F.map c ≫ δ F S S) ▷ F.obj S ≫ (α_ _ _ _).hom := by
  simp_rw [comp_whiskerRight, Category.assoc, δ_natural_left_assoc,
    MonoidalCategory.whiskerLeft_comp, δ_natural_right_assoc,
    ← F.map_comp_assoc, h, F.map_comp, Category.assoc, OplaxMonoidal.associativity]

/-- An oplax monoidal functor carries a left counit `e : S ⟶ 𝟙_ C` of a coproduct `c` to a
left counit `F.map e ≫ η F` of the coproduct `F.map c ≫ δ F S S`. -/
theorem OplaxMonoidal.map_counit_comul [F.OplaxMonoidal] (c : S ⟶ S ⊗ S) (e : S ⟶ 𝟙_ C)
    (h : c ≫ e ▷ S = (λ_ S).inv) :
    (F.map c ≫ δ F S S) ≫ (F.map e ≫ η F) ▷ F.obj S = (λ_ (F.obj S)).inv := by
  simp_rw [comp_whiskerRight, Category.assoc, δ_natural_left_assoc,
    OplaxMonoidal.left_unitality, ← F.map_comp_assoc, h]

/-- An oplax monoidal functor carries a right counit `e : S ⟶ 𝟙_ C` of a coproduct `c` to a
right counit `F.map e ≫ η F` of the coproduct `F.map c ≫ δ F S S`. -/
theorem OplaxMonoidal.map_comul_counit [F.OplaxMonoidal] (c : S ⟶ S ⊗ S) (e : S ⟶ 𝟙_ C)
    (h : c ≫ S ◁ e = (ρ_ S).inv) :
    (F.map c ≫ δ F S S) ≫ F.obj S ◁ (F.map e ≫ η F) = (ρ_ (F.obj S)).inv := by
  simp_rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, δ_natural_right_assoc,
    OplaxMonoidal.right_unitality, ← F.map_comp_assoc, h]

/-- A braided functor carries a cocommutative coproduct `c : S ⟶ S ⊗ S` to a cocommutative
coproduct `F.map c ≫ δ F S S`. -/
theorem Braided.map_comul_comm [BraidedCategory C] [BraidedCategory D] [F.Braided]
    (c : S ⟶ S ⊗ S) (h : c ≫ (β_ S S).hom = c) :
    (F.map c ≫ δ F S S) ≫ (β_ (F.obj S) (F.obj S)).hom = F.map c ≫ δ F S S := by
  have h1 := congrArg (fun f => F.map f ≫ δ F S S) h
  simp only [Functor.map_comp, Functor.map_braiding, Category.assoc,
    Functor.Monoidal.μ_δ, Category.comp_id] at h1
  rw [Category.assoc, h1]

/-- A monoidal functor carries the Frobenius law `m ≫ c = S ◁ c ≫ α⁻¹ ≫ m ▷ S` to the same
law for the induced product and coproduct on `F.obj S`. -/
theorem Monoidal.map_frobenius_left [F.Monoidal] (m : S ⊗ S ⟶ S) (c : S ⟶ S ⊗ S)
    (h : m ≫ c = S ◁ c ≫ (α_ S S S).inv ≫ m ▷ S) :
    (μ F S S ≫ F.map m) ≫ (F.map c ≫ δ F S S) =
      F.obj S ◁ (F.map c ≫ δ F S S) ≫ (α_ _ _ _).inv ≫ (μ F S S ≫ F.map m) ▷ F.obj S := by
  have := congrArg (fun f => μ F S S ≫ F.map f ≫ δ F S S) h
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id] at this
  rw [Category.assoc, this]
  simp

/-- A monoidal functor carries the Frobenius law `m ≫ c = c ▷ S ≫ α ≫ S ◁ m` to the same law
for the induced product and coproduct on `F.obj S`. -/
theorem Monoidal.map_frobenius_right [F.Monoidal] (m : S ⊗ S ⟶ S) (c : S ⟶ S ⊗ S)
    (h : m ≫ c = c ▷ S ≫ (α_ S S S).hom ≫ S ◁ m) :
    (μ F S S ≫ F.map m) ≫ (F.map c ≫ δ F S S) =
      (F.map c ≫ δ F S S) ▷ F.obj S ≫ (α_ _ _ _).hom ≫ F.obj S ◁ (μ F S S ≫ F.map m) := by
  have := congrArg (fun f => μ F S S ≫ F.map f ≫ δ F S S) h
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id] at this
  rw [Category.assoc, this]
  simp

end General

end Functor

namespace NatTrans.IsMonoidal

variable {F G : C ⥤ D} (τ : F ⟶ G) {S : C}

/-- The component at `S` of a monoidal natural transformation commutes with the products
induced by `m : S ⊗ S ⟶ S`. -/
theorem μ_map_comp_app [F.LaxMonoidal] [G.LaxMonoidal] [NatTrans.IsMonoidal τ]
    (m : S ⊗ S ⟶ S) :
    (μ F S S ≫ F.map m) ≫ τ.app S = (τ.app S ⊗ₘ τ.app S) ≫ μ G S S ≫ G.map m := by
  simp

/-- The component at `S` of a monoidal natural transformation carries the unit induced by
`u : 𝟙_ C ⟶ S` to the induced unit. -/
theorem ε_map_comp_app [F.LaxMonoidal] [G.LaxMonoidal] [NatTrans.IsMonoidal τ]
    (u : 𝟙_ C ⟶ S) :
    (ε F ≫ F.map u) ≫ τ.app S = ε G ≫ G.map u := by
  simp

/-- The component at `S` of a monoidal natural transformation between monoidal functors
commutes with the coproducts induced by `c : S ⟶ S ⊗ S`. -/
theorem app_comp_map_δ [F.Monoidal] [G.Monoidal] [NatTrans.IsMonoidal τ] (c : S ⟶ S ⊗ S) :
    τ.app S ≫ G.map c ≫ δ G S S = (F.map c ≫ δ F S S) ≫ (τ.app S ⊗ₘ τ.app S) := by
  rw [← τ.naturality_assoc, app_tensor_comp_δ, Category.assoc]

/-- The component at `S` of a monoidal natural transformation between monoidal functors
commutes with the counits induced by `e : S ⟶ 𝟙_ C`. -/
theorem app_comp_map_η [F.Monoidal] [G.Monoidal] [NatTrans.IsMonoidal τ] (e : S ⟶ 𝟙_ C) :
    τ.app S ≫ G.map e ≫ η G = F.map e ≫ η F := by
  rw [← τ.naturality_assoc, app_unit_comp_η]

end NatTrans.IsMonoidal

section ModuleCat

open TensorProduct

variable {k : Type w} [CommRing k]

namespace Functor

variable (F : C ⥤ ModuleCat.{w} k) {S : C}

/-- The product on the module `F.obj S` induced by a morphism `m : S ⊗ S ⟶ S`: the tensor
comparison `F.obj S ⊗ F.obj S ⟶ F.obj (S ⊗ S)` of the lax monoidal functor `F`, followed by
`F.map m`. -/
def inducedMul [F.LaxMonoidal] (m : S ⊗ S ⟶ S) : F.obj S ⊗[k] F.obj S →ₗ[k] F.obj S :=
  (μ F S S ≫ F.map m).hom

/-- The unit of the module `F.obj S` induced by a morphism `u : 𝟙_ C ⟶ S`: the unit comparison
`k ⟶ F.obj (𝟙_ C)` of the lax monoidal functor `F`, followed by `F.map u`. -/
def inducedUnit [F.LaxMonoidal] (u : 𝟙_ C ⟶ S) : k →ₗ[k] F.obj S :=
  (ε F ≫ F.map u).hom

/-- The coproduct on the module `F.obj S` induced by a morphism `c : S ⟶ S ⊗ S`: the map
`F.map c`, followed by the tensor comparison `F.obj (S ⊗ S) ⟶ F.obj S ⊗ F.obj S` of the oplax
monoidal functor `F`. -/
def inducedComul [F.OplaxMonoidal] (c : S ⟶ S ⊗ S) : F.obj S →ₗ[k] F.obj S ⊗[k] F.obj S :=
  (F.map c ≫ δ F S S).hom

/-- The counit of the module `F.obj S` induced by a morphism `e : S ⟶ 𝟙_ C`: the map `F.map e`,
followed by the unit comparison `F.obj (𝟙_ C) ⟶ k` of the oplax monoidal functor `F`. -/
def inducedCounit [F.OplaxMonoidal] (e : S ⟶ 𝟙_ C) : F.obj S →ₗ[k] k :=
  (F.map e ≫ η F).hom

theorem inducedMul_apply [F.LaxMonoidal] (m : S ⊗ S ⟶ S) (x : F.obj S ⊗[k] F.obj S) :
    F.inducedMul m x = (F.map m).hom ((μ F S S).hom x) :=
  rfl

theorem inducedUnit_apply [F.LaxMonoidal] (u : 𝟙_ C ⟶ S) (r : k) :
    F.inducedUnit u r = (F.map u).hom ((ε F).hom r) :=
  rfl

theorem inducedComul_apply [F.OplaxMonoidal] (c : S ⟶ S ⊗ S) (a : F.obj S) :
    F.inducedComul c a = (δ F S S).hom ((F.map c).hom a) :=
  rfl

theorem inducedCounit_apply [F.OplaxMonoidal] (e : S ⟶ 𝟙_ C) (a : F.obj S) :
    F.inducedCounit e a = (η F).hom ((F.map e).hom a) :=
  rfl

/-- The product induced by an associative `m` is associative. -/
theorem inducedMul_assoc [F.LaxMonoidal] (m : S ⊗ S ⟶ S)
    (h : m ▷ S ≫ m = (α_ S S S).hom ≫ S ◁ m ≫ m) :
    F.inducedMul m ∘ₗ (F.inducedMul m).rTensor (F.obj S) =
      F.inducedMul m ∘ₗ (F.inducedMul m).lTensor (F.obj S) ∘ₗ
        (TensorProduct.assoc k (F.obj S) (F.obj S) (F.obj S)).toLinearMap :=
  congrArg ModuleCat.Hom.hom (LaxMonoidal.map_mul_assoc F m h)

/-- Associativity of the induced product, on elements. -/
theorem inducedMul_assoc_apply [F.LaxMonoidal] (m : S ⊗ S ⟶ S)
    (h : m ▷ S ≫ m = (α_ S S S).hom ≫ S ◁ m ≫ m) (a b c : F.obj S) :
    F.inducedMul m (F.inducedMul m (a ⊗ₜ b) ⊗ₜ c) =
      F.inducedMul m (a ⊗ₜ F.inducedMul m (b ⊗ₜ c)) :=
  LinearMap.congr_fun (F.inducedMul_assoc m h) ((a ⊗ₜ b) ⊗ₜ c)

/-- The unit induced by a left unit `u` of `m` is a left unit of the induced product. -/
theorem inducedMul_inducedUnit_left [F.LaxMonoidal] (m : S ⊗ S ⟶ S) (u : 𝟙_ C ⟶ S)
    (h : u ▷ S ≫ m = (λ_ S).hom) :
    F.inducedMul m ∘ₗ (F.inducedUnit u).rTensor (F.obj S) =
      (TensorProduct.lid k (F.obj S)).toLinearMap :=
  congrArg ModuleCat.Hom.hom (LaxMonoidal.map_one_mul F m u h)

/-- The left unit law of the induced product, on elements. -/
theorem inducedMul_inducedUnit_left_apply [F.LaxMonoidal] (m : S ⊗ S ⟶ S) (u : 𝟙_ C ⟶ S)
    (h : u ▷ S ≫ m = (λ_ S).hom) (r : k) (a : F.obj S) :
    F.inducedMul m (F.inducedUnit u r ⊗ₜ a) = r • a :=
  LinearMap.congr_fun (F.inducedMul_inducedUnit_left m u h) (r ⊗ₜ a)

/-- The unit induced by a right unit `u` of `m` is a right unit of the induced product. -/
theorem inducedMul_inducedUnit_right [F.LaxMonoidal] (m : S ⊗ S ⟶ S) (u : 𝟙_ C ⟶ S)
    (h : S ◁ u ≫ m = (ρ_ S).hom) :
    F.inducedMul m ∘ₗ (F.inducedUnit u).lTensor (F.obj S) =
      (TensorProduct.rid k (F.obj S)).toLinearMap :=
  congrArg ModuleCat.Hom.hom (LaxMonoidal.map_mul_one F m u h)

/-- The right unit law of the induced product, on elements. -/
theorem inducedMul_inducedUnit_right_apply [F.LaxMonoidal] (m : S ⊗ S ⟶ S) (u : 𝟙_ C ⟶ S)
    (h : S ◁ u ≫ m = (ρ_ S).hom) (a : F.obj S) (r : k) :
    F.inducedMul m (a ⊗ₜ F.inducedUnit u r) = r • a :=
  LinearMap.congr_fun (F.inducedMul_inducedUnit_right m u h) (a ⊗ₜ r)

/-- The product induced by a commutative `m` through a lax braided functor is commutative. -/
theorem inducedMul_comm [BraidedCategory C] [F.LaxBraided] (m : S ⊗ S ⟶ S)
    (h : (β_ S S).hom ≫ m = m) :
    F.inducedMul m ∘ₗ (TensorProduct.comm k (F.obj S) (F.obj S)).toLinearMap =
      F.inducedMul m :=
  congrArg ModuleCat.Hom.hom (LaxBraided.map_mul_comm F m h)

/-- Commutativity of the induced product, on elements. -/
theorem inducedMul_comm_apply [BraidedCategory C] [F.LaxBraided] (m : S ⊗ S ⟶ S)
    (h : (β_ S S).hom ≫ m = m) (a b : F.obj S) :
    F.inducedMul m (a ⊗ₜ b) = F.inducedMul m (b ⊗ₜ a) :=
  LinearMap.congr_fun (F.inducedMul_comm m h) (b ⊗ₜ a)

/-- The coproduct induced by a coassociative `c` is coassociative. -/
theorem inducedComul_coassoc [F.OplaxMonoidal] (c : S ⟶ S ⊗ S)
    (h : c ≫ S ◁ c = c ≫ c ▷ S ≫ (α_ S S S).hom) :
    (TensorProduct.assoc k (F.obj S) (F.obj S) (F.obj S)).toLinearMap ∘ₗ
        (F.inducedComul c).rTensor (F.obj S) ∘ₗ F.inducedComul c =
      (F.inducedComul c).lTensor (F.obj S) ∘ₗ F.inducedComul c :=
  (congrArg ModuleCat.Hom.hom (OplaxMonoidal.map_comul_assoc F c h)).symm

/-- The counit induced by a left counit `e` of `c` is a left counit of the induced
coproduct. -/
theorem rTensor_inducedCounit_comp_inducedComul [F.OplaxMonoidal] (c : S ⟶ S ⊗ S)
    (e : S ⟶ 𝟙_ C) (h : c ≫ e ▷ S = (λ_ S).inv) :
    (F.inducedCounit e).rTensor (F.obj S) ∘ₗ F.inducedComul c =
      TensorProduct.mk k k (F.obj S) 1 := by
  refine (congrArg ModuleCat.Hom.hom (OplaxMonoidal.map_counit_comul F c e h)).trans ?_
  ext a
  rfl

/-- The counit induced by a right counit `e` of `c` is a right counit of the induced
coproduct. -/
theorem lTensor_inducedCounit_comp_inducedComul [F.OplaxMonoidal] (c : S ⟶ S ⊗ S)
    (e : S ⟶ 𝟙_ C) (h : c ≫ S ◁ e = (ρ_ S).inv) :
    (F.inducedCounit e).lTensor (F.obj S) ∘ₗ F.inducedComul c =
      (TensorProduct.mk k (F.obj S) k).flip 1 := by
  refine (congrArg ModuleCat.Hom.hom (OplaxMonoidal.map_comul_counit F c e h)).trans ?_
  ext a
  rfl

/-- The coproduct induced by a cocommutative `c` through a braided functor is cocommutative. -/
theorem inducedComul_comm [BraidedCategory C] [F.Braided] (c : S ⟶ S ⊗ S)
    (h : c ≫ (β_ S S).hom = c) :
    (TensorProduct.comm k (F.obj S) (F.obj S)).toLinearMap ∘ₗ F.inducedComul c =
      F.inducedComul c :=
  congrArg ModuleCat.Hom.hom (Braided.map_comul_comm F c h)

/-- The first Frobenius law for the induced product and coproduct. -/
theorem inducedComul_comp_inducedMul_eq_rTensor [F.Monoidal] (m : S ⊗ S ⟶ S) (c : S ⟶ S ⊗ S)
    (h : m ≫ c = S ◁ c ≫ (α_ S S S).inv ≫ m ▷ S) :
    F.inducedComul c ∘ₗ F.inducedMul m =
      (F.inducedMul m).rTensor (F.obj S) ∘ₗ
        (TensorProduct.assoc k (F.obj S) (F.obj S) (F.obj S)).symm.toLinearMap ∘ₗ
          (F.inducedComul c).lTensor (F.obj S) :=
  congrArg ModuleCat.Hom.hom (Monoidal.map_frobenius_left F m c h)

/-- The second Frobenius law for the induced product and coproduct. -/
theorem inducedComul_comp_inducedMul_eq_lTensor [F.Monoidal] (m : S ⊗ S ⟶ S) (c : S ⟶ S ⊗ S)
    (h : m ≫ c = c ▷ S ≫ (α_ S S S).hom ≫ S ◁ m) :
    F.inducedComul c ∘ₗ F.inducedMul m =
      (F.inducedMul m).lTensor (F.obj S) ∘ₗ
        (TensorProduct.assoc k (F.obj S) (F.obj S) (F.obj S)).toLinearMap ∘ₗ
          (F.inducedComul c).rTensor (F.obj S) :=
  congrArg ModuleCat.Hom.hom (Monoidal.map_frobenius_right F m c h)

end Functor

namespace NatTrans.IsMonoidal

variable {F G : C ⥤ ModuleCat.{w} k} (τ : F ⟶ G) {S : C}

/-- The component at `S` of a monoidal natural transformation preserves the induced product:
`τ_S ∘ μ_F = μ_G ∘ (τ_S ⊗ τ_S)`. -/
theorem app_comp_inducedMul [F.LaxMonoidal] [G.LaxMonoidal] [NatTrans.IsMonoidal τ]
    (m : S ⊗ S ⟶ S) :
    (τ.app S).hom ∘ₗ F.inducedMul m =
      G.inducedMul m ∘ₗ TensorProduct.map (τ.app S).hom (τ.app S).hom :=
  congrArg ModuleCat.Hom.hom (μ_map_comp_app τ m)

/-- The component at `S` of a monoidal natural transformation preserves the induced unit:
`τ_S ∘ η_F = η_G`. -/
theorem app_comp_inducedUnit [F.LaxMonoidal] [G.LaxMonoidal] [NatTrans.IsMonoidal τ]
    (u : 𝟙_ C ⟶ S) :
    (τ.app S).hom ∘ₗ F.inducedUnit u = G.inducedUnit u :=
  congrArg ModuleCat.Hom.hom (ε_map_comp_app τ u)

/-- The component at `S` of a monoidal natural transformation between monoidal functors
preserves the induced coproduct: `Δ_G ∘ τ_S = (τ_S ⊗ τ_S) ∘ Δ_F`. -/
theorem inducedComul_comp_app [F.Monoidal] [G.Monoidal] [NatTrans.IsMonoidal τ]
    (c : S ⟶ S ⊗ S) :
    G.inducedComul c ∘ₗ (τ.app S).hom =
      TensorProduct.map (τ.app S).hom (τ.app S).hom ∘ₗ F.inducedComul c :=
  congrArg ModuleCat.Hom.hom (app_comp_map_δ τ c)

/-- The component at `S` of a monoidal natural transformation between monoidal functors
preserves the induced counit: `ε_G ∘ τ_S = ε_F`. -/
theorem inducedCounit_comp_app [F.Monoidal] [G.Monoidal] [NatTrans.IsMonoidal τ]
    (e : S ⟶ 𝟙_ C) :
    G.inducedCounit e ∘ₗ (τ.app S).hom = F.inducedCounit e :=
  congrArg ModuleCat.Hom.hom (app_comp_map_η τ e)

end NatTrans.IsMonoidal

end ModuleCat

end CategoryTheory
