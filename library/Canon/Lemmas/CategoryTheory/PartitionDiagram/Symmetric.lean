import Canon.Lemmas.CategoryTheory.PartitionDiagram.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetry of the partition category

The crossings of strands make the partition category with parameter `t` a symmetric monoidal
category.

## Main definitions and results

* `CategoryTheory.DeligneCategory.Pre.braidingIso`: the crossing of `[n]` over `[m]`.
* `CategoryTheory.DeligneCategory.Pre.tensorHom_comp_braiding`: the crossing is natural.
* `CategoryTheory.DeligneCategory.Pre.braidedCategory`, `symmetricCategory`: the partition
  category is symmetric monoidal.
* `CategoryTheory.DeligneCategory.Pre.braiding_hom`: the braiding is the crossing diagram.
-/

universe u

namespace CategoryTheory

open MonoidalCategory

namespace DeligneCategory.Pre

variable {k : Type u} [CommRing k] {t : k}

open PartitionDiagram

/-- Crossing `[n]` over `[m]` and then `[m]` over `[n]` is the identity. -/
theorem braiding_comp_braiding (X Y : DeligneCategory.Pre k t) :
    @CategoryStruct.comp (DeligneCategory.Pre k t) _ (X ⊗ Y) (Y ⊗ X) (X ⊗ Y)
      (WeightedPartitionCategory.braiding X Y) (WeightedPartitionCategory.braiding Y X) =
      𝟙 (X ⊗ Y) :=
  (single_comp_single (X := X ⊗ Y) (Y := Y ⊗ X) (Z := X ⊗ Y) _ _ 1 1).trans
    (by rw [braid_comp_braid, braid_loops_braid, pow_zero, one_mul, one_mul]; rfl)

/-- The crossing of `[n]` over `[m]` as an isomorphism of the partition category. -/
noncomputable def braidingIso (X Y : DeligneCategory.Pre k t) : X ⊗ Y ≅ Y ⊗ X where
  hom := WeightedPartitionCategory.braiding X Y
  inv := WeightedPartitionCategory.braiding Y X
  hom_inv_id := braiding_comp_braiding X Y
  inv_hom_id := braiding_comp_braiding Y X

/-- The crossing is natural in both strands. -/
theorem tensorHom_comp_braiding {X₁ Y₁ X₂ Y₂ : DeligneCategory.Pre k t} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ (braidingIso Y₁ Y₂).hom = (braidingIso X₁ X₂).hom ≫ (g ⊗ₘ f) := by
  repeat rw [tensorHom_def]
  induction f using hom_induction with
  | zero => simp only [WeightedPartitionCategory.tensorHom_zero_left,
      WeightedPartitionCategory.tensorHom_zero_right, Limits.zero_comp, Limits.comp_zero]
  | add f f' hf hf' =>
    simp only [WeightedPartitionCategory.tensorHom_add_left,
      WeightedPartitionCategory.tensorHom_add_right, Preadditive.add_comp,
      Preadditive.comp_add, hf, hf']
  | single p a =>
    induction g using hom_induction with
    | zero => simp only [WeightedPartitionCategory.tensorHom_zero_left,
        WeightedPartitionCategory.tensorHom_zero_right, Limits.zero_comp, Limits.comp_zero]
    | add g g' hg hg' =>
      simp only [WeightedPartitionCategory.tensorHom_add_left,
        WeightedPartitionCategory.tensorHom_add_right, Preadditive.add_comp,
        Preadditive.comp_add, hg, hg']
    | single q b =>
      rw [WeightedPartitionCategory.tensorHom_single_single,
        WeightedPartitionCategory.tensorHom_single_single]
      refine (single_comp_single (X := X₁ ⊗ X₂) (Y := Y₁ ⊗ Y₂) (Z := Y₂ ⊗ Y₁) _ _ _ 1).trans
        ((single_comp_single (X := X₁ ⊗ X₂) (Y := X₂ ⊗ X₁) (Z := Y₂ ⊗ Y₁) _ _ 1 _).trans ?_).symm
      rw [tensor_comp_braid, tensor_loops_braid, braid_loops_tensor]
      congr 1
      ring

/-- The forward hexagon identity for the crossings. -/
theorem hexagon_forward (X Y Z : DeligneCategory.Pre k t) :
    (α_ X Y Z).hom ≫ (braidingIso X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((braidingIso X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (braidingIso X Z).hom) := by
  have h₁ : (α_ X Y Z).hom ≫ (braidingIso X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      Finsupp.single ((braid X.n (Y.n + Z.n)).cast (Nat.add_assoc X.n Y.n Z.n).symm
        (Nat.add_assoc Y.n Z.n X.n)) 1 :=
    eqToHom_comp_single_comp_eqToHom (X := X ⊗ (Y ⊗ Z)) (Y := (Y ⊗ Z) ⊗ X)
      (congrArg WeightedPartitionCategory.mk (Nat.add_assoc X.n Y.n Z.n))
      (congrArg WeightedPartitionCategory.mk (Nat.add_assoc Y.n Z.n X.n)) _ 1
  have h₂ : ((braidingIso X Y).hom ▷ Z) ≫ (α_ Y X Z).hom =
      Finsupp.single (((braid X.n Y.n).tensor (identity Z.n)).cast rfl
        (Nat.add_assoc Y.n X.n Z.n)) 1 :=
    (congrArg (· ≫ (α_ Y X Z).hom)
      (single_whiskerRight (X := X ⊗ Y) (Y := Y ⊗ X) (braid X.n Y.n) 1 Z)).trans
      (single_comp_eqToHom_right (X := (X ⊗ Y) ⊗ Z) (Y := (Y ⊗ X) ⊗ Z)
        (congrArg WeightedPartitionCategory.mk (Nat.add_assoc Y.n X.n Z.n)) _ 1)
  have h₃ : Y ◁ (braidingIso X Z).hom =
      Finsupp.single ((identity Y.n).tensor (braid X.n Z.n)) 1 :=
    whiskerLeft_single Y (Y := X ⊗ Z) (Z := Z ⊗ X) (braid X.n Z.n) 1
  rw [h₁, ← Category.assoc, h₂, h₃]
  refine (single_comp_single (X := (X ⊗ Y) ⊗ Z) (Y := Y ⊗ (X ⊗ Z)) (Z := Y ⊗ (Z ⊗ X))
    _ _ 1 1).trans ?_ |>.symm
  rw [braid_tensor_comp_tensor_braid, braid_tensor_loops_tensor_braid, pow_zero, one_mul,
    one_mul]

/-- The reverse hexagon identity for the crossings. -/
theorem hexagon_reverse (X Y Z : DeligneCategory.Pre k t) :
    (α_ X Y Z).inv ≫ (braidingIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (braidingIso Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((braidingIso X Z).hom ▷ Y) := by
  have h₁ : (α_ X Y Z).inv ≫ (braidingIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      Finsupp.single ((braid (X.n + Y.n) Z.n).cast (Nat.add_assoc X.n Y.n Z.n)
        (Nat.add_assoc Z.n X.n Y.n).symm) 1 :=
    eqToHom_comp_single_comp_eqToHom (X := (X ⊗ Y) ⊗ Z) (Y := Z ⊗ (X ⊗ Y))
      (congrArg WeightedPartitionCategory.mk (Nat.add_assoc X.n Y.n Z.n)).symm
      (congrArg WeightedPartitionCategory.mk (Nat.add_assoc Z.n X.n Y.n)).symm _ 1
  have h₂ : (X ◁ (braidingIso Y Z).hom) ≫ (α_ X Z Y).inv =
      Finsupp.single (((identity X.n).tensor (braid Y.n Z.n)).cast rfl
        (Nat.add_assoc X.n Z.n Y.n).symm) 1 :=
    (congrArg (· ≫ (α_ X Z Y).inv)
      (whiskerLeft_single X (Y := Y ⊗ Z) (Z := Z ⊗ Y) (braid Y.n Z.n) 1)).trans
      (single_comp_eqToHom_right (X := X ⊗ (Y ⊗ Z)) (Y := X ⊗ (Z ⊗ Y))
        (congrArg WeightedPartitionCategory.mk (Nat.add_assoc X.n Z.n Y.n)).symm _ 1)
  have h₃ : (braidingIso X Z).hom ▷ Y =
      Finsupp.single ((braid X.n Z.n).tensor (identity Y.n)) 1 :=
    single_whiskerRight (X := X ⊗ Z) (Y := Z ⊗ X) (braid X.n Z.n) 1 Y
  rw [h₁, ← Category.assoc, h₂, h₃]
  refine (single_comp_single (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Z) ⊗ Y) (Z := (Z ⊗ X) ⊗ Y)
    _ _ 1 1).trans ?_ |>.symm
  rw [tensor_braid_comp_braid_tensor, tensor_braid_loops_braid_tensor, pow_zero, one_mul,
    one_mul]

/-- The partition category is braided by the crossings. -/
noncomputable instance braidedCategory : BraidedCategory (DeligneCategory.Pre k t) where
  braiding := braidingIso
  braiding_naturality_right X {_ _} f := tensorHom_comp_braiding (𝟙 X) f
  braiding_naturality_left {_ _} f Z := tensorHom_comp_braiding f (𝟙 Z)
  hexagon_forward := hexagon_forward
  hexagon_reverse := hexagon_reverse

/-- The partition category is symmetric: crossing twice is the identity. -/
noncomputable instance symmetricCategory : SymmetricCategory (DeligneCategory.Pre k t) where
  symmetry := braiding_comp_braiding

/-- The braiding of the partition category is the crossing diagram. -/
theorem braiding_hom (X Y : DeligneCategory.Pre k t) :
    (β_ X Y).hom = Finsupp.single (braid X.n Y.n) 1 :=
  rfl

end DeligneCategory.Pre

end CategoryTheory
