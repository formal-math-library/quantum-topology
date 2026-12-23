import Canon.Lemmas.CategoryTheory.PartitionDiagram.Category
import Canon.Lemmas.CategoryTheory.PartitionDiagram.Tensor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The monoidal structure of the partition category

Juxtaposition of diagrams makes the partition category with parameter `t` a monoidal linear
category: the tensor product of `[n]` and `[m]` is `[n + m]`, the unit is `[0]`, and the
associator and the unitors are the identifications of equal natural numbers.

## Main definitions and results

* `CategoryTheory.WeightedPartitionCategory.tensorHom_single_single` and the bilinearity of
  `WeightedPartitionCategory.tensorHom`.
* `CategoryTheory.DeligneCategory.Pre.eqToHom_comp_single_comp_eqToHom`: a diagram between
  objects identified with others is the transported diagram (`PartitionDiagram.cast`).
* `CategoryTheory.DeligneCategory.Pre.hom_induction`: induction on the morphisms of the
  partition category.
* `CategoryTheory.DeligneCategory.Pre.monoidalCategory`, `monoidalPreadditive`,
  `monoidalLinear`: the partition category is a monoidal linear category.
* `CategoryTheory.DeligneCategory.Pre.tensorHom_def`, `whiskerLeft_single`,
  `single_whiskerRight`: the tensor product is juxtaposition, and the whiskerings of a diagram.
-/

universe u

namespace CategoryTheory

open MonoidalCategory

namespace WeightedPartitionCategory

variable {R : Type u} [CommRing R]
  {w : ∀ n m l : ℕ, PartitionDiagram n m → PartitionDiagram m l → R}
  {X₁ Y₁ X₂ Y₂ : WeightedPartitionCategory R w}

/-- The juxtaposition of two diagrams with coefficients. -/
theorem tensorHom_single_single (p : PartitionDiagram X₁.n Y₁.n) (q : PartitionDiagram X₂.n Y₂.n)
    (a b : R) :
    tensorHom (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂) (Finsupp.single p a)
      (Finsupp.single q b) = Finsupp.single (p.tensor q) (a * b) := by
  unfold tensorHom
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp

/-- Juxtaposition vanishes when its first argument does. -/
theorem tensorHom_zero_left (g : X₂ ⟶ Y₂) : tensorHom (0 : X₁ ⟶ Y₁) g = 0 := by
  simp [tensorHom]

/-- Juxtaposition vanishes when its second argument does. -/
theorem tensorHom_zero_right (f : X₁ ⟶ Y₁) : tensorHom f (0 : X₂ ⟶ Y₂) = 0 := by
  simp [tensorHom]

/-- Juxtaposition is additive in its first argument. -/
theorem tensorHom_add_left (f f' : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorHom (f + f') g = tensorHom f g + tensorHom f' g := by
  unfold tensorHom
  refine Finsupp.sum_add_index' (fun p => ?_) fun p a a' => ?_
  · simp
  · simp only [add_mul, Finsupp.single_add, Finsupp.sum_add]

/-- Juxtaposition is additive in its second argument. -/
theorem tensorHom_add_right (f : X₁ ⟶ Y₁) (g g' : X₂ ⟶ Y₂) :
    tensorHom f (g + g') = tensorHom f g + tensorHom f g' := by
  unfold tensorHom
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun p _ => ?_
  refine Finsupp.sum_add_index' (fun q => ?_) fun q b b' => ?_
  · simp
  · simp only [mul_add, Finsupp.single_add]

/-- Juxtaposition is homogeneous in its first argument. -/
theorem tensorHom_smul_left (c : R) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorHom (c • f) g = c • tensorHom f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [tensorHom_zero_left]
  | add f f' hf hf' =>
    rw [smul_add, tensorHom_add_left, tensorHom_add_left, hf, hf', smul_add]
  | single p a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [tensorHom_zero_right]
    | add g g' hg hg' => rw [tensorHom_add_right, tensorHom_add_right, hg, hg', smul_add]
    | single q b =>
      rw [Finsupp.smul_single, tensorHom_single_single, tensorHom_single_single,
        Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Juxtaposition is homogeneous in its second argument. -/
theorem tensorHom_smul_right (c : R) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorHom f (c • g) = c • tensorHom f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [tensorHom_zero_left]
  | add f f' hf hf' => rw [tensorHom_add_left, tensorHom_add_left, hf, hf', smul_add]
  | single p a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [tensorHom_zero_right]
    | add g g' hg hg' =>
      rw [smul_add, tensorHom_add_right, tensorHom_add_right, hg, hg', smul_add]
    | single q b =>
      rw [Finsupp.smul_single, tensorHom_single_single, tensorHom_single_single,
        Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_left_comm]

end WeightedPartitionCategory

namespace DeligneCategory.Pre

variable {k : Type u} [CommRing k] {t : k}

open PartitionDiagram

/-- A diagram between objects identified with others is the transported diagram. -/
theorem eqToHom_comp_single_comp_eqToHom {X X' Y Y' : DeligneCategory.Pre k t} (hX : X' = X)
    (hY : Y = Y') (p : PartitionDiagram X.n Y.n) (a : k) :
    eqToHom hX ≫ @CategoryStruct.comp (DeligneCategory.Pre k t) _ X Y Y' (Finsupp.single p a)
      (eqToHom hY) =
      Finsupp.single (p.cast (congrArg WeightedPartitionCategory.n hX.symm)
        (congrArg WeightedPartitionCategory.n hY)) a := by
  subst hX hY
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

/-- Moving an identification of objects across a diagram transports the diagram. -/
theorem single_comp_eqToHom {X X' Y Y' : DeligneCategory.Pre k t} (hX : X = X')
    (hY : Y = Y') (p : PartitionDiagram X.n Y.n) (a : k) :
    @CategoryStruct.comp (DeligneCategory.Pre k t) _ X Y Y' (Finsupp.single p a) (eqToHom hY) =
      eqToHom hX ≫ (Finsupp.single (p.cast (congrArg WeightedPartitionCategory.n hX)
        (congrArg WeightedPartitionCategory.n hY)) a : X' ⟶ Y') := by
  subst hX hY
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

/-- An identification of the target of a diagram transports the diagram. -/
theorem single_comp_eqToHom_right {X Y Y' : DeligneCategory.Pre k t} (hY : Y = Y')
    (p : PartitionDiagram X.n Y.n) (a : k) :
    @CategoryStruct.comp (DeligneCategory.Pre k t) _ X Y Y' (Finsupp.single p a) (eqToHom hY) =
      Finsupp.single (p.cast rfl (congrArg WeightedPartitionCategory.n hY)) a := by
  subst hY
  simp only [eqToHom_refl, Category.comp_id]
  rfl

/-- An identification of the source of a diagram transports the diagram. -/
theorem eqToHom_comp_single {X X' Y : DeligneCategory.Pre k t} (hX : X' = X)
    (p : PartitionDiagram X.n Y.n) (a : k) :
    eqToHom hX ≫ (Finsupp.single p a : X ⟶ Y) =
      Finsupp.single (p.cast (congrArg WeightedPartitionCategory.n hX.symm) rfl) a := by
  subst hX
  simp only [eqToHom_refl, Category.id_comp]
  rfl

/-- The data of the monoidal structure of the partition category: the tensor product of
objects is the sum of natural numbers, the tensor product of morphisms is juxtaposition, the
unit is `[0]`, and the associator and the unitors are the identifications of equal natural
numbers. -/
noncomputable instance monoidalCategoryStruct :
    MonoidalCategoryStruct (DeligneCategory.Pre k t) where
  tensorObj X Y := ⟨X.n + Y.n⟩
  whiskerLeft X {_ _} f := WeightedPartitionCategory.tensorHom (𝟙 X) f
  whiskerRight f Y := WeightedPartitionCategory.tensorHom f (𝟙 Y)
  tensorHom f g := WeightedPartitionCategory.tensorHom f g
  tensorUnit := ⟨0⟩
  associator X Y Z := eqToIso (congrArg WeightedPartitionCategory.mk (Nat.add_assoc X.n Y.n Z.n))
  leftUnitor X := eqToIso (congrArg WeightedPartitionCategory.mk (Nat.zero_add X.n))
  rightUnitor X := eqToIso (congrArg WeightedPartitionCategory.mk (Nat.add_zero X.n))

/-- The tensor product of two identities is an identity. -/
theorem id_tensorHom_id (X Y : DeligneCategory.Pre k t) : 𝟙 X ⊗ₘ 𝟙 Y = 𝟙 (X ⊗ Y) :=
  (WeightedPartitionCategory.tensorHom_single_single _ _ 1 1).trans
    (by rw [identity_tensor_identity, mul_one]; rfl)

/-- Tensoring an identification of objects with an identity on its right gives an
identification of objects. -/
theorem eqToHom_tensorHom_id {X Y : DeligneCategory.Pre k t} (h : X = Y)
    (Z : DeligneCategory.Pre k t) :
    eqToHom h ⊗ₘ 𝟙 Z = eqToHom (congrArg (fun X => X ⊗ Z) h) := by
  subst h
  exact id_tensorHom_id X Z

/-- Tensoring an identification of objects with an identity on its left gives an
identification of objects. -/
theorem id_tensorHom_eqToHom (Z : DeligneCategory.Pre k t) {X Y : DeligneCategory.Pre k t}
    (h : X = Y) : 𝟙 Z ⊗ₘ eqToHom h = eqToHom (congrArg (fun X => Z ⊗ X) h) := by
  subst h
  exact id_tensorHom_id Z X

/-- A property of the morphisms of the partition category holds for all of them when it holds
for zero, for sums and for the multiples of the diagrams. -/
theorem hom_induction {X Y : DeligneCategory.Pre k t} {motive : (X ⟶ Y) → Prop}
    (zero : motive 0) (add : ∀ f g, motive f → motive g → motive (f + g))
    (single : ∀ (p : PartitionDiagram X.n Y.n) (a : k), motive (Finsupp.single p a)) :
    ∀ f, motive f :=
  fun f => Finsupp.induction_linear f zero add single

/-- The tensor product of morphisms of the partition category is juxtaposition. -/
theorem tensorHom_def {X₁ Y₁ X₂ Y₂ : DeligneCategory.Pre k t} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = WeightedPartitionCategory.tensorHom f g := rfl

/-- Juxtaposition is compatible with composition in the partition category. -/
theorem tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : DeligneCategory.Pre k t} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  repeat rw [tensorHom_def]
  induction f₁ using hom_induction with
  | zero => simp only [WeightedPartitionCategory.tensorHom_zero_left, Limits.zero_comp]
  | add f f' hf hf' =>
    simp only [WeightedPartitionCategory.tensorHom_add_left, Preadditive.add_comp, hf, hf']
  | single p₁ a₁ =>
    induction f₂ using hom_induction with
    | zero => simp only [WeightedPartitionCategory.tensorHom_zero_right, Limits.zero_comp]
    | add f f' hf hf' =>
      simp only [WeightedPartitionCategory.tensorHom_add_right, Preadditive.add_comp, hf, hf']
    | single p₂ a₂ =>
      induction g₁ using hom_induction with
      | zero => simp only [WeightedPartitionCategory.tensorHom_zero_left, Limits.comp_zero]
      | add g g' hg hg' =>
        simp only [WeightedPartitionCategory.tensorHom_add_left, Preadditive.comp_add, hg, hg']
      | single q₁ b₁ =>
        induction g₂ using hom_induction with
        | zero => simp only [WeightedPartitionCategory.tensorHom_zero_right, Limits.comp_zero]
        | add g g' hg hg' =>
          simp only [WeightedPartitionCategory.tensorHom_add_right, Preadditive.comp_add, hg, hg']
        | single q₂ b₂ =>
          rw [WeightedPartitionCategory.tensorHom_single_single,
            WeightedPartitionCategory.tensorHom_single_single, single_comp_single,
            single_comp_single, single_comp_single,
            WeightedPartitionCategory.tensorHom_single_single,
            tensor_comp_tensor, loops_tensor, pow_add]
          congr 1
          ring

/-- Juxtaposition is associative up to the identification of `(a + b) + c` with
`a + (b + c)`. -/
theorem associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : DeligneCategory.Pre k t} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  repeat rw [tensorHom_def]
  induction f₁ using hom_induction with
  | zero => simp only [WeightedPartitionCategory.tensorHom_zero_left, Limits.zero_comp,
      Limits.comp_zero]
  | add f f' hf hf' =>
    simp only [WeightedPartitionCategory.tensorHom_add_left, Preadditive.add_comp,
      Preadditive.comp_add, hf, hf']
  | single p₁ a₁ =>
    induction f₂ using hom_induction with
    | zero => simp only [WeightedPartitionCategory.tensorHom_zero_left,
        WeightedPartitionCategory.tensorHom_zero_right, Limits.zero_comp, Limits.comp_zero]
    | add f f' hf hf' =>
      simp only [WeightedPartitionCategory.tensorHom_add_left,
        WeightedPartitionCategory.tensorHom_add_right, Preadditive.add_comp,
        Preadditive.comp_add, hf, hf']
    | single p₂ a₂ =>
      induction f₃ using hom_induction with
      | zero => simp only [WeightedPartitionCategory.tensorHom_zero_right, Limits.zero_comp,
          Limits.comp_zero]
      | add f f' hf hf' =>
        simp only [WeightedPartitionCategory.tensorHom_add_right, Preadditive.add_comp,
          Preadditive.comp_add, hf, hf']
      | single p₃ a₃ =>
        rw [WeightedPartitionCategory.tensorHom_single_single,
          WeightedPartitionCategory.tensorHom_single_single,
          WeightedPartitionCategory.tensorHom_single_single,
          WeightedPartitionCategory.tensorHom_single_single]
        refine (single_comp_eqToHom
          (congrArg WeightedPartitionCategory.mk (Nat.add_assoc X₁.n X₂.n X₃.n))
          (congrArg WeightedPartitionCategory.mk (Nat.add_assoc Y₁.n Y₂.n Y₃.n)) _ _).trans ?_
        rw [tensor_assoc, mul_assoc]
        rfl

/-- Juxtaposition with the empty diagram on the left is the identification of `0 + a` with
`a`. -/
theorem leftUnitor_naturality {X Y : DeligneCategory.Pre k t} (f : X ⟶ Y) :
    (𝟙 (𝟙_ (DeligneCategory.Pre k t)) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  repeat rw [tensorHom_def]
  induction f using hom_induction with
  | zero => simp only [WeightedPartitionCategory.tensorHom_zero_right, Limits.zero_comp,
      Limits.comp_zero]
  | add f f' hf hf' =>
    simp only [WeightedPartitionCategory.tensorHom_add_right, Preadditive.add_comp,
      Preadditive.comp_add, hf, hf']
  | single p a =>
    refine (congrArg (· ≫ (λ_ Y).hom)
      (WeightedPartitionCategory.tensorHom_single_single _ p 1 a)).trans ?_
    refine (single_comp_eqToHom
      (congrArg WeightedPartitionCategory.mk (Nat.zero_add X.n))
      (congrArg WeightedPartitionCategory.mk (Nat.zero_add Y.n)) _ _).trans ?_
    rw [show PartitionDiagram.cast _ _ ((identity (𝟙_ (DeligneCategory.Pre k t)).n).tensor p) = p
      from identity_zero_tensor p, one_mul]
    rfl

/-- Juxtaposition with the empty diagram on the right changes nothing. -/
theorem rightUnitor_naturality {X Y : DeligneCategory.Pre k t} (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 (𝟙_ (DeligneCategory.Pre k t))) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  repeat rw [tensorHom_def]
  induction f using hom_induction with
  | zero => simp only [WeightedPartitionCategory.tensorHom_zero_left, Limits.zero_comp,
      Limits.comp_zero]
  | add f f' hf hf' =>
    simp only [WeightedPartitionCategory.tensorHom_add_left, Preadditive.add_comp,
      Preadditive.comp_add, hf, hf']
  | single p a =>
    refine (congrArg (· ≫ (ρ_ Y).hom)
      (WeightedPartitionCategory.tensorHom_single_single p _ a 1)).trans ?_
    rw [show p.tensor (identity (𝟙_ (DeligneCategory.Pre k t)).n) = p
      from tensor_identity_zero p, mul_one]
    exact (Category.comp_id (X := X) (Y := Y) (Finsupp.single p a)).trans
      (Category.id_comp (X := X) (Y := Y) (Finsupp.single p a)).symm

/-- The pentagon identity for the identifications `(a + b) + c = a + (b + c)`. -/
theorem pentagon (W X Y Z : DeligneCategory.Pre k t) :
    ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom :=
  (congrArg₂ (· ≫ ·)
    (eqToHom_tensorHom_id (congrArg WeightedPartitionCategory.mk (Nat.add_assoc W.n X.n Y.n)) Z)
    (congrArg₂ (· ≫ ·) rfl
      (id_tensorHom_eqToHom W
        (congrArg WeightedPartitionCategory.mk (Nat.add_assoc X.n Y.n Z.n))))).trans
    ((congrArg₂ (· ≫ ·) rfl
      (eqToHom_trans
        (congrArg WeightedPartitionCategory.mk (Nat.add_assoc W.n (X.n + Y.n) Z.n)) _)).trans
      ((eqToHom_trans _ _).trans
        (eqToHom_trans
          (congrArg WeightedPartitionCategory.mk (Nat.add_assoc (W.n + X.n) Y.n Z.n))
          (congrArg WeightedPartitionCategory.mk (Nat.add_assoc W.n X.n (Y.n + Z.n)))).symm))

/-- The triangle identity for the identifications `a + 0 = a` and `0 + b = b`. -/
theorem triangle (X Y : DeligneCategory.Pre k t) :
    (α_ X (𝟙_ (DeligneCategory.Pre k t)) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ 𝟙 Y :=
  ((congrArg₂ (· ≫ ·) rfl
    (id_tensorHom_eqToHom X (congrArg WeightedPartitionCategory.mk (Nat.zero_add Y.n)))).trans
    (eqToHom_trans (congrArg WeightedPartitionCategory.mk (Nat.add_assoc X.n 0 Y.n)) _)).trans
    (eqToHom_tensorHom_id (congrArg WeightedPartitionCategory.mk (Nat.add_zero X.n)) Y).symm

/-- The partition category is monoidal under juxtaposition. -/
noncomputable instance monoidalCategory : MonoidalCategory (DeligneCategory.Pre k t) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := id_tensorHom_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom)
    (associator_naturality := associator_naturality)
    (leftUnitor_naturality := leftUnitor_naturality)
    (rightUnitor_naturality := rightUnitor_naturality)
    (pentagon := pentagon)
    (triangle := triangle)

/-- Juxtaposition in the partition category is additive in each argument. -/
instance monoidalPreadditive : MonoidalPreadditive (DeligneCategory.Pre k t) where
  whiskerLeft_zero := WeightedPartitionCategory.tensorHom_zero_right _
  zero_whiskerRight := WeightedPartitionCategory.tensorHom_zero_left _
  whiskerLeft_add f g := WeightedPartitionCategory.tensorHom_add_right _ f g
  add_whiskerRight f g := WeightedPartitionCategory.tensorHom_add_left f g _

/-- Juxtaposition in the partition category is linear in each argument. -/
instance monoidalLinear : MonoidalLinear k (DeligneCategory.Pre k t) where
  whiskerLeft_smul _ _ _ r f := WeightedPartitionCategory.tensorHom_smul_right r _ f
  smul_whiskerRight r _ _ f _ := WeightedPartitionCategory.tensorHom_smul_left r f _

/-- Whiskering a diagram on the left juxtaposes identity strands on its left. -/
theorem whiskerLeft_single (X : DeligneCategory.Pre k t) {Y Z : DeligneCategory.Pre k t}
    (p : PartitionDiagram Y.n Z.n) (a : k) :
    X ◁ (Finsupp.single p a : Y ⟶ Z) = Finsupp.single ((identity X.n).tensor p) a :=
  (WeightedPartitionCategory.tensorHom_single_single (X₁ := X) (Y₁ := X) _ p 1 a).trans
    (by rw [one_mul])

/-- Whiskering a diagram on the right juxtaposes identity strands on its right. -/
theorem single_whiskerRight {X Y : DeligneCategory.Pre k t} (p : PartitionDiagram X.n Y.n)
    (a : k) (Z : DeligneCategory.Pre k t) :
    (Finsupp.single p a : X ⟶ Y) ▷ Z = Finsupp.single (p.tensor (identity Z.n)) a :=
  (WeightedPartitionCategory.tensorHom_single_single (X₂ := Z) (Y₂ := Z) p _ a 1).trans
    (by rw [mul_one])

end DeligneCategory.Pre

end CategoryTheory
