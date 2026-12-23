/-
The tensor product over the algebra of two free bimodules is free.
-/
import Canon.Lemmas.Bimod.Free
import Canon.Lemmas.Bimod.TensorPi

/-!
# The tensor product of two free bimodules is free

For an algebra `A` of a monoidal category and objects `X`, `Y`, the tensor product over `A` of
the free bimodules `A ⊗ (X ⊗ A)` and `A ⊗ (Y ⊗ A)` is the free bimodule on `X ⊗ (A ⊗ Y)`
(`TensorCat.BimodCatB.nonempty_free_tensor_free_iso`).

The isomorphism is induced by `TensorCat.FreeBimod.contract`, which multiplies the two middle
factors, `(a ⊗ x ⊗ a') ⊗ (a'' ⊗ y ⊗ a''') ↦ a ⊗ (x ⊗ a' a'' ⊗ y) ⊗ a'''`; its inverse is
`TensorCat.FreeBimod.expand`, `a ⊗ (x ⊗ c ⊗ y) ⊗ a' ↦ (a ⊗ x ⊗ c) ⊗ (1 ⊗ y ⊗ a')`, followed by
the quotient morphism.  All the identities are checked in the ambient category.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

namespace FreeBimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A] (X Y : C)

/-- Multiplication of the two middle factors of a tensor product of two free bimodules:
`(a ⊗ x ⊗ a') ⊗ (a'' ⊗ y ⊗ a''') ↦ a ⊗ (x ⊗ a' a'' ⊗ y) ⊗ a'''`. -/
def contract : (A ⊗ (X ⊗ A)) ⊗ (A ⊗ (Y ⊗ A)) ⟶ A ⊗ ((X ⊗ (A ⊗ Y)) ⊗ A) :=
  𝟙 _ ⊗≫ (A ⊗ X) ◁ μ[A] ▷ (Y ⊗ A) ⊗≫ 𝟙 _

/-- Insertion of a unit into the free bimodule on `X ⊗ (A ⊗ Y)`:
`a ⊗ (x ⊗ c ⊗ y) ⊗ a' ↦ (a ⊗ x ⊗ c) ⊗ (1 ⊗ y ⊗ a')`. -/
def expand : A ⊗ ((X ⊗ (A ⊗ Y)) ⊗ A) ⟶ (A ⊗ (X ⊗ A)) ⊗ (A ⊗ (Y ⊗ A)) :=
  𝟙 _ ⊗≫ (A ⊗ (X ⊗ A)) ◁ η[A] ▷ (Y ⊗ A) ⊗≫ 𝟙 _

/-- The contraction is balanced over `A`: `(m a) n` and `m (a n)` have the same image. -/
theorem contract_balanced :
    ((α_ A (X ⊗ A) A).hom ≫ A ◁ ((α_ X A A).hom ≫ X ◁ μ[A])) ▷ (A ⊗ (Y ⊗ A)) ≫
        contract A X Y =
      (α_ (A ⊗ (X ⊗ A)) A (A ⊗ (Y ⊗ A))).hom ≫
        (A ⊗ (X ⊗ A)) ◁ ((α_ A A (Y ⊗ A)).inv ≫ μ[A] ▷ (Y ⊗ A)) ≫ contract A X Y := by
  calc ((α_ A (X ⊗ A) A).hom ≫ A ◁ ((α_ X A A).hom ≫ X ◁ μ[A])) ▷ (A ⊗ (Y ⊗ A)) ≫
        contract A X Y
      = 𝟙 _ ⊗≫ (A ⊗ X) ◁ (μ[A] ▷ A ≫ μ[A]) ▷ (Y ⊗ A) ⊗≫ 𝟙 _ := by
        simp only [contract]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ X) ◁ ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) ▷ (Y ⊗ A) ⊗≫ 𝟙 _ := by
        rw [mul_assoc]
    _ = (α_ (A ⊗ (X ⊗ A)) A (A ⊗ (Y ⊗ A))).hom ≫
        (A ⊗ (X ⊗ A)) ◁ ((α_ A A (Y ⊗ A)).inv ≫ μ[A] ▷ (Y ⊗ A)) ≫ contract A X Y := by
        simp only [contract]; monoidal

/-- The contraction is linear on the left. -/
theorem contract_actLeft :
    (α_ A (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A))).inv ≫
        ((α_ A A (X ⊗ A)).inv ≫ μ[A] ▷ (X ⊗ A)) ▷ (A ⊗ (Y ⊗ A)) ≫ contract A X Y =
      A ◁ contract A X Y ≫ (α_ A A ((X ⊗ (A ⊗ Y)) ⊗ A)).inv ≫
        μ[A] ▷ ((X ⊗ (A ⊗ Y)) ⊗ A) := by
  calc (α_ A (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A))).inv ≫
        ((α_ A A (X ⊗ A)).inv ≫ μ[A] ▷ (X ⊗ A)) ▷ (A ⊗ (Y ⊗ A)) ≫ contract A X Y
      = 𝟙 _ ⊗≫ ((μ[A] ▷ X) ▷ ((A ⊗ A) ⊗ (Y ⊗ A)) ≫ (A ⊗ X) ◁ μ[A] ▷ (Y ⊗ A)) ⊗≫ 𝟙 _ := by
        simp only [contract]; monoidal
    _ = 𝟙 _ ⊗≫ (((A ⊗ A) ⊗ X) ◁ μ[A] ▷ (Y ⊗ A) ≫ (μ[A] ▷ X) ▷ (A ⊗ (Y ⊗ A))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = A ◁ contract A X Y ≫ (α_ A A ((X ⊗ (A ⊗ Y)) ⊗ A)).inv ≫
        μ[A] ▷ ((X ⊗ (A ⊗ Y)) ⊗ A) := by
        simp only [contract]; monoidal

/-- The contraction is linear on the right. -/
theorem contract_actRight :
    (α_ (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A)) A).hom ≫
        (A ⊗ (X ⊗ A)) ◁ ((α_ A (Y ⊗ A) A).hom ≫ A ◁ ((α_ Y A A).hom ≫ Y ◁ μ[A])) ≫
          contract A X Y =
      contract A X Y ▷ A ≫ (α_ A ((X ⊗ (A ⊗ Y)) ⊗ A) A).hom ≫
        A ◁ ((α_ (X ⊗ (A ⊗ Y)) A A).hom ≫ (X ⊗ (A ⊗ Y)) ◁ μ[A]) := by
  calc (α_ (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A)) A).hom ≫
        (A ⊗ (X ⊗ A)) ◁ ((α_ A (Y ⊗ A) A).hom ≫ A ◁ ((α_ Y A A).hom ≫ Y ◁ μ[A])) ≫
          contract A X Y
      = 𝟙 _ ⊗≫ (((A ⊗ X) ⊗ ((A ⊗ A) ⊗ Y)) ◁ μ[A] ≫
          ((A ⊗ X) ◁ (μ[A] ▷ Y)) ▷ A) ⊗≫ 𝟙 _ := by
        simp only [contract]; monoidal
    _ = 𝟙 _ ⊗≫ (((A ⊗ X) ◁ (μ[A] ▷ Y)) ▷ (A ⊗ A) ≫
          ((A ⊗ X) ⊗ (A ⊗ Y)) ◁ μ[A]) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = contract A X Y ▷ A ≫ (α_ A ((X ⊗ (A ⊗ Y)) ⊗ A) A).hom ≫
        A ◁ ((α_ (X ⊗ (A ⊗ Y)) A A).hom ≫ (X ⊗ (A ⊗ Y)) ◁ μ[A]) := by
        simp only [contract]; monoidal

/-- The unit insertion is linear on the left. -/
theorem expand_actLeft :
    ((α_ A A ((X ⊗ (A ⊗ Y)) ⊗ A)).inv ≫ μ[A] ▷ ((X ⊗ (A ⊗ Y)) ⊗ A)) ≫ expand A X Y =
      A ◁ expand A X Y ≫ (α_ A (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A))).inv ≫
        ((α_ A A (X ⊗ A)).inv ≫ μ[A] ▷ (X ⊗ A)) ▷ (A ⊗ (Y ⊗ A)) := by
  calc ((α_ A A ((X ⊗ (A ⊗ Y)) ⊗ A)).inv ≫ μ[A] ▷ ((X ⊗ (A ⊗ Y)) ⊗ A)) ≫ expand A X Y
      = 𝟙 _ ⊗≫ ((μ[A] ▷ (X ⊗ A)) ▷ (𝟙_ C ⊗ (Y ⊗ A)) ≫
          (A ⊗ (X ⊗ A)) ◁ η[A] ▷ (Y ⊗ A)) ⊗≫ 𝟙 _ := by
        simp only [expand]; monoidal
    _ = 𝟙 _ ⊗≫ (((A ⊗ A) ⊗ (X ⊗ A)) ◁ η[A] ▷ (Y ⊗ A) ≫
          (μ[A] ▷ (X ⊗ A)) ▷ (A ⊗ (Y ⊗ A))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = A ◁ expand A X Y ≫ (α_ A (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A))).inv ≫
        ((α_ A A (X ⊗ A)).inv ≫ μ[A] ▷ (X ⊗ A)) ▷ (A ⊗ (Y ⊗ A)) := by
        simp only [expand]; monoidal

/-- The unit insertion is linear on the right. -/
theorem expand_actRight :
    ((α_ A ((X ⊗ (A ⊗ Y)) ⊗ A) A).hom ≫
        A ◁ ((α_ (X ⊗ (A ⊗ Y)) A A).hom ≫ (X ⊗ (A ⊗ Y)) ◁ μ[A])) ≫ expand A X Y =
      expand A X Y ▷ A ≫ (α_ (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A)) A).hom ≫
        (A ⊗ (X ⊗ A)) ◁ ((α_ A (Y ⊗ A) A).hom ≫ A ◁ ((α_ Y A A).hom ≫ Y ◁ μ[A])) := by
  calc ((α_ A ((X ⊗ (A ⊗ Y)) ⊗ A) A).hom ≫
        A ◁ ((α_ (X ⊗ (A ⊗ Y)) A A).hom ≫ (X ⊗ (A ⊗ Y)) ◁ μ[A])) ≫ expand A X Y
      = 𝟙 _ ⊗≫ (((A ⊗ (X ⊗ A)) ⊗ (𝟙_ C ⊗ Y)) ◁ μ[A] ≫
          ((A ⊗ (X ⊗ A)) ◁ (η[A] ▷ Y)) ▷ A) ⊗≫ 𝟙 _ := by
        simp only [expand]; monoidal
    _ = 𝟙 _ ⊗≫ (((A ⊗ (X ⊗ A)) ◁ (η[A] ▷ Y)) ▷ (A ⊗ A) ≫
          ((A ⊗ (X ⊗ A)) ⊗ (A ⊗ Y)) ◁ μ[A]) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = expand A X Y ▷ A ≫ (α_ (A ⊗ (X ⊗ A)) (A ⊗ (Y ⊗ A)) A).hom ≫
        (A ⊗ (X ⊗ A)) ◁ ((α_ A (Y ⊗ A) A).hom ≫ A ◁ ((α_ Y A A).hom ≫ Y ◁ μ[A])) := by
        simp only [expand]; monoidal

/-- Inserting a unit and multiplying it away is the identity. -/
theorem expand_contract : expand A X Y ≫ contract A X Y = 𝟙 (A ⊗ ((X ⊗ (A ⊗ Y)) ⊗ A)) := by
  calc expand A X Y ≫ contract A X Y
      = 𝟙 _ ⊗≫ (A ⊗ X) ◁ (A ◁ η[A] ≫ μ[A]) ▷ (Y ⊗ A) ⊗≫ 𝟙 _ := by
        simp only [expand, contract]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ X) ◁ (ρ_ A).hom ▷ (Y ⊗ A) ⊗≫ 𝟙 _ := by rw [mul_one]
    _ = 𝟙 (A ⊗ ((X ⊗ (A ⊗ Y)) ⊗ A)) := by monoidal

/-- Multiplying the middle factors and inserting a unit moves the left factor of the second
bimodule to the first one: `(a ⊗ x ⊗ a') ⊗ (a'' ⊗ y ⊗ a''')` goes to
`(a ⊗ x ⊗ a' a'') ⊗ (1 ⊗ y ⊗ a''')`. -/
theorem contract_expand :
    contract A X Y ≫ expand A X Y =
      (A ⊗ (X ⊗ A)) ◁ (A ◁ ((λ_ (Y ⊗ A)).inv ≫ η[A] ▷ (Y ⊗ A))) ≫
        (α_ (A ⊗ (X ⊗ A)) A (A ⊗ (Y ⊗ A))).inv ≫
          ((α_ A (X ⊗ A) A).hom ≫ A ◁ ((α_ X A A).hom ≫ X ◁ μ[A])) ▷ (A ⊗ (Y ⊗ A)) := by
  calc contract A X Y ≫ expand A X Y
      = 𝟙 _ ⊗≫ (((A ⊗ X) ◁ μ[A]) ▷ (𝟙_ C ⊗ (Y ⊗ A)) ≫
          ((A ⊗ X) ⊗ A) ◁ η[A] ▷ (Y ⊗ A)) ⊗≫ 𝟙 _ := by
        simp only [contract, expand]; monoidal
    _ = 𝟙 _ ⊗≫ (((A ⊗ X) ⊗ (A ⊗ A)) ◁ η[A] ▷ (Y ⊗ A) ≫
          ((A ⊗ X) ◁ μ[A]) ▷ (A ⊗ (Y ⊗ A))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = (A ⊗ (X ⊗ A)) ◁ (A ◁ ((λ_ (Y ⊗ A)).inv ≫ η[A] ▷ (Y ⊗ A))) ≫
        (α_ (A ⊗ (X ⊗ A)) A (A ⊗ (Y ⊗ A))).inv ≫
          ((α_ A (X ⊗ A) A).hom ≫ A ◁ ((α_ X A A).hom ≫ X ◁ μ[A])) ▷ (A ⊗ (Y ⊗ A)) := by
        monoidal

/-- Inserting a unit on the left of an object and multiplying it into a factor `A` on its left
is the identity: `a ⊗ z ↦ a ⊗ 1 ⊗ z ↦ (a · 1) ⊗ z`. -/
theorem whiskerLeft_unit_mul (Z : C) :
    A ◁ ((λ_ Z).inv ≫ η[A] ▷ Z) ≫ (α_ A A Z).inv ≫ μ[A] ▷ Z = 𝟙 (A ⊗ Z) := by
  calc A ◁ ((λ_ Z).inv ≫ η[A] ▷ Z) ≫ (α_ A A Z).inv ≫ μ[A] ▷ Z
      = 𝟙 _ ⊗≫ (A ◁ η[A] ≫ μ[A]) ▷ Z := by monoidal
    _ = 𝟙 _ ⊗≫ (ρ_ A).hom ▷ Z := by rw [mul_one]
    _ = 𝟙 (A ⊗ Z) := by monoidal

/-- The unit insertion `m ⊗ (a ⊗ z) ↦ (m ⊗ a) ⊗ (1 ⊗ z)` is a section of the multiplication
`(m ⊗ a) ⊗ (a' ⊗ z) ↦ m ⊗ (a a' ⊗ z)`. -/
theorem unit_section (W Z : C) :
    (W ◁ (A ◁ ((λ_ Z).inv ≫ η[A] ▷ Z)) ≫ (α_ W A (A ⊗ Z)).inv) ≫ (α_ W A (A ⊗ Z)).hom ≫
        W ◁ ((α_ A A Z).inv ≫ μ[A] ▷ Z) = 𝟙 (W ⊗ (A ⊗ Z)) := by
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, whiskerLeft_unit_mul,
    whiskerLeft_id]

end FreeBimod

section Criterion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A bimodule `F` is the tensor product over `S` of the bimodules `M` and `N` when a balanced
morphism `c : M ⊗ N ⟶ F`, linear on both sides, is split by a morphism `e`, linear on both
sides, in the following sense: `e ≫ c = 𝟙` and `c ≫ e` is the right action of `S` on `M` after
a section `s` of the left action of `S` on `N`.  (The morphism `c` is then a split coequalizer
of the two actions of `S`.) -/
theorem Bimod.nonempty_tensorBimod_iso {R S T : Mon C} (M : Bimod R S) (N : Bimod S T)
    (F : Bimod R T) (c : M.X ⊗ N.X ⟶ F.X) (e : F.X ⟶ M.X ⊗ N.X)
    (s : M.X ⊗ N.X ⟶ (M.X ⊗ S.X) ⊗ N.X)
    (hbal : M.actRight ▷ N.X ≫ c = (α_ M.X S.X N.X).hom ≫ M.X ◁ N.actLeft ≫ c)
    (hcl : (α_ R.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ c = R.X ◁ c ≫ F.actLeft)
    (hcr : (α_ M.X N.X T.X).hom ≫ M.X ◁ N.actRight ≫ c = c ▷ T.X ≫ F.actRight)
    (hel : F.actLeft ≫ e = R.X ◁ e ≫ (α_ R.X M.X N.X).inv ≫ M.actLeft ▷ N.X)
    (her : F.actRight ≫ e = e ▷ T.X ≫ (α_ M.X N.X T.X).hom ≫ M.X ◁ N.actRight)
    (hec : e ≫ c = 𝟙 F.X) (hce : c ≫ e = s ≫ M.actRight ▷ N.X)
    (hs : s ≫ (α_ M.X S.X N.X).hom ≫ M.X ◁ N.actLeft = 𝟙 (M.X ⊗ N.X)) :
    Nonempty (M.tensorBimod N ≅ F) := by
  let f : M.tensorBimod N ⟶ F :=
    { hom := Bimod.tensorDesc M N c hbal
      left_act_hom := by
        rw [← cancel_epi (R.X ◁ Bimod.tensorπ M N), Bimod.whiskerLeft_tensorπ_actLeft_assoc,
          Bimod.tensorπ_tensorDesc, ← whiskerLeft_comp_assoc, Bimod.tensorπ_tensorDesc, hcl]
      right_act_hom := by
        rw [← cancel_epi (Bimod.tensorπ M N ▷ T.X), Bimod.tensorπ_whiskerRight_actRight_assoc,
          Bimod.tensorπ_tensorDesc, ← comp_whiskerRight_assoc, Bimod.tensorπ_tensorDesc, hcr] }
  let g : F ⟶ M.tensorBimod N :=
    { hom := e ≫ Bimod.tensorπ M N
      left_act_hom := by
        rw [whiskerLeft_comp, Category.assoc, Bimod.whiskerLeft_tensorπ_actLeft, reassoc_of% hel]
      right_act_hom := by
        rw [comp_whiskerRight, Category.assoc, Bimod.tensorπ_whiskerRight_actRight,
          reassoc_of% her] }
  refine ⟨{ hom := f, inv := g, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · apply Bimod.hom_ext
    rw [← cancel_epi (Bimod.tensorπ M N)]
    change Bimod.tensorπ M N ≫ Bimod.tensorDesc M N c hbal ≫ e ≫ Bimod.tensorπ M N =
      Bimod.tensorπ M N ≫ 𝟙 _
    rw [Bimod.tensorπ_tensorDesc_assoc, Category.comp_id, reassoc_of% hce,
      Bimod.tensorπ_condition, reassoc_of% hs]
  · apply Bimod.hom_ext
    change (e ≫ Bimod.tensorπ M N) ≫ Bimod.tensorDesc M N c hbal = 𝟙 _
    rw [Category.assoc, Bimod.tensorπ_tensorDesc, hec]

end Criterion

section Main

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **The tensor product of two free bimodules is free.**  For an algebra `A` and objects `X`,
`Y`, the tensor product over `A` of the free bimodules on `X` and on `Y` is isomorphic, as a
bimodule, to the free bimodule on `X ⊗ (A ⊗ Y)`. -/
theorem BimodCatB.nonempty_free_tensor_free_iso (A : Mon C) (X Y : C) :
    Nonempty ((show BimodCatB A from Bimod.free A A X) ⊗ (show BimodCatB A from Bimod.free A A Y) ≅
      (show BimodCatB A from Bimod.free A A (X ⊗ (A.X ⊗ Y)))) :=
  Bimod.nonempty_tensorBimod_iso (Bimod.free A A X) (Bimod.free A A Y)
    (Bimod.free A A (X ⊗ (A.X ⊗ Y))) (FreeBimod.contract A.X X Y) (FreeBimod.expand A.X X Y)
    ((A.X ⊗ (X ⊗ A.X)) ◁ (A.X ◁ ((λ_ (Y ⊗ A.X)).inv ≫ η[A.X] ▷ (Y ⊗ A.X))) ≫
      (α_ (A.X ⊗ (X ⊗ A.X)) A.X (A.X ⊗ (Y ⊗ A.X))).inv)
    (FreeBimod.contract_balanced A.X X Y) (FreeBimod.contract_actLeft A.X X Y)
    (FreeBimod.contract_actRight A.X X Y) (FreeBimod.expand_actLeft A.X X Y)
    (FreeBimod.expand_actRight A.X X Y) (FreeBimod.expand_contract A.X X Y)
    ((FreeBimod.contract_expand A.X X Y).trans (Category.assoc _ _ _).symm)
    (FreeBimod.unit_section A.X (A.X ⊗ (X ⊗ A.X)) (Y ⊗ A.X))

end Main

end TensorCat
