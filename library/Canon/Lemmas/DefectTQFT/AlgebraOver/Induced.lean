/-
Actions induced on the modules of an algebra with two central morphisms into it.
-/
import Canon.Lemmas.DefectTQFT.AlgebraOver.Central

/-!
# Induced actions on modules

Let `a : A ⟶ F` be central with `A` over and `b : B ⟶ F` with `B` under.  A left or right
`F`-module becomes an `A`–`B`-bimodule in one way for which the two pairs of actions are
compatible.

* `DefectTQFT.inducedLeftA`, `inducedLeftB`: the actions on a left module, with
  `inducedLeftA_compat`, `inducedLeftB_compat`, `inducedLeftA_unique`, `inducedLeftB_unique`.
* `DefectTQFT.inducedRightA`, `inducedRightB`: the actions on a right module, with the same four.
* `DefectTQFT.exists_leftModule_bimodule`, `DefectTQFT.exists_rightModule_bimodule`.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A B F X : C}
  [MonObj F]

section Left

variable (l : F ⊗ X ⟶ X)

/-- The action of `A` on a left module through `a`. -/
abbrev inducedLeftA (a : A ⟶ F) : A ⊗ X ⟶ X :=
  a ▷ X ≫ l

/-- The action of `B` on a left module through `b`, `B` passing under the module. -/
abbrev inducedLeftB (b : B ⟶ F) : X ⊗ B ⟶ X :=
  (β_ X B).hom ≫ b ▷ X ≫ l

variable (hl₁ : η[F] ▷ X ≫ l = (λ_ X).hom)
  (hl₂ : μ[F] ▷ X ≫ l = (α_ F F X).hom ≫ F ◁ l ≫ l)

include hl₂ in
/-- The identities for `A` on a left module. -/
theorem inducedLeftA_compat (a : A ⟶ F)
    (ha : (β_ A F).hom ≫ F ◁ a ≫ μ[F] = a ▷ F ≫ μ[F]) :
    A ◁ l ≫ inducedLeftA l a = (α_ A F X).inv ≫ (a ▷ F ≫ μ[F]) ▷ X ≫ l ∧
      (a ▷ F ≫ μ[F]) ▷ X ≫ l =
        (β_ A F).hom ▷ X ≫ (α_ F A X).hom ≫ F ◁ inducedLeftA l a ≫ l := by
  constructor
  · rw [comp_whiskerRight_assoc, hl₂, associator_naturality_left_assoc, Iso.inv_hom_id_assoc,
      whisker_exchange_assoc]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc, ← hl₂]
    simp only [← comp_whiskerRight_assoc, ha]

include hl₂ in
/-- The identities for `B` on a left module. -/
theorem inducedLeftB_compat (b : B ⟶ F)
    (hb : (β_ F B).hom ≫ b ▷ F ≫ μ[F] = F ◁ b ≫ μ[F]) :
    l ▷ B ≫ inducedLeftB l b = (α_ F X B).hom ≫ F ◁ inducedLeftB l b ≫ l ∧
      l ▷ B ≫ inducedLeftB l b = (α_ F X B).hom ≫ F ◁ (β_ X B).hom ≫ (α_ F B X).inv ≫
        (F ◁ b ≫ μ[F]) ▷ X ≫ l := by
  have h1 : (α_ F X B).hom ≫ F ◁ inducedLeftB l b ≫ l = (α_ F X B).hom ≫ F ◁ (β_ X B).hom ≫
      (α_ F B X).inv ≫ (F ◁ b ≫ μ[F]) ▷ X ≫ l := by
    rw [comp_whiskerRight_assoc, hl₂, associator_naturality_middle_assoc, Iso.inv_hom_id_assoc]
    simp [inducedLeftB]
  have h2 : l ▷ B ≫ inducedLeftB l b = (α_ F X B).hom ≫ F ◁ (β_ X B).hom ≫ (α_ F B X).inv ≫
      (F ◁ b ≫ μ[F]) ▷ X ≫ l := by
    rw [← hb, inducedLeftB, braiding_naturality_left_assoc, whisker_exchange_assoc,
      braiding_tensor_left_hom]
    simp only [comp_whiskerRight, Category.assoc]
    rw [hl₂, associator_naturality_left_assoc]
  exact ⟨h2.trans h1.symm, h2⟩

omit [BraidedCategory C] in
include hl₁ in
/-- The action of `A` on a left module is the only one commuting with `l`. -/
theorem inducedLeftA_unique (a : A ⟶ F) (f : A ⊗ X ⟶ X)
    (hf : A ◁ l ≫ f = (α_ A F X).inv ≫ (a ▷ F ≫ μ[F]) ▷ X ≫ l) : f = inducedLeftA l a := by
  calc f = A ◁ ((λ_ X).inv ≫ η[F] ▷ X ≫ l) ≫ f := by rw [hl₁]; simp
    _ = A ◁ (λ_ X).inv ≫ (α_ A (𝟙_ C) X).inv ≫
        (A ◁ η[F] ≫ a ▷ F ≫ μ[F]) ▷ X ≫ l := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, hf,
        associator_inv_naturality_middle_assoc, comp_whiskerRight]
    _ = inducedLeftA l a := by
      rw [whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality]
      simp [inducedLeftA]

include hl₁ in
/-- The action of `B` on a left module is the only one compatible with that on `F`. -/
theorem inducedLeftB_unique (b : B ⟶ F) (f : X ⊗ B ⟶ X)
    (hf : (α_ F X B).hom ≫ F ◁ f ≫ l =
      (α_ F X B).hom ≫ F ◁ (β_ X B).hom ≫ (α_ F B X).inv ≫ (F ◁ b ≫ μ[F]) ▷ X ≫ l) :
    f = inducedLeftB l b := by
  rw [cancel_epi] at hf
  calc f = (λ_ (X ⊗ B)).inv ≫ η[F] ▷ (X ⊗ B) ≫ F ◁ f ≫ l := by
        rw [← whisker_exchange_assoc, hl₁, leftUnitor_naturality, Iso.inv_hom_id_assoc]
    _ = (β_ X B).hom ≫ (λ_ (B ⊗ X)).inv ≫ (α_ (𝟙_ C) B X).inv ≫
        (η[F] ▷ B ≫ F ◁ b ≫ μ[F]) ▷ X ≫ l := by
      rw [hf, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
        leftUnitor_inv_naturality_assoc]
      simp
    _ = inducedLeftB l b := by
      rw [← whisker_exchange_assoc, MonObj.one_mul, leftUnitor_naturality]
      simp [inducedLeftB]

end Left

section Right

variable (r : X ⊗ F ⟶ X)

/-- The action of `A` on a right module through `a`, `A` passing over the module. -/
abbrev inducedRightA (a : A ⟶ F) : A ⊗ X ⟶ X :=
  (β_ A X).hom ≫ X ◁ a ≫ r

/-- The action of `B` on a right module through `b`. -/
abbrev inducedRightB (b : B ⟶ F) : X ⊗ B ⟶ X :=
  X ◁ b ≫ r

variable (hr₁ : X ◁ η[F] ≫ r = (ρ_ X).hom)
  (hr₂ : X ◁ μ[F] ≫ r = (α_ X F F).inv ≫ r ▷ F ≫ r)

include hr₂ in
/-- The identities for `A` on a right module. -/
theorem inducedRightA_compat (a : A ⟶ F)
    (ha : (β_ A F).hom ≫ F ◁ a ≫ μ[F] = a ▷ F ≫ μ[F]) :
    A ◁ r ≫ inducedRightA r a = (α_ A X F).inv ≫ inducedRightA r a ▷ F ≫ r ∧
      A ◁ r ≫ inducedRightA r a = (α_ A X F).inv ≫ (β_ A X).hom ▷ F ≫ (α_ X A F).hom ≫
        X ◁ (a ▷ F ≫ μ[F]) ≫ r := by
  have h1 : (α_ A X F).inv ≫ inducedRightA r a ▷ F ≫ r = (α_ A X F).inv ≫
      (β_ A X).hom ▷ F ≫ (α_ X A F).hom ≫ X ◁ (a ▷ F ≫ μ[F]) ≫ r := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hr₂, associator_inv_naturality_middle_assoc,
      Iso.hom_inv_id_assoc]
    simp [inducedRightA]
  have h2 : A ◁ r ≫ inducedRightA r a = (α_ A X F).inv ≫ (β_ A X).hom ▷ F ≫
      (α_ X A F).hom ≫ X ◁ (a ▷ F ≫ μ[F]) ≫ r := by
    rw [← ha, inducedRightA, braiding_naturality_right_assoc, ← whisker_exchange_assoc,
      braiding_tensor_right_hom]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hr₂, associator_inv_naturality_right_assoc]
  exact ⟨h2.trans h1.symm, h2⟩

include hr₂ in
/-- The identities for `B` on a right module. -/
theorem inducedRightB_compat (b : B ⟶ F)
    (hb : (β_ F B).hom ≫ b ▷ F ≫ μ[F] = F ◁ b ≫ μ[F]) :
    r ▷ B ≫ inducedRightB r b = (α_ X F B).hom ≫ X ◁ (F ◁ b ≫ μ[F]) ≫ r ∧
      X ◁ (F ◁ b ≫ μ[F]) ≫ r =
        X ◁ (β_ F B).hom ≫ (α_ X B F).inv ≫ inducedRightB r b ▷ F ≫ r := by
  constructor
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hr₂, associator_inv_naturality_right_assoc,
      Iso.hom_inv_id_assoc, ← whisker_exchange_assoc]
  · rw [comp_whiskerRight_assoc, ← associator_inv_naturality_middle_assoc, ← hr₂]
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, hb]

omit [BraidedCategory C] in
include hr₁ in
/-- The action of `B` on a right module is the only one commuting with `r`. -/
theorem inducedRightB_unique (b : B ⟶ F) (f : X ⊗ B ⟶ X)
    (hf : r ▷ B ≫ f = (α_ X F B).hom ≫ X ◁ (F ◁ b ≫ μ[F]) ≫ r) : f = inducedRightB r b := by
  calc f = ((ρ_ X).inv ≫ X ◁ η[F] ≫ r) ▷ B ≫ f := by rw [hr₁]; simp
    _ = (ρ_ X).inv ▷ B ≫ (α_ X (𝟙_ C) B).hom ≫ X ◁ (η[F] ▷ B ≫ F ◁ b ≫ μ[F]) ≫ r := by
      simp only [comp_whiskerRight, Category.assoc, hf, associator_naturality_middle_assoc,
        MonoidalCategory.whiskerLeft_comp]
    _ = inducedRightB r b := by
      rw [← whisker_exchange_assoc, MonObj.one_mul, leftUnitor_naturality]
      simp [inducedRightB]

include hr₁ in
/-- The action of `A` on a right module is the only one compatible with that on `F`. -/
theorem inducedRightA_unique (a : A ⟶ F) (f : A ⊗ X ⟶ X)
    (hf : (α_ A X F).inv ≫ f ▷ F ≫ r =
      (α_ A X F).inv ≫ (β_ A X).hom ▷ F ≫ (α_ X A F).hom ≫ X ◁ (a ▷ F ≫ μ[F]) ≫ r) :
    f = inducedRightA r a := by
  rw [cancel_epi] at hf
  calc f = (ρ_ (A ⊗ X)).inv ≫ (A ⊗ X) ◁ η[F] ≫ f ▷ F ≫ r := by
        rw [whisker_exchange_assoc, hr₁, rightUnitor_naturality, Iso.inv_hom_id_assoc]
    _ = (β_ A X).hom ≫ (ρ_ (X ⊗ A)).inv ≫ (α_ X A (𝟙_ C)).hom ≫
        X ◁ (A ◁ η[F] ≫ a ▷ F ≫ μ[F]) ≫ r := by
      rw [hf, whisker_exchange_assoc, associator_naturality_right_assoc,
        rightUnitor_inv_naturality_assoc]
      simp
    _ = inducedRightA r a := by
      rw [whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality]
      simp [inducedRightA]

end Right

variable [MonObj A] [MonObj B]

/-- A left module is a bimodule over the two algebras with the induced actions. -/
theorem exists_leftModule_bimodule (l : F ⊗ X ⟶ X) (hl₁ : η[F] ▷ X ≫ l = (λ_ X).hom)
    (hl₂ : μ[F] ▷ X ≫ l = (α_ F F X).hom ≫ F ◁ l ≫ l) (a : A ⟶ F) (b : B ⟶ F) [IsMonHom a]
    [IsMonHom b] (hb : (β_ F B).hom ≫ b ▷ F ≫ μ[F] = F ◁ b ≫ μ[F]) :
    ∃ Q : BimoduleStructure A B X,
      Q.actLeft = inducedLeftA l a ∧ Q.actRight = inducedLeftB l b := by
  have h := (inducedLeftB_compat l hl₂ b hb).1
  refine ⟨⟨inducedLeftA l a, inducedLeftB l b, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, hl₁]
  · rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, tensorHom_def]
    simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [hl₂, associator_naturality_middle_assoc, associator_naturality_left_assoc,
      whisker_exchange_assoc, whisker_exchange_assoc]
  · rw [inducedLeftB, braiding_naturality_right_assoc, ← comp_whiskerRight_assoc,
      IsMonHom.one_hom, hl₁, braiding_tensorUnit_right]
    simp
  · rw [inducedLeftB] at h ⊢
    simp only [comp_whiskerRight, Category.assoc]
    rw [h, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      braiding_naturality_right_assoc, braiding_tensor_right_hom, ← comp_whiskerRight_assoc,
      IsMonHom.mul_hom, tensorHom_def']
    simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [hl₂, associator_naturality_left_assoc, ← associator_inv_naturality_middle_assoc,
      Iso.inv_hom_id_assoc, ← whisker_exchange_assoc]
  · simp only [inducedLeftA, comp_whiskerRight, Category.assoc]
    rw [h, associator_naturality_left_assoc, ← whisker_exchange_assoc]

/-- A right module is a bimodule over the two algebras with the induced actions. -/
theorem exists_rightModule_bimodule (r : X ⊗ F ⟶ X) (hr₁ : X ◁ η[F] ≫ r = (ρ_ X).hom)
    (hr₂ : X ◁ μ[F] ≫ r = (α_ X F F).inv ≫ r ▷ F ≫ r) (a : A ⟶ F) (b : B ⟶ F) [IsMonHom a]
    [IsMonHom b] (ha : (β_ A F).hom ≫ F ◁ a ≫ μ[F] = a ▷ F ≫ μ[F]) :
    ∃ Q : BimoduleStructure A B X,
      Q.actLeft = inducedRightA r a ∧ Q.actRight = inducedRightB r b := by
  have h := (inducedRightA_compat r hr₂ a ha).1
  refine ⟨⟨inducedRightA r a, inducedRightB r b, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rw [inducedRightA, braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      IsMonHom.one_hom, hr₁, braiding_tensorUnit_left]
    simp
  · rw [inducedRightA] at h ⊢
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [h, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      braiding_naturality_left_assoc, braiding_tensor_left_hom,
      ← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.mul_hom, tensorHom_def]
    simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [hr₂, associator_inv_naturality_right_assoc, ← associator_naturality_middle_assoc,
      Iso.hom_inv_id_assoc, whisker_exchange_assoc]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.one_hom, hr₁]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.mul_hom, tensorHom_def']
    simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [hr₂, associator_inv_naturality_middle_assoc, associator_inv_naturality_right_assoc,
      ← whisker_exchange_assoc, ← whisker_exchange_assoc]
  · simp only [inducedRightB, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [h, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      Iso.hom_inv_id_assoc]

end DefectTQFT
