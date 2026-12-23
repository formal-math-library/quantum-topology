/-
Products of copies of one cup.
-/
import Canon.Lemmas.BraidRep.Generator
import Canon.Lemmas.CategoryTheory.BoundaryForm

/-!
# Products of copies of one cup or cap

A bracketed product of copies of one cup `o : 𝟙 ⟶ P` is its power followed by a rebracketing,
and dually for a cap; a power of the cap followed by one of the cup is the power of their
composite.

* `CategoryTheory.cupPow`, `CategoryTheory.capPow`: the powers.
* `CategoryTheory.IsCups.exists_eq_cupPow`, `CategoryTheory.IsCaps.exists_eq_capPow`.
-/

open CategoryTheory MonoidalCategory BraidRep

universe v u

namespace CategoryTheory

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The product of `a` copies of a cup. -/
def cupPow {P : D} (o : 𝟙_ D ⟶ P) : ∀ a : ℕ, 𝟙_ D ⟶ tensorPow P a
  | 0 => 𝟙 _
  | a + 1 => (λ_ (𝟙_ D)).inv ≫ (o ⊗ₘ cupPow o a)

/-- The product of `a` copies of a cap. -/
def capPow {P : D} (i : P ⟶ 𝟙_ D) : ∀ a : ℕ, tensorPow P a ⟶ 𝟙_ D
  | 0 => 𝟙 _
  | a + 1 => (i ⊗ₘ capPow i a) ≫ (λ_ (𝟙_ D)).hom

/-- Juxtaposed powers of a cup. -/
theorem cupPow_tensor {P : D} (o : 𝟙_ D ⟶ P) (b : ℕ) : ∀ a : ℕ,
    (λ_ (𝟙_ D)).inv ≫ (cupPow o a ⊗ₘ cupPow o b) ≫ (tensorPowMul P a b).hom =
      cupPow o (b + a)
  | 0 => by
    change (λ_ (𝟙_ D)).inv ≫ (𝟙 _ ⊗ₘ cupPow o b) ≫ (λ_ (tensorPow P b)).hom = cupPow o b
    rw [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  | a + 1 => by
    change (λ_ (𝟙_ D)).inv ≫ (((λ_ (𝟙_ D)).inv ≫ (o ⊗ₘ cupPow o a)) ⊗ₘ cupPow o b) ≫
      ((α_ P (tensorPow P a) (tensorPow P b)).hom ≫ P ◁ (tensorPowMul P a b).hom) =
      (λ_ (𝟙_ D)).inv ≫ (o ⊗ₘ cupPow o (b + a))
    rw [← cupPow_tensor o b a]
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, tensor_whiskerLeft,
      Iso.inv_hom_id_assoc, associator_naturality_middle_assoc]
    monoidal

/-- Juxtaposed powers of a cap. -/
theorem capPow_tensor {P : D} (i : P ⟶ 𝟙_ D) (b : ℕ) : ∀ a : ℕ,
    (capPow i a ⊗ₘ capPow i b) ≫ (λ_ (𝟙_ D)).hom =
      (tensorPowMul P a b).hom ≫ capPow i (b + a)
  | 0 => by
    change (𝟙 _ ⊗ₘ capPow i b) ≫ (λ_ (𝟙_ D)).hom = (λ_ (tensorPow P b)).hom ≫ capPow i b
    rw [id_tensorHom, leftUnitor_naturality]
  | a + 1 => by
    change (((i ⊗ₘ capPow i a) ≫ (λ_ (𝟙_ D)).hom) ⊗ₘ capPow i b) ≫ (λ_ (𝟙_ D)).hom =
      ((α_ P (tensorPow P a) (tensorPow P b)).hom ≫ P ◁ (tensorPowMul P a b).hom) ≫
        (i ⊗ₘ capPow i (b + a)) ≫ (λ_ (𝟙_ D)).hom
    rw [MonoidalCategory.tensorHom_def' i (capPow i (b + a)), Category.assoc, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← capPow_tensor i b a]
    simp only [MonoidalCategory.tensorHom_def', comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal

variable [BraidedCategory D] {W : MorphismProperty D}

/-- A product of copies of a cup is a power followed by a member of the class. -/
theorem IsCups.exists_eq_cupPow (hW : IsOpenClass W) {P : D} (o : 𝟙_ D ⟶ P)
    {O : ∀ {Q : D}, (𝟙_ D ⟶ Q) → Prop}
    (hO : ∀ {Q : D} {o' : 𝟙_ D ⟶ Q}, O o' →
      ∃ e : P ⟶ Q, W e ∧ o' = o ≫ e)
    {Q : D} {o' : 𝟙_ D ⟶ Q} (h : IsCups O o') :
    ∃ (a : ℕ) (e : tensorPow P a ⟶ Q), W e ∧ o' = cupPow o a ≫ e := by
  induction h with
  | id => exact ⟨0, 𝟙 _, hW.id _, (Category.comp_id _).symm⟩
  | of h =>
    obtain ⟨e, he, rfl⟩ := hO h
    refine ⟨1, (ρ_ P).hom ≫ e, hW.comp (hW.rightUnitor P).1 he, ?_⟩
    change _ = ((λ_ (𝟙_ D)).inv ≫ (o ⊗ₘ 𝟙 _)) ≫ (ρ_ P).hom ≫ e
    rw [tensorHom_id, Category.assoc, rightUnitor_naturality_assoc]
    monoidal
  | tensor _ _ iha ihb =>
    obtain ⟨a, e, he, rfl⟩ := iha
    obtain ⟨b, e', he', rfl⟩ := ihb
    refine ⟨b + a, (tensorPowMul P a b).inv ≫ (e ⊗ₘ e'),
      hW.comp ?_ (by rw [MonoidalCategory.tensorHom_def];
                     exact hW.comp (hW.whiskerRight he _) (hW.whiskerLeft _ he')), ?_⟩
    · clear! e e' o
      induction a with
      | zero => exact (hW.leftUnitor _).2
      | succ a ih => exact hW.comp (hW.whiskerLeft _ ih) (hW.associator _ _ _).2
    · rw [← cupPow_tensor o b a]
      simp

/-- A product of copies of a cap is a member of the class followed by a power. -/
theorem IsCaps.exists_eq_capPow (hW : IsOpenClass W) {P : D} (i : P ⟶ 𝟙_ D)
    {I : ∀ {Q : D}, (Q ⟶ 𝟙_ D) → Prop}
    (hI : ∀ {Q : D} {i' : Q ⟶ 𝟙_ D}, I i' →
      ∃ e : Q ⟶ P, W e ∧ i' = e ≫ i)
    {Q : D} {i' : Q ⟶ 𝟙_ D} (h : IsCaps I i') :
    ∃ (a : ℕ) (e : Q ⟶ tensorPow P a), W e ∧ i' = e ≫ capPow i a := by
  induction h with
  | id => exact ⟨0, 𝟙 _, hW.id _, (Category.id_comp _).symm⟩
  | of h =>
    obtain ⟨e, he, rfl⟩ := hI h
    refine ⟨1, e ≫ (ρ_ P).inv, hW.comp he (hW.rightUnitor P).2, ?_⟩
    change _ = (e ≫ (ρ_ P).inv) ≫ (i ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ D)).hom
    rw [tensorHom_id, Category.assoc, ← rightUnitor_inv_naturality_assoc]
    monoidal
  | tensor _ _ iha ihb =>
    obtain ⟨a, e, he, rfl⟩ := iha
    obtain ⟨b, e', he', rfl⟩ := ihb
    refine ⟨b + a, (e ⊗ₘ e') ≫ (tensorPowMul P a b).hom,
      hW.comp (by rw [MonoidalCategory.tensorHom_def];
                  exact hW.comp (hW.whiskerRight he _) (hW.whiskerLeft _ he')) ?_, ?_⟩
    · clear! e e' i
      induction a with
      | zero => exact (hW.leftUnitor _).1
      | succ a ih => exact hW.comp (hW.associator _ _ _).1 (hW.whiskerLeft _ ih)
    · rw [Category.assoc, ← capPow_tensor i b a, tensorHom_comp_tensorHom_assoc]

end CategoryTheory
