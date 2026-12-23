/-
A half-braiding from its components at the simple objects.
-/
import Canon.Lemmas.Center.Coend
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Half-braidings on a semisimple category

Let `S` be a split semisimple family of objects of a linear monoidal category: Hom-orthogonal with
scalar endomorphisms, and every object is a finite direct sum of members.  A half-braiding on `X` is
the same as isomorphisms `e i : X ⊗ S i ≅ S i ⊗ X` for which every morphism `S l ⟶ S i ⊗ S j` is
natural (Müger, Lemma 3.3): `CenterInduction.existsUnique_halfBraiding`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Semisimple

universe v u w w'

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {k : Type w'} [Semiring k] [Linear k C] [MonoidalLinear k C] {I : Type w} {S : I → C}

section Extension

variable {X : C} (D : ∀ U : C, Decomposition S U)

/-- The extension of morphisms `X ⊗ S i ⟶ S i ⊗ X` to all objects by chosen decompositions. -/
def extendFamily (e : ∀ i, X ⊗ S i ⟶ S i ⊗ X) (U : C) : X ⊗ U ⟶ U ⊗ X :=
  ∑ j, X ◁ (D U).π j ≫ e ((D U).idx j) ≫ (D U).ι j ▷ X

/-- The extension of morphisms `S i ⊗ X ⟶ X ⊗ S i` to all objects by chosen decompositions. -/
def extendFamilyInv (e : ∀ i, S i ⊗ X ⟶ X ⊗ S i) (U : C) : U ⊗ X ⟶ X ⊗ U :=
  ∑ j, (D U).π j ▷ X ≫ e ((D U).idx j) ≫ X ◁ (D U).ι j

variable (hS : IsSplitSemisimple k S)
include hS

theorem whiskerLeft_extendFamily (e : ∀ i, X ⊗ S i ⟶ S i ⊗ X) {U : C} (i : I) (g : S i ⟶ U) :
    X ◁ g ≫ extendFamily D e U = e i ≫ g ▷ X := by
  have key : ∀ l (h : S i ⟶ S l), X ◁ h ≫ e l = e i ≫ h ▷ X := fun l h => by
    by_cases hl : i = l
    · subst hl
      obtain ⟨c, rfl⟩ := hS.scalar i h
      simp
    · rw [hS.orth.eq_zero hl h]
      simp
  rw [extendFamily, Preadditive.comp_sum]
  calc
    _ = ∑ j, e i ≫ (g ≫ (D U).π j ≫ (D U).ι j) ▷ X := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc, key, Category.assoc,
        ← comp_whiskerRight, Category.assoc]
    _ = _ := by
      rw [← Preadditive.comp_sum, ← sum_whiskerRight, ← Preadditive.comp_sum, (D U).total,
        Category.comp_id]

theorem whiskerRight_extendFamilyInv (e : ∀ i, S i ⊗ X ⟶ X ⊗ S i) {U : C} (i : I) (g : S i ⟶ U) :
    g ▷ X ≫ extendFamilyInv D e U = e i ≫ X ◁ g := by
  have key : ∀ l (h : S i ⟶ S l), h ▷ X ≫ e l = e i ≫ X ◁ h := fun l h => by
    by_cases hl : i = l
    · subst hl
      obtain ⟨c, rfl⟩ := hS.scalar i h
      simp
    · rw [hS.orth.eq_zero hl h]
      simp
  rw [extendFamilyInv, Preadditive.comp_sum]
  calc
    _ = ∑ j, e i ≫ X ◁ (g ≫ (D U).π j ≫ (D U).ι j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← comp_whiskerRight_assoc, ← Category.assoc, key, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
      rw [← Preadditive.comp_sum, ← whiskerLeft_sum, ← Preadditive.comp_sum, (D U).total,
        Category.comp_id]

end Extension

/-- A half-braiding on `X` is given by isomorphisms `e i : X ⊗ S i ≅ S i ⊗ X` at the members of a
split semisimple family for which all morphisms `S l ⟶ S i ⊗ S j` are natural. -/
theorem existsUnique_halfBraiding (hS : IsSplitSemisimple k S) {X : C}
    (e : ∀ i, X ⊗ S i ≅ S i ⊗ X)
    (he : ∀ i j l (t : S l ⟶ S i ⊗ S j), X ◁ t ≫ (α_ _ _ _).inv ≫ (e i).hom ▷ S j ≫
      (α_ _ _ _).hom ≫ S i ◁ (e j).hom ≫ (α_ _ _ _).inv = (e l).hom ≫ t ▷ X) :
    ∃! b : HalfBraiding X, ∀ i, b.β (S i) = e i := by
  let D : ∀ U : C, Decomposition S U := fun U => (hS.decomp U).some
  let φ := extendFamily D fun i => (e i).hom
  let ψ := extendFamilyInv D fun i => (e i).inv
  have hφ {U : C} (i : I) (g : S i ⟶ U) : X ◁ g ≫ φ U = (e i).hom ≫ g ▷ X :=
    whiskerLeft_extendFamily D hS _ i g
  have hψ {U : C} (i : I) (g : S i ⟶ U) : g ▷ X ≫ ψ U = (e i).inv ≫ X ◁ g :=
    whiskerRight_extendFamilyInv D hS _ i g
  have ext {U V : C} {f f' : X ⊗ U ⟶ V}
      (h : ∀ i (g : S i ⟶ U), X ◁ g ≫ f = X ◁ g ≫ f') : f = f' := by
    have key (f : X ⊗ U ⟶ V) : f = ∑ j, X ◁ (D U).π j ≫ X ◁ (D U).ι j ≫ f := by
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← Preadditive.sum_comp,
        ← whiskerLeft_sum, (D U).total, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [key f, key f']
    exact Finset.sum_congr rfl fun j _ => by rw [h]
  have ext' {U V : C} {f f' : U ⊗ X ⟶ V}
      (h : ∀ i (g : S i ⟶ U), g ▷ X ≫ f = g ▷ X ≫ f') : f = f' := by
    have key (f : U ⊗ X ⟶ V) : f = ∑ j, (D U).π j ▷ X ≫ (D U).ι j ▷ X ≫ f := by
      simp only [← comp_whiskerRight_assoc, ← Preadditive.sum_comp, ← sum_whiskerRight,
        (D U).total, id_whiskerRight, Category.id_comp]
    rw [key f, key f']
    exact Finset.sum_congr rfl fun j _ => by rw [h]
  have hR {U W : C} (a b : I) (f : S a ⟶ U) (h : S b ⟶ W) :
      X ◁ (f ⊗ₘ h) ≫ (α_ _ _ _).inv ≫ φ U ▷ W ≫ (α_ _ _ _).hom ≫ U ◁ φ W ≫ (α_ _ _ _).inv =
        ((α_ _ _ _).inv ≫ (e a).hom ▷ S b ≫ (α_ _ _ _).hom ≫ S a ◁ (e b).hom ≫
          (α_ _ _ _).inv) ≫ (f ⊗ₘ h) ▷ X := by
    calc
      _ = 𝟙 _ ⊗≫ (X ◁ f) ▷ S b ⊗≫ ((X ⊗ U) ◁ h ≫ φ U ▷ W) ⊗≫ U ◁ φ W ⊗≫ 𝟙 _ := by
        rw [tensorHom_def]
        monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ f ≫ φ U) ▷ S b ⊗≫ U ◁ (X ◁ h ≫ φ W) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ (e a).hom ▷ S b ⊗≫ (f ▷ (X ⊗ S b) ≫ U ◁ (e b).hom) ⊗≫ U ◁ h ▷ X ⊗≫ 𝟙 _ := by
        rw [hφ, hφ]
        monoidal
      _ = _ := by
        rw [← whisker_exchange, tensorHom_def]
        monoidal
  refine ⟨⟨fun U => ⟨φ U, ψ U, ext fun i g => ?_, ext' fun i g => ?_⟩, fun U W => ext fun i g => ?_,
    fun f => ext fun i g => ?_⟩, fun i => Iso.ext ?_, fun b hb => ?_⟩
  · rw [← Category.assoc, hφ, Category.assoc, hψ, Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [← Category.assoc, hψ, Category.assoc, hφ, Iso.inv_hom_id_assoc, Category.comp_id]
  · have hg : g = ∑ a, ∑ b, (g ≫ ((D U).π a ⊗ₘ (D W).π b)) ≫ ((D U).ι a ⊗ₘ (D W).ι b) := by
      simp only [Category.assoc, tensorHom_comp_tensorHom, ← Preadditive.comp_sum, ← tensor_sum,
        ← sum_tensor, (D U).total, (D W).total, id_tensorHom_id, Category.comp_id]
    rw [hφ]
    nth_rw 1 2 [hg]
    simp only [whiskerLeft_sum, sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    generalize g ≫ ((D U).π a ⊗ₘ (D W).π b) = t
    rw [comp_whiskerRight, ← Category.assoc, ← he, MonoidalCategory.whiskerLeft_comp,
      Category.assoc (X ◁ t) (X ◁ _), hR, Category.assoc]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, hφ, ← Category.assoc, hφ, comp_whiskerRight,
      Category.assoc]
  · simpa using hφ i (𝟙 (S i))
  · obtain ⟨β, _, hβ⟩ := b
    congr 1
    exact funext fun U => Iso.ext (ext fun i g => (hβ g).trans
      ((congrArg (·.hom ≫ g ▷ X) (hb i)).trans (hφ i g).symm))

end CenterInduction
