/-
Natural transformations determined at a generating object.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Extension of natural transformations from one object

An object `G` splits a preadditive category when the identity of every object is a finite sum of
composites through `G`. A natural transformation of additive functors is then determined by its
component at `G`, and every morphism there that is natural for the endomorphisms of `G` extends.

* `FieldTheoryResults.Spherical.Gadget.Splits`: the hypothesis on `G`.
* `FieldTheoryResults.Spherical.Gadget.Splits.natTrans_ext`: uniqueness.
* `FieldTheoryResults.Spherical.Gadget.Splits.exists_natTrans`: existence.
-/

namespace FieldTheoryResults.Spherical.Gadget

open CategoryTheory MonoidalCategory

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] {G : C}

/-- The identity of every object is a finite sum of composites through `G`. -/
def Splits (G : C) : Prop :=
  ∀ x : C, ∃ (ι : Type) (_ : Fintype ι) (p : ι → (x ⟶ G)) (q : ι → (G ⟶ x)),
    ∑ a, p a ≫ q a = 𝟙 x

namespace Splits

variable (hG : Splits G) {D : Type u'} [Category.{v'} D] [Preadditive D] {F H : C ⥤ D}
  [F.Additive]

include hG in
/-- Two morphisms out of the image of an object agree when they agree on all the images of
morphisms from `G`. -/
theorem hom_ext {x : C} {d : D} {a b : F.obj x ⟶ d}
    (h : ∀ q : G ⟶ x, F.map q ≫ a = F.map q ≫ b) : a = b := by
  obtain ⟨ι, _, p, q, hpq⟩ := hG x
  rw [← Category.id_comp a, ← Category.id_comp b, ← F.map_id, ← hpq, F.map_sum]
  simp only [Preadditive.sum_comp, F.map_comp, Category.assoc, h]

include hG in
/-- Two morphisms into the image of an object agree when they agree after all the images of
morphisms to `G`. -/
theorem hom_ext' {x : C} {d : D} {a b : d ⟶ F.obj x}
    (h : ∀ p : x ⟶ G, a ≫ F.map p = b ≫ F.map p) : a = b := by
  obtain ⟨ι, _, p, q, hpq⟩ := hG x
  rw [← Category.comp_id a, ← Category.comp_id b, ← F.map_id, ← hpq, F.map_sum]
  simp only [Preadditive.comp_sum, F.map_comp, ← Category.assoc, h]

include hG in
/-- Natural transformations out of an additive functor agree when their components at `G` do. -/
theorem natTrans_ext {τ σ : F ⟶ H} (h : τ.app G = σ.app G) : τ = σ := by
  ext x
  exact hG.hom_ext fun q => by rw [τ.naturality, σ.naturality, h]

variable [H.Additive]

include hG in
/-- A morphism at `G` that is natural for the endomorphisms of `G` extends to a natural
transformation. -/
theorem exists_natTrans (j : F.obj G ⟶ H.obj G)
    (hj : ∀ e : G ⟶ G, F.map e ≫ j = j ≫ H.map e) : ∃ τ : F ⟶ H, τ.app G = j := by
  choose ι hι p q hpq using hG
  refine ⟨{ app := fun x => ∑ a, F.map (p x a) ≫ j ≫ H.map (q x a)
            naturality := fun x y g => ?_ }, ?_⟩
  · calc F.map g ≫ ∑ b, F.map (p y b) ≫ j ≫ H.map (q y b)
        = ∑ b, F.map (𝟙 x ≫ g ≫ p y b) ≫ j ≫ H.map (q y b) := by
          simp [Preadditive.comp_sum]
      _ = ∑ b, ∑ a, F.map (p x a) ≫ j ≫ H.map ((q x a ≫ g ≫ p y b) ≫ q y b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← hpq x, Preadditive.sum_comp, F.map_sum, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Category.assoc, F.map_comp, Category.assoc, reassoc_of% (hj (q x a ≫ g ≫ p y b)),
            ← H.map_comp]
      _ = (∑ a, F.map (p x a) ≫ j ≫ H.map (q x a)) ≫ H.map g := by
          rw [Finset.sum_comm]
          simp only [Preadditive.sum_comp, Category.assoc, ← Preadditive.comp_sum, ← H.map_sum,
            ← H.map_comp, hpq, Category.comp_id]
  · calc ∑ a, F.map (p G a) ≫ j ≫ H.map (q G a)
        = ∑ a, j ≫ H.map (p G a ≫ q G a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [reassoc_of% (hj (p G a)), H.map_comp]
      _ = j := by
          rw [← Preadditive.comp_sum, ← H.map_sum, hpq, H.map_id, Category.comp_id]

include hG in
/-- A natural transformation of additive functors is invertible when it is so at `G`. -/
theorem isIso_natTrans (τ : F ⟶ H) [IsIso (τ.app G)] : IsIso τ := by
  obtain ⟨σ, hσ⟩ := exists_natTrans (F := H) (H := F) hG (inv (τ.app G))
    fun e => by rw [IsIso.comp_inv_eq, Category.assoc, τ.naturality, IsIso.inv_hom_id_assoc]
  exact ⟨σ, hG.natTrans_ext (by simp [hσ]), hG.natTrans_ext (by simp [hσ])⟩

end Splits

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C] (hG : Splits G)

include hG in
/-- Tensoring with a splitting object on the left is faithful. -/
theorem Splits.eq_of_whiskerLeft {x y : C} {a b : x ⟶ y} (h : G ◁ a = G ◁ b) : a = b := by
  obtain ⟨ι, _, p, q, hpq⟩ := hG (𝟙_ C)
  have key : ∀ c : x ⟶ y, (λ_ x).hom ≫ c ≫ (λ_ y).inv = ∑ i, p i ▷ x ≫ G ◁ c ≫ q i ▷ y :=
    fun c => by
    calc (λ_ x).hom ≫ c ≫ (λ_ y).inv = (∑ i, p i ≫ q i) ▷ x ≫ 𝟙_ C ◁ c := by
          rw [hpq]; simp
      _ = _ := by
          rw [sum_whiskerRight, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [comp_whiskerRight, Category.assoc, ← whisker_exchange]
  have h' := key a
  rw [h, ← key b, cancel_epi, cancel_mono] at h'
  exact h'

end Monoidal

end FieldTheoryResults.Spherical.Gadget
