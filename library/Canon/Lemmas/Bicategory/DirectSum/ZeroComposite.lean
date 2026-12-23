/-
Zero composites of the inclusions and projections of a direct sum of objects of a bicategory.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Zero composites in a direct sum of objects

Let `ι₁`, `ι₂` be 1-morphisms into an object `P` of a bicategory with preadditive categories of
1-morphisms, and `π₁`, `π₂` 1-morphisms out of `P`, with `ι₁ ≫ π₁` and `ι₂ ≫ π₂` isomorphic to
identities.  If the identity 1-morphism of `P` is the point of a binary bicone on `π₁ ≫ ι₁` and
`π₂ ≫ ι₂`, then the mixed composites `ι₁ ≫ π₂` and `ι₂ ≫ π₁` are zero 1-morphisms.  No
additivity of the composition of 1-morphisms is used: the two idempotent 2-endomorphisms of the
identity of `P` cut out by the bicone are orthogonal, and composing them horizontally is
composing them vertically.

## Main results

* `CategoryTheory.Bicategory.isZero_comp_of_retract_id`: if `f` and `g` are retracts of the
  identity 1-morphism of an object and the composite `f ⟶ 𝟙 ⟶ g` is zero, then `f ≫ g` is a
  zero 1-morphism.
* `CategoryTheory.Bicategory.faithful_postcomp_of_iso`,
  `CategoryTheory.Bicategory.faithful_precomp_of_iso`: composition with a 1-morphism that has a
  one-sided inverse up to isomorphism is a faithful functor.
* `CategoryTheory.Bicategory.isZero_inclusion_comp_projection`,
  `CategoryTheory.Bicategory.isZero_inclusion_comp_projection'`: the mixed composites are zero.
-/

namespace CategoryTheory.Bicategory

open Limits

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- If two 1-endomorphisms `f` and `g` of an object are retracts of its identity 1-morphism, by
`j : f ⟶ 𝟙` with retraction `q` and `j' : g ⟶ 𝟙` with retraction `q'`, and the composite
`j ≫ q' : f ⟶ g` is zero, then `f ≫ g` is a zero 1-morphism. -/
theorem isZero_comp_of_retract_id {a : B} {f g : a ⟶ a} (j : f ⟶ 𝟙 a) (q : 𝟙 a ⟶ f)
    (j' : g ⟶ 𝟙 a) (q' : 𝟙 a ⟶ g) (hf : j ≫ q = 𝟙 f) (hg : j' ≫ q' = 𝟙 g) (h : j ≫ q' = 0) :
    IsZero (f ≫ g) := by
  rw [IsZero.iff_id_eq_zero]
  have h1 : 𝟙 (f ≫ g) = f ◁ j' ≫ f ◁ q' := by rw [← whiskerLeft_comp, hg, whiskerLeft_id]
  have h2 : 𝟙 (f ≫ g) = j ▷ g ≫ q ▷ g := by rw [← comp_whiskerRight, hf, id_whiskerRight]
  have key : f ◁ q' ≫ j ▷ g = 0 := by
    rw [whisker_exchange, whiskerRight_id, id_whiskerLeft]
    simp only [Category.assoc]
    rw [unitors_equal, Iso.inv_hom_id_assoc, reassoc_of% h, zero_comp, comp_zero]
  calc 𝟙 (f ≫ g) = 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) := (Category.id_comp _).symm
    _ = (f ◁ j' ≫ f ◁ q') ≫ j ▷ g ≫ q ▷ g := by rw [← h1, ← h2]
    _ = 0 := by rw [Category.assoc, reassoc_of% key, zero_comp, comp_zero]

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- Composition after a 1-morphism `f` with `f ≫ g` isomorphic to an identity is a faithful
functor on 1-morphisms into the source of `f`. -/
theorem faithful_postcomp_of_iso {b c : B} {f : b ⟶ c} {g : c ⟶ b} (e : f ≫ g ≅ 𝟙 b) (a : B) :
    (postcomp a f).Faithful :=
  Functor.Faithful.of_comp_iso (G := postcomp a g)
    (associatorNatIsoLeft a f g ≪≫ (postcomposing a b b).mapIso e ≪≫ rightUnitorNatIso a b)

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- Composition before a 1-morphism `g` with `f ≫ g` isomorphic to an identity is a faithful
functor on 1-morphisms out of the target of `g`. -/
theorem faithful_precomp_of_iso {a b : B} {f : a ⟶ b} {g : b ⟶ a} (e : f ≫ g ≅ 𝟙 a) (c : B) :
    (precomp c g).Faithful :=
  Functor.Faithful.of_comp_iso (G := precomp c f)
    ((associatorNatIsoRight f g c).symm ≪≫ (precomposing a a c).mapIso e ≪≫
      leftUnitorNatIso a c)

variable {X₁ X₂ P : B} {ι₁ : X₁ ⟶ P} {π₁ : P ⟶ X₁} {ι₂ : X₂ ⟶ P} {π₂ : P ⟶ X₂}

/-- If `ι₁ ≫ π₁` and `ι₂ ≫ π₂` are isomorphic to identities and the identity 1-morphism of `P`
is the point of a binary bicone on `π₁ ≫ ι₁` and `π₂ ≫ ι₂`, then `ι₁ ≫ π₂` is a zero
1-morphism. -/
theorem isZero_inclusion_comp_projection (e₁ : ι₁ ≫ π₁ ≅ 𝟙 X₁) (e₂ : ι₂ ≫ π₂ ≅ 𝟙 X₂)
    (c : BinaryBicone (π₁ ≫ ι₁) (π₂ ≫ ι₂)) (e : c.pt ≅ 𝟙 P) : IsZero (ι₁ ≫ π₂) := by
  have hW : IsZero ((π₁ ≫ ι₁) ≫ (π₂ ≫ ι₂)) :=
    isZero_comp_of_retract_id (c.inl ≫ e.hom) (e.inv ≫ c.fst) (c.inr ≫ e.hom) (e.inv ≫ c.snd)
      (by simp) (by simp) (by simp)
  have := faithful_postcomp_of_iso e₂ X₁
  have := faithful_precomp_of_iso e₁ P
  rw [IsZero.iff_id_eq_zero]
  apply (postcomp X₁ ι₂).map_injective
  apply (precomp P π₁).map_injective
  exact (hW.of_iso (whiskerLeftIso π₁ (α_ ι₁ π₂ ι₂) ≪≫
    (α_ π₁ ι₁ (π₂ ≫ ι₂)).symm)).eq_of_src _ _

/-- If `ι₁ ≫ π₁` and `ι₂ ≫ π₂` are isomorphic to identities and the identity 1-morphism of `P`
is the point of a binary bicone on `π₁ ≫ ι₁` and `π₂ ≫ ι₂`, then `ι₂ ≫ π₁` is a zero
1-morphism. -/
theorem isZero_inclusion_comp_projection' (e₁ : ι₁ ≫ π₁ ≅ 𝟙 X₁) (e₂ : ι₂ ≫ π₂ ≅ 𝟙 X₂)
    (c : BinaryBicone (π₁ ≫ ι₁) (π₂ ≫ ι₂)) (e : c.pt ≅ 𝟙 P) : IsZero (ι₂ ≫ π₁) := by
  have hW : IsZero ((π₂ ≫ ι₂) ≫ (π₁ ≫ ι₁)) :=
    isZero_comp_of_retract_id (c.inr ≫ e.hom) (e.inv ≫ c.snd) (c.inl ≫ e.hom) (e.inv ≫ c.fst)
      (by simp) (by simp) (by simp)
  have := faithful_postcomp_of_iso e₁ X₂
  have := faithful_precomp_of_iso e₂ P
  rw [IsZero.iff_id_eq_zero]
  apply (postcomp X₂ ι₁).map_injective
  apply (precomp P π₂).map_injective
  exact (hW.of_iso (whiskerLeftIso π₂ (α_ ι₂ π₁ ι₁) ≪≫
    (α_ π₂ ι₂ (π₁ ≫ ι₁)).symm)).eq_of_src _ _

end CategoryTheory.Bicategory
