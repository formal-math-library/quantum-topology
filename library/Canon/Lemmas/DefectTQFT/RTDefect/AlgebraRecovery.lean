import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# An algebra is recovered from its tensor product with an invisible algebra

Let `G` be a monoidal functor and `A` an algebra of the target such that composition with the
unit of `A` identifies the morphisms `X ⟶ a` with the morphisms `G X ⟶ G a ⊗ A`, as for
`X ↦ 1 ⊠ X` and the label of the invisible wall.  Then morphisms, and isomorphisms, of algebras
`G a ⊗ A ⟶ G a' ⊗ A` come from those of `a` and `a'`: the ribbonised wall determines its algebra.

* `DefectTQFT.exists_isMonHom_of_isMonHom`.
* `DefectTQFT.exists_iso_of_iso`.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory MonObj
open scoped CategoryTheory.Obj

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P : Type u'} [Category.{v'} P]
  [MonoidalCategory P] [BraidedCategory P] (G : C ⥤ P) [G.Monoidal] (A : P) [MonObj A]

/-- The inclusion `G a ⟶ G a ⊗ A` by the unit of `A`. -/
def unitInclusion (a : C) : G.obj a ⟶ G.obj a ⊗ A := (ρ_ (G.obj a)).inv ≫ G.obj a ◁ η[A]

/-- The inclusion by the unit is a morphism of algebras. -/
theorem isMonHom_unitInclusion (a : C) [MonObj a] : IsMonHom (unitInclusion G A a) := by
  have : IsMonHom η[A] := ⟨by simp, by simp [MonObj.one_mul, tensorHom_def']⟩
  have h : IsMonHom (𝟙 (G.obj a) ⊗ₘ η[A]) := inferInstance
  rw [id_tensorHom] at h
  exact instIsMonHomComp _ _

variable {G A}

/-- A morphism of algebras `G a ⊗ A ⟶ G a' ⊗ A` restricts to a morphism of algebras
`a ⟶ a'`. -/
theorem exists_isMonHom_of_isMonHom
    (hG : ∀ X a : C, Function.Bijective fun f : X ⟶ a => G.map f ≫ unitInclusion G A a)
    {a a' : C} [MonObj a] [MonObj a'] (φ : G.obj a ⊗ A ⟶ G.obj a' ⊗ A) [IsMonHom φ] :
    ∃ f : a ⟶ a', IsMonHom f ∧
      G.map f ≫ unitInclusion G A a' = unitInclusion G A a ≫ φ := by
  obtain ⟨f, hf⟩ := (hG a a').2 (unitInclusion G A a ≫ φ)
  dsimp only at hf
  have := isMonHom_unitInclusion G A a
  have := isMonHom_unitInclusion G A a'
  refine ⟨f, ⟨(hG _ _).1 ?_, (hG _ _).1 ?_⟩, hf⟩
  · dsimp only
    rw [G.map_comp, Category.assoc, hf,
      ← cancel_epi (Functor.LaxMonoidal.ε G)]
    simp only [← Category.assoc, ← Functor.obj.η_def]
    rw [IsMonHom.one_hom, IsMonHom.one_hom, IsMonHom.one_hom]
  · dsimp only
    rw [G.map_comp, Category.assoc, hf, G.map_comp, ← cancel_epi (Functor.LaxMonoidal.μ G a a)]
    simp only [← Category.assoc, ← Functor.obj.μ_def]
    rw [← Functor.LaxMonoidal.μ_natural, Category.assoc (G.map f ⊗ₘ G.map f),
      ← Functor.obj.μ_def, Category.assoc, Category.assoc, IsMonHom.mul_hom, IsMonHom.mul_hom,
      tensorHom_comp_tensorHom_assoc, hf]

/-- An isomorphism of algebras `G a ⊗ A ≅ G a' ⊗ A` comes from one of `a` and `a'`. -/
theorem exists_iso_of_iso
    (hG : ∀ X a : C, Function.Bijective fun f : X ⟶ a => G.map f ≫ unitInclusion G A a)
    {a a' : C} [MonObj a] [MonObj a'] (φ : G.obj a ⊗ A ≅ G.obj a' ⊗ A) [IsMonHom φ.hom] :
    ∃ e : a ≅ a', IsMonHom e.hom := by
  obtain ⟨f, hf, hf'⟩ := exists_isMonHom_of_isMonHom hG φ.hom
  have : IsMonHom φ.inv := inferInstance
  obtain ⟨g, -, hg'⟩ := exists_isMonHom_of_isMonHom hG φ.inv
  refine ⟨⟨f, g, (hG _ _).1 ?_, (hG _ _).1 ?_⟩, hf⟩
  · dsimp only
    rw [G.map_comp, Category.assoc, hg', reassoc_of% hf', Iso.hom_inv_id, Category.comp_id,
      G.map_id, Category.id_comp]
  · dsimp only
    rw [G.map_comp, Category.assoc, hf', reassoc_of% hg', Iso.inv_hom_id, Category.comp_id,
      G.map_id, Category.id_comp]

end DefectTQFT
