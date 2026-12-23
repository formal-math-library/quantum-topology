import Canon.AlgebraicTopology.CofibrationCategory.Stable
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Zero

open CategoryTheory Limits

namespace HomotopicalAlgebra

namespace FoldAddWidening

section Bot

/-- Abelian groups with no weak equivalences: the class of weak equivalences is empty. -/
local instance : CategoryWithWeakEquivalences AddCommGrpCat.{0} := ⟨⊥⟩

/-- With no weak equivalences on abelian groups, coproducts are products in `Ho(C)`: for all
`B, X, Z` the map `[B, X ∨ Z] → [B, X] × [B, Z]` is bijective. The localization functor is fully
faithful here, and in an additive category `φ ↦ ((Id + 0)φ, (0 + Id)φ)` is inverse to
`(a, b) ↦ inl a + inr b`. -/
theorem wedgeIsProduct_bot : HoCat.WedgeIsProduct AddCommGrpCat.{0} := by
  have hW : weakEquivalences AddCommGrpCat.{0} ≤ MorphismProperty.isomorphisms _ :=
    fun _ _ _ h ↦ (h : False).elim
  have : (𝟭 AddCommGrpCat.{0}).IsLocalization (weakEquivalences AddCommGrpCat.{0}) :=
    Functor.IsLocalization.for_id _ hW
  have hU := (Localization.uniq (𝟭 _) (weakEquivalences AddCommGrpCat.{0}).Q
    (weakEquivalences AddCommGrpCat.{0})).fullyFaithfulFunctor
  have hQ : (weakEquivalences AddCommGrpCat.{0}).Q.FullyFaithful :=
    Functor.FullyFaithful.ofIso (Functor.FullyFaithful.comp (Functor.FullyFaithful.id _) hU)
      (Localization.compUniqFunctor (𝟭 _) (weakEquivalences AddCommGrpCat.{0}).Q
        (weakEquivalences AddCommGrpCat.{0}))
  intro B X Z
  have hsplit : coprod.desc (𝟙 X) 0 ≫ coprod.inl + coprod.desc 0 (𝟙 Z) ≫ coprod.inr =
      𝟙 (X ⨿ Z) := by
    apply coprod.hom_ext
    · rw [Preadditive.comp_add, coprod.inl_desc_assoc, coprod.inl_desc_assoc, Category.id_comp,
        zero_comp, add_zero, Category.comp_id]
    · rw [Preadditive.comp_add, coprod.inr_desc_assoc, coprod.inr_desc_assoc, Category.id_comp,
        zero_comp, zero_add, Category.comp_id]
  have hexp (f : B ⟶ X ⨿ Z) : f = (f ≫ coprod.desc (𝟙 X) 0) ≫ coprod.inl +
      (f ≫ coprod.desc 0 (𝟙 Z)) ≫ coprod.inr := by
    conv_lhs => rw [← Category.comp_id f, ← hsplit]
    rw [Preadditive.comp_add, Category.assoc, Category.assoc]
  constructor
  · intro φ ψ h
    obtain ⟨f, rfl⟩ := hQ.map_surjective φ
    obtain ⟨g, rfl⟩ := hQ.map_surjective ψ
    simp only [Prod.mk.injEq, ← Functor.map_comp] at h
    rw [hexp f, hexp g, hQ.map_injective h.1, hQ.map_injective h.2]
  · rintro ⟨φ, ψ⟩
    obtain ⟨a, rfl⟩ := hQ.map_surjective φ
    obtain ⟨b, rfl⟩ := hQ.map_surjective ψ
    refine ⟨(weakEquivalences AddCommGrpCat.{0}).Q.map (a ≫ coprod.inl + b ≫ coprod.inr), ?_⟩
    simp only [← Functor.map_comp, Preadditive.add_comp, Category.assoc, coprod.inl_desc,
      coprod.inr_desc, Category.comp_id, comp_zero, add_zero, zero_add]

/-- With no weak equivalences on abelian groups, the fold-map sum of `γ(f)` and `γ(g)` is
`γ(f + g)`, the class of the sum of the homomorphisms. -/
theorem foldAdd_bot {X Z : AddCommGrpCat.{0}} (f g : X ⟶ Z) :
    HoCat.foldAdd wedgeIsProduct_bot ((weakEquivalences AddCommGrpCat.{0}).Q.map f)
      ((weakEquivalences AddCommGrpCat.{0}).Q.map g) =
      (weakEquivalences AddCommGrpCat.{0}).Q.map (f + g) := by
  have h : HoCat.cotuple wedgeIsProduct_bot ((weakEquivalences AddCommGrpCat.{0}).Q.map f)
      ((weakEquivalences AddCommGrpCat.{0}).Q.map g) =
      (weakEquivalences AddCommGrpCat.{0}).Q.map (f ≫ coprod.inl + g ≫ coprod.inr) := by
    refine (Equiv.ofBijective _ (wedgeIsProduct_bot X Z Z)).symm_apply_eq.mpr ?_
    simp only [Equiv.ofBijective_apply, ← Functor.map_comp, Preadditive.add_comp,
      Category.assoc, coprod.inl_desc, coprod.inr_desc, Category.comp_id, comp_zero, add_zero,
      zero_add]
  rw [HoCat.foldAdd, h, ← Functor.map_comp, Preadditive.add_comp, Category.assoc,
    Category.assoc, coprod.inl_desc, coprod.inr_desc, Category.comp_id, Category.comp_id]

/-- With no weak equivalences, abelian groups form a cofibration category for no class of
cofibrations: the weak equivalences of a cofibration category contain the identities. -/
theorem not_cofibrationCategory_bot [CategoryWithCofibrations AddCommGrpCat.{0}] :
    ¬ CofibrationCategory AddCommGrpCat.{0} := fun h ↦
  (h.isMultiplicative_weakEquivalences.id_mem (AddCommGrpCat.of ℤ) : False)

end Bot

end FoldAddWidening

end HomotopicalAlgebra
