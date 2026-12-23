import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.Bimod.Splitting

/-!
# The underlying algebra of a special Frobenius algebra of bimodules

Let `A` be a special Frobenius algebra of a monoidal category `C`, with counit `ε` and
copairing `b = ∑ b' ⊗ b''`, and let `B'` be a special Frobenius algebra of the monoidal category
of `A`-`A`-bimodules, with counit `ε'` and copairing `b' = ∑ β' ⊗_A β''`. Then the underlying
algebra of `B'` is a special Frobenius algebra of `C` (transitivity of Frobenius extensions):
its counit is `ε' ≫ ε` and its copairing is `∑ β' b' ⊗ b'' β''`, the image of the copairing of
`B'` under the section `BimodCatB.splitting` of the projection onto the tensor product over `A`.

* `TensorCat.isSpecialFrobenius_underlyingMon`: the statement.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj Bimod BimodCatB

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Transitivity of special Frobenius algebras: if `A` is a special Frobenius algebra of `C`
and `B'` is a special Frobenius algebra of the category of `A`-`A`-bimodules, then the
underlying algebra of `B'` is a special Frobenius algebra of `C`. Its counit is the counit of
`B'` followed by the counit of `A`; its copairing is the copairing of `B'` followed by the
section `m ⊗_A n ↦ ∑ m b' ⊗ b'' n` of the projection onto the tensor product over `A`. -/
theorem isSpecialFrobenius_underlyingMon {A : Mon C} (hA : IsSpecialFrobenius A.X)
    (B' : Mon (BimodCatB A)) (hB' : IsSpecialFrobenius B'.X) :
    IsSpecialFrobenius (underlyingMon B').X := by
  obtain ⟨ε, b, ha, hb, hc, hd⟩ := hA
  obtain ⟨ε', b', ha', hb', hc', hd'⟩ := hB'
  -- the underlying morphisms of `ε'` and `b'`, the object of the unit bimodule written `A.X`
  obtain ⟨e, he⟩ : ∃ e : B'.X.X ⟶ A.X, e = ε'.hom := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : A.X ⟶ (B'.X ⊗ B'.X : BimodCatB A).X, β = b'.hom := ⟨_, rfl⟩
  have Ga : β ≫ (B'.X ◁ ε').hom ≫ (ρ_ B'.X).hom.hom = unitHom B' := by
    have h : b' ≫ B'.X ◁ ε' ≫ (ρ_ B'.X).hom = η[B'.X] := by
      rw [← Category.assoc, ha', Category.assoc, Iso.inv_hom_id, Category.comp_id]
    subst hβ
    exact congrArg Bimod.Hom.hom h
  have Gb : β ≫ (ε' ▷ B'.X).hom ≫ (λ_ B'.X).hom.hom = unitHom B' := by
    have h : b' ≫ ε' ▷ B'.X ≫ (λ_ B'.X).hom = η[B'.X] := by
      rw [← Category.assoc, hb', Category.assoc, Iso.inv_hom_id, Category.comp_id]
    subst hβ
    exact congrArg Bimod.Hom.hom h
  have Gd : β ≫ (μ[B'.X]).hom = unitHom B' := by
    subst hβ
    exact congrArg Bimod.Hom.hom hd'
  have Gc : (λ_ B'.X).inv.hom ≫ (b' ▷ B'.X).hom ≫ (α_ B'.X B'.X B'.X).hom.hom ≫
      (B'.X ◁ μ[B'.X]).hom = (ρ_ B'.X).inv.hom ≫ (B'.X ◁ b').hom ≫
        (α_ B'.X B'.X B'.X).inv.hom ≫ (μ[B'.X] ▷ B'.X).hom :=
    congrArg Bimod.Hom.hom hc'
  have H1 : πUnitLeft B'.X ≫ (b' ▷ B'.X).hom = β ▷ B'.X.X ≫ π (B'.X ⊗ B'.X) B'.X := by
    subst hβ
    exact π_whiskerRight b' B'.X
  have H2 : πUnitRight B'.X ≫ (B'.X ◁ b').hom = B'.X.X ◁ β ≫ π B'.X (B'.X ⊗ B'.X) := by
    subst hβ
    exact π_whiskerLeft B'.X b'
  -- the four equations, with the unit and the product of the underlying algebra spelled out
  have key : ∃ (εB : B'.X.X ⟶ 𝟙_ C) (bB : 𝟙_ C ⟶ B'.X.X ⊗ B'.X.X),
      bB ≫ B'.X.X ◁ εB = (η[A.X] ≫ unitHom B') ≫ (ρ_ B'.X.X).inv ∧
      bB ≫ εB ▷ B'.X.X = (η[A.X] ≫ unitHom B') ≫ (λ_ B'.X.X).inv ∧
      (λ_ B'.X.X).inv ≫ bB ▷ B'.X.X ≫ (α_ B'.X.X B'.X.X B'.X.X).hom ≫ B'.X.X ◁ mulHom B' =
        (ρ_ B'.X.X).inv ≫ B'.X.X ◁ bB ≫ (α_ B'.X.X B'.X.X B'.X.X).inv ≫
          mulHom B' ▷ B'.X.X ∧
      bB ≫ mulHom B' = η[A.X] ≫ unitHom B' := by
    refine ⟨e ≫ ε, η[A.X] ≫ β ≫ splitting b hc B'.X B'.X, ?_, ?_, ?_, ?_⟩
    · simp only [Category.assoc]
      rw [splitting_whiskerLeft_counit b hc ha B'.X ε' e he, reassoc_of% Ga]
    · simp only [Category.assoc]
      rw [splitting_whiskerRight_counit b hc hb ε' e he B'.X, reassoc_of% Gb]
    · have hL : (λ_ B'.X.X).inv ≫ (η[A.X] ≫ β ≫ splitting b hc B'.X B'.X) ▷ B'.X.X ≫
          (α_ B'.X.X B'.X.X B'.X.X).hom ≫ B'.X.X ◁ mulHom B' =
          ((λ_ B'.X).inv.hom ≫ (b' ▷ B'.X).hom ≫ (α_ B'.X B'.X B'.X).hom.hom ≫
            (B'.X ◁ μ[B'.X]).hom) ≫ splitting b hc B'.X B'.X := by
        rw [leftUnitor_inv_hom, mulHom_eq]
        simp only [Category.assoc]
        rw [reassoc_of% H1, ← splitting_whiskerLeft b hc B'.X μ[B'.X],
          π_associator_hom_splitting_assoc]
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      have hR : (ρ_ B'.X.X).inv ≫ B'.X.X ◁ (η[A.X] ≫ β ≫ splitting b hc B'.X B'.X) ≫
          (α_ B'.X.X B'.X.X B'.X.X).inv ≫ mulHom B' ▷ B'.X.X =
          ((ρ_ B'.X).inv.hom ≫ (B'.X ◁ b').hom ≫ (α_ B'.X B'.X B'.X).inv.hom ≫
            (μ[B'.X] ▷ B'.X).hom) ≫ splitting b hc B'.X B'.X := by
        rw [rightUnitor_inv_hom, mulHom_eq]
        simp only [Category.assoc]
        rw [reassoc_of% H2, ← splitting_whiskerRight b hc μ[B'.X] B'.X,
          π_associator_inv_splitting_assoc]
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      rw [hL, hR, Gc]
    · rw [mulHom_eq]
      simp only [Category.assoc]
      rw [splitting_π_assoc b hc hd, Gd]
  exact key

end TensorCat
