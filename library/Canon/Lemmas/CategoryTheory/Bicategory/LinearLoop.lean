/-
The two loops of a 1-morphism with a two-sided adjoint, in a bicategory with linear categories
of 1-morphisms.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Mathlib.Algebra.Field.Defs
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The loops of a 1-morphism whose endomorphisms are scalars

In a bicategory whose categories of 1-morphisms are linear over a field `k`, with whiskering
on both sides compatible with the scalars, let `f` be a 1-morphism all of whose endomorphisms
are scalar multiples of the identity.  For a right adjoint `g` of `f`, a right adjoint `h` of
`g` and an isomorphism `i : f ≅ h`, the loops are `η_f ≫ i ▷ g ≫ ε_g`, an endomorphism of the
identity of the source, and `η_g ≫ g ◁ i⁻¹ ≫ ε_f`, an endomorphism of the identity of the
target.  A second choice, for a 1-morphism isomorphic to `f`, multiplies the first loop by a
scalar and divides the second loop by the same scalar.

## Main results

* `CategoryTheory.Bicategory.exists_smul_loops`: the loops of two choices differ by one scalar.
* `CategoryTheory.Bicategory.exists_smul_loops_id`: for an identity 1-morphism, the loops of any
  choice are `c • 𝟙` and a 2-morphism `N` with `c • N = 𝟙`.
-/

namespace CategoryTheory.Bicategory

universe w v u u₁

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]
variable {k : Type u₁} [Field k] [∀ a b : C, Linear k (a ⟶ b)]
variable {A B : C} {f f' : A ⟶ B} {g g' : B ⟶ A} {h h' : A ⟶ B}

/-- Two choices of a right adjoint, a right adjoint of it and an isomorphism, for two isomorphic
1-morphisms `f` and `f'`, where every endomorphism of `f` is a scalar multiple of the identity:
some scalar `c` carries the loop of the first choice on the source to that of the second, and
the loop of the second choice on the target to that of the first. -/
theorem exists_smul_loops
    (hl : ∀ {a b c : C} (p : a ⟶ b) {q r : b ⟶ c} (t : k) (η : q ⟶ r), p ◁ (t • η) = t • p ◁ η)
    (hr : ∀ {a b c : C} {p q : a ⟶ b} (t : k) (η : p ⟶ q) (r : b ⟶ c), (t • η) ▷ r = t • η ▷ r)
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h) (i : f ≅ h) (adj₁' : f' ⊣ g') (adj₂' : g' ⊣ h') (i' : f' ≅ h')
    (e : f ≅ f') (hf : ∀ φ : f ⟶ f, ∃ c : k, φ = c • 𝟙 f) :
    ∃ c : k,
      adj₁'.unit ≫ i'.hom ▷ g' ≫ adj₂'.counit = c • (adj₁.unit ≫ i.hom ▷ g ≫ adj₂.counit) ∧
      adj₂.unit ≫ g ◁ i.inv ≫ adj₁.counit = c • (adj₂'.unit ≫ g' ◁ i'.inv ≫ adj₁'.counit) := by
  obtain ⟨c, hc⟩ := hf (loopComparison adj₁ adj₂ i adj₁' adj₂' i' e)
  refine ⟨c, ?_, ?_⟩
  · rw [sourceLoop_eq adj₁ adj₂ i adj₁' adj₂' i' e, hc]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, hr]
  · rw [targetLoop_eq adj₁ adj₂ i adj₁' adj₂' i' e, hc]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
      Iso.inv_hom_id, hl]

/-- Any choice of a right adjoint, a right adjoint of it and an isomorphism for an identity
1-morphism whose endomorphisms are the scalars: the loop on the source is `c • 𝟙` for a scalar
`c`, and `c` times the loop on the target is the identity. -/
theorem exists_smul_loops_id
    (hl : ∀ {a b c : C} (p : a ⟶ b) {q r : b ⟶ c} (t : k) (η : q ⟶ r), p ◁ (t • η) = t • p ◁ η)
    (hr : ∀ {a b c : C} {p q : a ⟶ b} (t : k) (η : p ⟶ q) (r : b ⟶ c), (t • η) ▷ r = t • η ▷ r)
    {A : C} {g h : A ⟶ A} (adj₁ : 𝟙 A ⊣ g) (adj₂ : g ⊣ h) (i : 𝟙 A ≅ h)
    (hs : ∀ φ : 𝟙 A ⟶ 𝟙 A, ∃ c : k, φ = c • 𝟙 (𝟙 A)) :
    ∃ c : k, adj₁.unit ≫ i.hom ▷ g ≫ adj₂.counit = c • 𝟙 (𝟙 A) ∧
      c • (adj₂.unit ≫ g ◁ i.inv ≫ adj₁.counit) = 𝟙 (𝟙 A) := by
  obtain ⟨c, h₁, h₂⟩ := exists_smul_loops hl hr (Adjunction.id A) (Adjunction.id A)
    (Iso.refl (𝟙 A)) adj₁ adj₂ i (Iso.refl (𝟙 A)) hs
  have e₁ : (Adjunction.id A).unit ≫ (Iso.refl (𝟙 A)).hom ▷ 𝟙 A ≫ (Adjunction.id A).counit =
      𝟙 (𝟙 A) := by
    simp [Adjunction.id]
  have e₂ : (Adjunction.id A).unit ≫ 𝟙 A ◁ (Iso.refl (𝟙 A)).inv ≫ (Adjunction.id A).counit =
      𝟙 (𝟙 A) := by
    simp [Adjunction.id]
  exact ⟨c, by rw [h₁, e₁], by rw [← h₂, e₂]⟩

end CategoryTheory.Bicategory
