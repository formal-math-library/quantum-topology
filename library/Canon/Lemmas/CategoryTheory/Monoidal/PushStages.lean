import Canon.Lemmas.CategoryTheory.Monoidal.ConvolutionPush
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Pushforwards in stages

Let a category `D` be equivalent to that over a monoid object `U`.  A universal arrow from an object
over `E` to the pullback of an object over `E₁` gives an isomorphism of their pushforwards in `D`.

## Main results

* `CategoryTheory.HasPush.isIso_pushMap`
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.HasPush

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U E E₁ : S} {d : E ⟶ U} {c : 𝒜 E} {d₁ : E₁ ⟶ U} {c₁ : 𝒜 E₁} [CartesianMonoidalCategory S]
  [MonObj U] {D : Type*} [Category* D] {E' : D ⥤ 𝒜 U} [E'.Full] [E'.Faithful]

/-- **Pushforwards in stages.** -/
theorem isIso_pushMap (h : HasPush F d c E') (h₁ : HasPush F d₁ c₁ E') {r : E ⟶ E₁}
    (w : r ≫ d₁ = d) {φ : c ⟶ (F.map r).obj c₁} (hφ : (F.map r).IsUniversalArrowTo φ) :
    IsIso (h.pushMap h₁ r w φ) := by
  refine isIso_of_coyoneda_map_bijective _ fun N => ?_
  have e : h.pushEquiv N ∘ (fun f => h.pushMap h₁ r w φ ≫ f) =
      (((F.comp w).app (E'.obj N)).homToEquiv ∘ fun g => φ ≫ (F.map r).map g) ∘ h₁.pushEquiv N :=
    funext fun f => (h.pushEquiv_pushMap_comp h₁ w φ f).trans (Category.assoc _ _ _).symm
  refine (Function.Bijective.of_comp_iff' (h.pushEquiv N).bijective _).1 ?_
  rw [e]
  exact (((F.comp w).app (E'.obj N)).homToEquiv.bijective.comp (hφ _)).comp
    (h₁.pushEquiv N).bijective

end CategoryTheory.HasPush

end
