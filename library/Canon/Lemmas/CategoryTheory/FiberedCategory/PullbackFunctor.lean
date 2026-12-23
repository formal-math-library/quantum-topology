import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Functors that exhibit a category as a pullback

For a square of functors `Φ : 𝒜 ⥤ E`, `q : 𝒜 ⥤ 𝒟`, `κ : 𝒟 ⥤ 𝒮`, `P : E ⥤ 𝒮` in which an object
or arrow of `𝒜` is a pair of one of `E` and one of `𝒟` with the same image, an arrow of `𝒜` whose
image in `E` is strongly cocartesian is strongly cocartesian.

## Main results

* `CategoryTheory.IsPullbackFunctor`: the property.
* `CategoryTheory.IsPullbackFunctor.isStronglyCocartesian`: cocartesian arrows.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

open CategoryTheory.Functor Category

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {E : Type u₃} [Category.{v₃} E] {𝒮 : Type u₄} [Category.{v₄} 𝒮]

/-- `Φ` and `q` exhibit `𝒜` as the pullback of `P` along `κ`: objects and arrows of `𝒜` are pairs
with the same image in `𝒮`. -/
structure IsPullbackFunctor (Φ : 𝒜 ⥤ E) (q : 𝒜 ⥤ 𝒟) (κ : 𝒟 ⥤ 𝒮) (P : E ⥤ 𝒮) : Prop where
  /-- The image of an arrow in `E` lifts the image of any arrow below it. -/
  isHomLift_map : ∀ {R S : 𝒟} (f : R ⟶ S) {a b : 𝒜} (φ : a ⟶ b),
    q.IsHomLift f φ → P.IsHomLift (κ.map f) (Φ.map φ)
  /-- An object of `E` over the image of an object of `𝒟` comes from `𝒜`. -/
  exists_obj : ∀ (d : 𝒟) (e : E), P.obj e = κ.obj d → ∃ a : 𝒜, q.obj a = d ∧ Φ.obj a = e
  /-- An arrow of `E` over the image of an arrow of `𝒟` comes from one arrow of `𝒜`. -/
  existsUnique_hom : ∀ {R S : 𝒟} (f : R ⟶ S) {a b : 𝒜}, q.obj a = R → q.obj b = S →
    ∀ ψ : Φ.obj a ⟶ Φ.obj b, P.IsHomLift (κ.map f) ψ →
      ∃! φ : a ⟶ b, q.IsHomLift f φ ∧ Φ.map φ = ψ

namespace IsPullbackFunctor

variable {Φ : 𝒜 ⥤ E} {q : 𝒜 ⥤ 𝒟} {κ : 𝒟 ⥤ 𝒮} {P : E ⥤ 𝒮} (h : IsPullbackFunctor Φ q κ P)
include h

/-- Two arrows over the same arrow with the same image in `E` are equal. -/
theorem hom_ext {R S : 𝒟} (f : R ⟶ S) {a b : 𝒜} {φ φ' : a ⟶ b} (hφ : q.IsHomLift f φ)
    (hφ' : q.IsHomLift f φ') (e : Φ.map φ = Φ.map φ') : φ = φ' :=
  (h.existsUnique_hom f (IsHomLift.domain_eq q f φ) (IsHomLift.codomain_eq q f φ) (Φ.map φ')
    (h.isHomLift_map f φ' hφ')).unique ⟨hφ, e⟩ ⟨hφ', rfl⟩

/-- An arrow whose image in `E` is strongly cocartesian is strongly cocartesian. -/
theorem isStronglyCocartesian {R S : 𝒟} (f : R ⟶ S) {a b : 𝒜} (φ : a ⟶ b)
    (hφ : q.IsHomLift f φ) (hψ : P.IsStronglyCocartesian (κ.map f) (Φ.map φ)) :
    q.IsStronglyCocartesian f φ := by
  refine { toIsHomLift := hφ, universal_property' := fun {c} g τ hτ => ?_ }
  have := h.isHomLift_map (f ≫ g) τ hτ
  let χ₀ := IsStronglyCocartesian.map P (κ.map f) (Φ.map φ) (g := κ.map g) (κ.map_comp f g)
    (Φ.map τ)
  obtain ⟨χ, ⟨hχ, eχ⟩, -⟩ := h.existsUnique_hom g (IsHomLift.codomain_eq q f φ)
    (IsHomLift.codomain_eq q (f ≫ g) τ) χ₀ inferInstance
  refine ⟨χ, ⟨hχ, h.hom_ext (f ≫ g) inferInstance hτ ?_⟩, fun χ' ⟨hχ', e'⟩ => ?_⟩
  · rw [Φ.map_comp, eχ]
    exact IsStronglyCocartesian.fac P (κ.map f) (Φ.map φ) (κ.map_comp f g) (Φ.map τ)
  · refine h.hom_ext g hχ' hχ ?_
    rw [eχ]
    have := h.isHomLift_map g χ' hχ'
    exact IsStronglyCocartesian.map_uniq P (κ.map f) (Φ.map φ) (κ.map_comp f g) (Φ.map τ) _
      (by rw [← Φ.map_comp, e'])

end IsPullbackFunctor

end CategoryTheory
