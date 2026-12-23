import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.Products.Basic

/-!
# The projection of a product of categories as a category over its first factor

For the projection `𝒮 × 𝒟 ⥤ 𝒮` an arrow is strongly cartesian exactly when its second component
is an isomorphism.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} {𝒟 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒟]

/-- The first component of an arrow of `𝒮 × 𝒟` lying over `g` is `g`. -/
theorem fst_eq_of_isHomLift_prodFst {R S : 𝒮} {x y : 𝒟} (g : R ⟶ S) (φ : (R, x) ⟶ (S, y))
    (_ : (Prod.fst 𝒮 𝒟).IsHomLift g φ) : φ.1 = g :=
  (CategoryTheory.IsHomLift.eq_of_isHomLift (a := (R, x)) (b := (S, y)) (Prod.fst 𝒮 𝒟) g φ).symm

/-- An arrow of `𝒮 × 𝒟` whose second component is an isomorphism is strongly cartesian over its
first component. -/
theorem isStronglyCartesian_prodFst_of_isIso {a b : 𝒮 × 𝒟} (φ : a ⟶ b) [IsIso φ.2] :
    (Prod.fst 𝒮 𝒟).IsStronglyCartesian φ.1 φ where
  toIsHomLift := CategoryTheory.IsHomLift.map (Prod.fst 𝒮 𝒟) φ
  universal_property' {a'} g φ' _ := by
    have h₁ : g ≫ φ.1 = φ'.1 := by
      simpa using CategoryTheory.IsHomLift.fac (Prod.fst 𝒮 𝒟) (g ≫ φ.1) φ'
    refine ⟨(g, φ'.2 ≫ CategoryTheory.inv φ.2), ⟨?_, ?_⟩, ?_⟩
    · exact CategoryTheory.IsHomLift.map (Prod.fst 𝒮 𝒟) ((g, φ'.2 ≫ CategoryTheory.inv φ.2) : a' ⟶ a)
    · exact Prod.hom_ext h₁ (by simp)
    · rintro χ ⟨hχ, rfl⟩
      have : χ.1 = g := by
        simpa using (CategoryTheory.IsHomLift.fac (Prod.fst 𝒮 𝒟) g χ).symm
      exact Prod.hom_ext this (by simp)

/-- The second component of an arrow of `𝒮 × 𝒟` that is strongly cartesian over its first
component is an isomorphism. -/
theorem isIso_snd_of_isStronglyCartesian_prodFst_fst {a b : 𝒮 × 𝒟} (φ : a ⟶ b)
    (h : (Prod.fst 𝒮 𝒟).IsStronglyCartesian φ.1 φ) : IsIso φ.2 := by
  let φ' : (a.1, b.2) ⟶ b := (φ.1, 𝟙 b.2)
  have : (Prod.fst 𝒮 𝒟).IsHomLift φ.1 φ' := CategoryTheory.IsHomLift.map (Prod.fst 𝒮 𝒟) φ'
  let χ : (a.1, b.2) ⟶ a := IsStronglyCartesian.map (Prod.fst 𝒮 𝒟) φ.1 φ
    (Category.id_comp _).symm φ'
  have hχ : χ ≫ φ = φ' := IsStronglyCartesian.fac ..
  have h₁ : χ.2 ≫ φ.2 = 𝟙 b.2 := congrArg _root_.Prod.snd hχ
  let ψ : a ⟶ a := (𝟙 a.1, φ.2 ≫ χ.2)
  have : (Prod.fst 𝒮 𝒟).IsHomLift (𝟙 a.1) ψ := CategoryTheory.IsHomLift.map (Prod.fst 𝒮 𝒟) ψ
  have : (Prod.fst 𝒮 𝒟).IsHomLift (𝟙 a.1) (𝟙 a) :=
    CategoryTheory.IsHomLift.map (Prod.fst 𝒮 𝒟) (𝟙 a)
  have hψ : ψ = 𝟙 a :=
    IsStronglyCartesian.ext (Prod.fst 𝒮 𝒟) φ.1 φ (𝟙 a.1)
      (Prod.hom_ext (by simp [ψ]) (by simp [ψ, h₁]))
  exact ⟨χ.2, congrArg _root_.Prod.snd hψ, h₁⟩

/-- The second component of a strongly cartesian arrow of `𝒮 × 𝒟` over `𝒮` is an
isomorphism. -/
theorem isIso_snd_of_isStronglyCartesian_prodFst {R S : 𝒮} (f : R ⟶ S) {a b : 𝒮 × 𝒟}
    (φ : a ⟶ b) [h : (Prod.fst 𝒮 𝒟).IsStronglyCartesian f φ] : IsIso φ.2 := by
  subst_hom_lift (Prod.fst 𝒮 𝒟) f φ
  exact isIso_snd_of_isStronglyCartesian_prodFst_fst φ h

/-- An arrow of `𝒮 × 𝒟` is strongly cartesian over `f` exactly when it lies over `f` and its
second component is an isomorphism. -/
theorem isStronglyCartesian_prodFst_iff {R S : 𝒮} (f : R ⟶ S) {a b : 𝒮 × 𝒟} (φ : a ⟶ b) :
    (Prod.fst 𝒮 𝒟).IsStronglyCartesian f φ ↔ (Prod.fst 𝒮 𝒟).IsHomLift f φ ∧ IsIso φ.2 := by
  refine ⟨fun h => ⟨h.toIsHomLift, isIso_snd_of_isStronglyCartesian_prodFst f φ⟩, ?_⟩
  rintro ⟨h, _⟩
  subst_hom_lift (Prod.fst 𝒮 𝒟) f φ
  exact isStronglyCartesian_prodFst_of_isIso φ

end CategoryTheory.Functor
