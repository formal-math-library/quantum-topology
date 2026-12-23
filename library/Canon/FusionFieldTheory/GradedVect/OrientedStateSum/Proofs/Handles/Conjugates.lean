/-
Conjugate 1-morphisms of a bicategory.
-/
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Triangles

/-!
# Conjugate 1-morphisms

A 1-morphism is conjugate to another when it is isomorphic to it between invertible 1-morphisms.
Conjugacy is reflexive, symmetric and transitive, and pseudofunctors keep it.

* `FusionFieldTheory.Handles.IsConjugate`: the relation.
-/

open CategoryTheory CategoryTheory.Bicategory CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

namespace FusionFieldTheory.Handles

variable {T T' : Type*} [Bicategory T] [Bicategory T']

/-- `f` is isomorphic to `g` between invertible 1-morphisms. -/
def IsConjugate {a b a' b' : T} (f : a ⟶ b) (g : a' ⟶ b') : Prop :=
  ∃ (p : a ⟶ a') (q : b' ⟶ b), IsInvertible p ∧ IsInvertible q ∧ Nonempty (f ≅ p ≫ g ≫ q)

namespace IsConjugate

variable {a b a' b' a'' b'' : T} {f : a ⟶ b} {g : a' ⟶ b'} {h : a'' ⟶ b''}

/-- Isomorphic 1-morphisms are conjugate. -/
theorem of_iso {f' : a ⟶ b} (i : f ≅ f') : IsConjugate f f' :=
  ⟨𝟙 a, 𝟙 b, isInvertible_id a, isInvertible_id b, ⟨i ≪≫ (ρ_ f').symm ≪≫ (λ_ _).symm⟩⟩

/-- Conjugacy is transitive. -/
theorem trans (hf : IsConjugate f g) (hg : IsConjugate g h) : IsConjugate f h := by
  obtain ⟨p, q, hp, hq, ⟨i⟩⟩ := hf
  obtain ⟨p', q', hp', hq', ⟨j⟩⟩ := hg
  exact ⟨p ≫ p', q' ≫ q, hp.comp hp', hq'.comp hq, ⟨i ≪≫
    whiskerLeftIso p (whiskerRightIso j q ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso p' (α_ _ _ _)) ≪≫
      (α_ _ _ _).symm⟩⟩

/-- Conjugacy is symmetric. -/
theorem symm (hf : IsConjugate f g) : IsConjugate g f := by
  obtain ⟨p, q, ⟨p', ⟨p₀⟩, ⟨p₁⟩⟩, ⟨q', ⟨q₀⟩, ⟨q₁⟩⟩, ⟨i⟩⟩ := hf
  exact ⟨p', q', ⟨p, ⟨p₁.symm⟩, ⟨p₀.symm⟩⟩, ⟨q, ⟨q₁.symm⟩, ⟨q₀.symm⟩⟩,
    ⟨(ρ_ g).symm ≪≫ whiskerLeftIso g q₀ ≪≫ (λ_ _).symm ≪≫
      whiskerRightIso p₁.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso p'
        (whiskerLeftIso p (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso i.symm q')⟩⟩

/-- Pseudofunctors keep conjugacy. -/
theorem map (F : Pseudofunctor T T') (hf : IsConjugate f g) :
    IsConjugate (F.map f) (F.map g) := by
  obtain ⟨p, q, hp, hq, ⟨i⟩⟩ := hf
  exact ⟨F.map p, F.map q, BicatCoslice.isInvertible_map F hp, BicatCoslice.isInvertible_map F hq,
    ⟨F.map₂Iso i ≪≫ F.mapComp p (g ≫ q) ≪≫ whiskerLeftIso _ (F.mapComp g q)⟩⟩

end IsConjugate

end FusionFieldTheory.Handles
