import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Whiskering

/-!
# Maps between the values of fully faithful functors

If two functors lift along a fully faithful functor, the maps between their values are those between
the values of the lifts. So another fully faithful functor carries them to the maps between its own
values, naturally.

## Main results

* `CategoryTheory.exists_natural_homEquiv`
-/

open CategoryTheory

/-- Maps between values of functors that lift along two fully faithful functors correspond to each
other, naturally. -/
theorem CategoryTheory.exists_natural_homEquiv {B B₁ D M M' : Type*} [Category* B] [Category* B₁]
    [Category* D] [Category* M] [Category* M'] (Φ : D ⥤ M) [Φ.Full] [Φ.Faithful] (Φ' : D ⥤ M')
    [Φ'.Full] [Φ'.Faithful] {y : B ⥤ D} {x : B₁ ⥤ D} {S : B ⥤ M} {T : B₁ ⥤ M} {S' : B ⥤ M'}
    {T' : B₁ ⥤ M'} (a : y ⋙ Φ ≅ S) (b : x ⋙ Φ ≅ T) (a' : y ⋙ Φ' ≅ S') (b' : x ⋙ Φ' ≅ T') :
    ∃ α : ∀ Y X, (S.obj Y ⟶ T.obj X) ≃ (S'.obj Y ⟶ T'.obj X),
      (∀ {Y₁ Y₂} (g : Y₁ ⟶ Y₂) (X f), α Y₁ X (S.map g ≫ f) = S'.map g ≫ α Y₂ X f) ∧
      ∀ (Y) {X₁ X₂} (g : X₁ ⟶ X₂) (f), α Y X₂ (f ≫ T.map g) = α Y X₁ f ≫ T'.map g := by
  let β (Y X) : (y.obj Y ⟶ x.obj X) ≃ (S.obj Y ⟶ T.obj X) :=
    (Functor.FullyFaithful.ofFullyFaithful Φ).homEquiv.trans ((a.app Y).homCongr (b.app X))
  let β' (Y X) : (y.obj Y ⟶ x.obj X) ≃ (S'.obj Y ⟶ T'.obj X) :=
    (Functor.FullyFaithful.ofFullyFaithful Φ').homEquiv.trans ((a'.app Y).homCongr (b'.app X))
  refine ⟨fun Y X => (β Y X).symm.trans (β' Y X), fun {Y₁ Y₂} g X f => ?_, fun Y {X₁ X₂} g f => ?_⟩
  · obtain ⟨f, rfl⟩ := (β Y₂ X).surjective f
    have h : S.map g ≫ β Y₂ X f = β Y₁ X (y.map g ≫ f) := by simp [β]
    have h' : S'.map g ≫ β' Y₂ X f = β' Y₁ X (y.map g ≫ f) := by simp [β']
    simp [h, h']
  · obtain ⟨f, rfl⟩ := (β Y X₁).surjective f
    have h : β Y X₁ f ≫ T.map g = β Y X₂ (f ≫ x.map g) := by
      simpa [β] using congrArg (Φ.map f ≫ ·) (b.hom.naturality g).symm
    have h' : β' Y X₁ f ≫ T'.map g = β' Y X₂ (f ≫ x.map g) := by
      simpa [β'] using congrArg (Φ'.map f ≫ ·) (b'.hom.naturality g).symm
    simp [h, h']
