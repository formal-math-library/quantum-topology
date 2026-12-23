import Canon.FusionFieldTheory.Proofs.LaxCoslice.Restriction
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Restrictions

/-!
# Final arrows under an object

An arrow is final when, followed by any tight arrow, it is restricted by every arrow with the
same ends; a counit into the identity of the base is final.

## Main definitions and results

* `FusionFieldTheory.BicatCoslice.IsFinal`.
* `FusionFieldTheory.BicatCoslice.isFinal_of_adjunction`.
* `FusionFieldTheory.BicatCoslice.exists_strong_of_isInvertible`: objects with invertible
  1-morphisms are joined by strong arrows.
-/

open CategoryTheory Bicategory
open CobordismLow.DimensionTwo.DualPart (IsInvertible)

universe w v u w' v' u'

namespace FusionFieldTheory.BicatCoslice

variable {B : Type u} [Bicategory.{w, v} B] {o : B} {X Y Z : BicatCoslice o}

/-- An arrow is final when, followed by a tight arrow, it is restricted by every arrow. -/
def IsFinal (e : X ⟶ Z) : Prop :=
  ∀ {Y : BicatCoslice o} (t : Z ⟶ Y), IsTight t → ∀ r : X ⟶ Y, IsRestriction r (e ≫ t)

/-- An arrow restricted by a final one is final. -/
theorem IsFinal.of_restricts {e' e : X ⟶ Z} (he' : IsFinal e') (h : IsRestriction e' e) :
    IsFinal e :=
  fun t ht r ↦ (he' t ht r).trans (h.comp_right t)

/-- A final arrow followed by a tight one is final. -/
theorem IsFinal.comp_tight {e : X ⟶ Z} (he : IsFinal e) {W : BicatCoslice o} {σ : Z ⟶ W}
    (hσ : IsTight σ) : IsFinal (e ≫ σ) := fun t ht r ↦ by
  rw [Category.assoc]
  exact he (σ ≫ t) (hσ.comp ht) r

/-- A final arrow preceded by an isomorphism is final. -/
theorem IsFinal.iso_comp {e : Y ⟶ Z} (he : IsFinal e) (s : X ⟶ Y) [IsIso s] :
    IsFinal (s ≫ e) := fun t ht r ↦ by
  have := (he t ht (inv s ≫ r)).comp_left s
  rwa [IsIso.hom_inv_id_assoc, ← Category.assoc] at this

/-- A counit into the identity of the base is final. -/
theorem isFinal_of_adjunction {l : X.obj ⟶ o} (adj : Adjunction l X.hom) :
    IsFinal (homMk (Y := (⟨o, 𝟙 o⟩ : BicatCoslice o)) l adj.counit) := fun {Y} t ht r ↦ by
  have h := isUniversal_comp_tight adj rfl ht
  obtain ⟨g, a, e, hga⟩ := id h
  obtain ⟨n, b, rfl⟩ := exists_homMk r
  obtain ⟨η, hη⟩ := (hga n).2 b
  exact ⟨n, g, η, a, by rw [← hη], e⟩

/-- Isomorphisms in inverse order: the inverse of a strong arrow is strong. -/
theorem IsStrong.exists_inv {r : X ⟶ Y} (hr : IsStrong r) :
    ∃ r' : Y ⟶ X, IsStrong r' ∧ r ≫ r' = 𝟙 X ∧ r' ≫ r = 𝟙 Y := by
  have := hr.isIso_arrow
  obtain ⟨g, a, rfl, ⟨g', ⟨i⟩, ⟨j⟩⟩, _⟩ := hr
  obtain ⟨b, hb⟩ := exists_comp_eq_id g' i.symm (asIso a)
  rw [asIso_hom] at hb
  refine ⟨homMk g' b.hom, ⟨g', b.hom, rfl, ⟨g, ⟨j.symm⟩, ⟨i.symm⟩⟩, b.isIso_hom⟩, hb, ?_⟩
  rw [← cancel_epi (homMk g a), ← Category.assoc, hb, Category.id_comp, Category.comp_id]

/-- Objects with invertible 1-morphisms are joined by strong arrows. -/
theorem exists_strong_of_isInvertible (hX : IsInvertible X.hom) (hY : IsInvertible Y.hom) :
    ∃ r : X ⟶ Y, IsStrong r := by
  obtain ⟨k, ⟨i⟩, ⟨j⟩⟩ := hX
  let a : X.hom ≫ k ≫ Y.hom ≅ Y.hom :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso i.symm Y.hom ≪≫ λ_ Y.hom
  have hk : IsInvertible k := ⟨X.hom, ⟨j.symm⟩, ⟨i.symm⟩⟩
  exact ⟨homMk (k ≫ Y.hom) a.hom, k ≫ Y.hom, a.hom, rfl, hk.comp hY, a.isIso_hom⟩

end FusionFieldTheory.BicatCoslice
