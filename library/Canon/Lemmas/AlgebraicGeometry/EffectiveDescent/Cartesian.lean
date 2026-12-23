/-
Cartesian squares and faithfully flat covers.
-/
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Cartesian squares and faithfully flat covers

A square of schemes that becomes cartesian after a faithfully flat quasi-compact base change is
cartesian, and the total spaces over such a base change satisfy descent for morphisms.

## Main results

* `AlgebraicGeometry.isPullback_of_flat_surjective`.
* `AlgebraicGeometry.existsUnique_desc_of_flat_surjective`.
-/

noncomputable section

universe u

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry

variable {X X' X₀ X₂ U U' U₂ T : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
/-- A square that is cartesian after a faithfully flat quasi-compact base change is cartesian. -/
theorem isPullback_of_flat_surjective {c : X ⟶ X₀} {p : X ⟶ U} {p₀ : X₀ ⟶ T} {f : U ⟶ T}
    (w : c ≫ p₀ = p ≫ f) {π : U' ⟶ U} [Flat π] [Surjective π] [QuasiCompact π] {a : X' ⟶ X}
    {p' : X' ⟶ U'} (ha : IsPullback a p' p π) (hac : IsPullback (a ≫ c) p' p₀ (π ≫ f)) :
    IsPullback c p p₀ f := by
  let l := pullback.lift c p w
  have hfst : (a ≫ l) ≫ pullback.fst p₀ f = a ≫ c := by
    rw [Category.assoc, pullback.lift_fst]
  have hsnd : (a ≫ l) ≫ pullback.snd p₀ f = p' ≫ π := by
    rw [Category.assoc, pullback.lift_snd, ha.w]
  have hbot : IsPullback (a ≫ l) p' (pullback.snd p₀ f) π :=
    .of_right (by rwa [hfst]) hsnd (IsPullback.of_hasPullback p₀ f)
  have htop : IsPullback a (𝟙 X') l (a ≫ l) :=
    .of_bot (by rwa [Category.id_comp, pullback.lift_snd]) (Category.id_comp _).symm hbot
  have hQ : (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (a ≫ l) :=
    MorphismProperty.of_isPullback hbot.flip ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have : IsIso l := MorphismProperty.of_isPullback_of_descendsAlong
    (P := isomorphisms Scheme.{u}) htop.flip hQ (inferInstanceAs (IsIso (𝟙 X')))
  exact .of_iso_pullback ⟨w⟩ (asIso l) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

set_option backward.isDefEq.respectTransparency.types false in
/-- Let `X` be the base change of `X₀` along a faithfully flat quasi-compact `π : U ⟶ T` and `X₂`
its base change to `U ×[T] U`. A morphism out of `X` whose two restrictions to `X₂` agree comes
from a unique morphism out of `X₀`. -/
theorem existsUnique_desc_of_flat_surjective {c : X ⟶ X₀} {p : X ⟶ U} {p₀ : X₀ ⟶ T} {π : U ⟶ T}
    [Flat π] [Surjective π] [QuasiCompact π] (hc : IsPullback c p p₀ π) {e₀ e₁ : U₂ ⟶ U}
    (he : IsPullback e₀ e₁ π π) {d₀ d₁ : X₂ ⟶ X} {p₂ : X₂ ⟶ U₂} (hd : IsPullback d₀ p₂ p e₀)
    (hd₁ : d₁ ≫ p = p₂ ≫ e₁) (hdc : d₀ ≫ c = d₁ ≫ c) {Z : Scheme.{u}} (m : X ⟶ Z)
    (hm : d₀ ≫ m = d₁ ≫ m) : ∃! n : X₀ ⟶ Z, c ≫ n = m := by
  have hflat : Flat c := MorphismProperty.of_isPullback (P := @Flat) hc.flip inferInstance
  have hsurj : Surjective c :=
    MorphismProperty.of_isPullback (P := @Surjective) hc.flip inferInstance
  have hqc : QuasiCompact c :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hc.flip inferInstance
  have houter : IsPullback d₀ (d₁ ≫ p) (c ≫ p₀) π := by
    rw [hd₁, hc.w]
    exact hd.paste_vert he
  have hkp : IsPullback d₀ d₁ c c := .of_bot houter hdc hc
  have hepi : EffectiveEpi c := inferInstance
  refine ⟨EffectiveEpi.desc c m fun {Z'} g₁ g₂ h ↦ ?_, EffectiveEpi.fac _ _ _,
    fun n hn ↦ ?_⟩
  · rw [← hkp.lift_fst g₁ g₂ h, Category.assoc, hm, hkp.lift_snd_assoc]
  · exact EffectiveEpi.uniq _ _ _ n hn

/-- Morphisms out of `X₀` are determined on a faithfully flat quasi-compact base change. -/
theorem hom_ext_of_flat_surjective {c : X ⟶ X₀} {p : X ⟶ U} {p₀ : X₀ ⟶ T} {π : U ⟶ T}
    [Flat π] [Surjective π] [QuasiCompact π] (hc : IsPullback c p p₀ π) {Z : Scheme.{u}}
    {m n : X₀ ⟶ Z} (h : c ≫ m = c ≫ n) : m = n := by
  have hflat : Flat c := MorphismProperty.of_isPullback (P := @Flat) hc.flip inferInstance
  have hsurj : Surjective c :=
    MorphismProperty.of_isPullback (P := @Surjective) hc.flip inferInstance
  have hqc : QuasiCompact c :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hc.flip inferInstance
  have hepi : EffectiveEpi c := inferInstance
  exact (cancel_epi c).1 h

end AlgebraicGeometry
