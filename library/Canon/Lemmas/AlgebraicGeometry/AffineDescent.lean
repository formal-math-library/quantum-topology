/-
Affine morphisms descend along faithfully flat quasi-compact morphisms.
-/
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Descent of affine morphisms

If `Spec S → Spec R` is faithfully flat and `Y ×_R S` is affine, then so is `Y`: it is quasi-compact
and quasi-separated, its global sections commute with the flat base change, and hence the map to
the spectrum of its global sections becomes an isomorphism after base change.

## Main results

* `AlgebraicGeometry.descendsAlong_isAffineHom_surjective_inf_flat_inf_quasicompact`
-/

noncomputable section

universe u

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false in
/-- Being quasi-compact descends along quasi-compact surjective flat morphisms. -/
instance descendsAlong_quasiCompact_surjective_inf_flat_inf_quasicompact :
    DescendsAlong @QuasiCompact.{u} (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u}) := by
  apply IsZariskiLocalAtTarget.descendsAlong
  intro R X Y f g ⟨⟨hs, _⟩, hq⟩ (h : QuasiCompact (pullback.fst f g))
  have : CompactSpace X := by simpa [← quasiCompact_iff_compactSpace f] using hq
  have : CompactSpace ↥(pullback f g) := QuasiCompact.compactSpace_of_compactSpace (pullback.fst f g)
  rw [quasiCompact_iff_compactSpace]
  exact ⟨by simpa [(pullback.snd f g).surjective.range_eq] using
    isCompact_range (pullback.snd f g).continuous⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Being quasi-separated descends along quasi-compact surjective flat morphisms. -/
instance descendsAlong_quasiSeparated_surjective_inf_flat_inf_quasicompact :
    DescendsAlong @QuasiSeparated.{u} (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u}) := by
  rw [quasiSeparated_eq_diagonal_is_quasiCompact]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
/-- **Being affine descends along quasi-compact faithfully flat morphisms.** -/
@[stacks 02L5]
instance descendsAlong_isAffineHom_surjective_inf_flat_inf_quasicompact :
    DescendsAlong @IsAffineHom.{u} (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u}) := by
  apply IsZariskiLocalAtTarget.descendsAlong_inf_quasiCompact
  · rw [inf_comm]
    exact inf_le_inf le_rfl (IsLocalIso.le_of_isZariskiLocalAtSource _)
  intro R S Y φ g ⟨hs, hf⟩ (hfst : IsAffineHom (pullback.fst (Spec.map φ) g))
  have hfpqc : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) (Spec.map φ) :=
    ⟨⟨hs, hf⟩, inferInstance⟩
  have : IsAffine (pullback (Spec.map φ) g) := isAffine_of_isAffineHom (pullback.fst (Spec.map φ) g)
  have : QuasiCompact g :=
    MorphismProperty.of_pullback_fst_of_descendsAlong (P := @QuasiCompact) hfpqc inferInstance
  have : QuasiSeparated g :=
    MorphismProperty.of_pullback_fst_of_descendsAlong (P := @QuasiSeparated) hfpqc inferInstance
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated g
  have : Flat (Spec.map φ) := hf
  -- the sections of `Y ×_R S` are the base change of those of `Y`
  have H : IsPullback (pullback.snd (Spec.map φ) g) (pullback.fst (Spec.map φ) g) g (Spec.map φ) :=
    (IsPullback.of_hasPullback (Spec.map φ) g).flip
  have hpush : IsPushout g.appTop (Spec.map φ).appTop (pullback.snd (Spec.map φ) g).appTop
      (pullback.fst (Spec.map φ) g).appTop := by
    simpa [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] using
      (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤) le_top le_top
        (by simp)).1 (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H _ _ _
          (isAffineOpen_top _) (isAffineOpen_top _) isCompact_univ
          (isQuasiSeparated_univ_iff.2 inferInstance))
  have hbot : IsPullback (Spec.map (pullback.snd (Spec.map φ) g).appTop)
      (Spec.map (pullback.fst (Spec.map φ) g).appTop ≫ (Spec S).isoSpec.inv)
      (Spec.map g.appTop ≫ (Spec R).isoSpec.inv) (Spec.map φ) :=
    IsPullback.of_iso (isPullback_SpecMap_of_isPushout _ _ _ _ hpush)
      (Iso.refl _) (Iso.refl _) (Spec S).isoSpec.symm (Spec R).isoSpec.symm
      (by simp) (by simp) (by simp) (Scheme.isoSpec_inv_naturality _)
  -- so the map to the spectrum of the sections is an isomorphism after base change
  have hout : IsPullback (pullback.snd (Spec.map φ) g)
      ((pullback (Spec.map φ) g).toSpecΓ ≫
        Spec.map (pullback.fst (Spec.map φ) g).appTop ≫ (Spec S).isoSpec.inv)
      (Y.toSpecΓ ≫ Spec.map g.appTop ≫ (Spec R).isoSpec.inv) (Spec.map φ) := by
    have e {A B : Scheme.{u}} [IsAffine B] (a : A ⟶ B) :
        A.toSpecΓ ≫ Spec.map a.appTop ≫ B.isoSpec.inv = a := by
      rw [← Scheme.toSpecΓ_naturality_assoc, ← Scheme.isoSpec_hom, Iso.hom_inv_id,
        Category.comp_id]
    rwa [e, e]
  have htop := IsPullback.of_bot hout (Scheme.toSpecΓ_naturality (pullback.snd (Spec.map φ) g)) hbot
  have hiso : IsIso Y.toSpecΓ :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := isomorphisms Scheme)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) htop.flip
      (MorphismProperty.of_isPullback hbot.flip hfpqc)
      (inferInstanceAs (IsIso (pullback (Spec.map φ) g).toSpecΓ))
  have : IsAffine Y := ⟨hiso⟩
  infer_instance

end AlgebraicGeometry
