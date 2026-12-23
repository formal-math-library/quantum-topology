/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicGeometry/Morphisms/FlatRank.lean
  Copyright (c) 2025 Christian Merten. Authors: Christian Merten
-/
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-!
# Finite flat morphisms of constant rank

A finite flat morphism of constant rank is of finite presentation
(`ComplementaryLemmas.locallyOfFinitePresentation_of_finrank_eq`).
-/

universe u

open CategoryTheory Limits

namespace ComplementaryLemmas

open AlgebraicGeometry

/-- A finite flat module of constant rank is finitely presented. -/
lemma finitePresentation_of_rankAtStalk_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] {d : ℕ} (h : ∀ p, Module.rankAtStalk (R := R) M p = d) :
    Module.FinitePresentation R M := by
  let s : Set R := {a | Module.Free (Localization.Away a) (LocalizedModule.Away a M)}
  refine Module.FinitePresentation.of_localizationSpan s (by_contra fun hs ↦ ?_) fun ⟨g, hg⟩ ↦ ?_
  · obtain ⟨p, hp, hsp⟩ := Ideal.exists_le_maximal _ hs
    obtain ⟨a, ha, ha'⟩ := Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant M p
      fun m _ ↦ (h _).trans (h _).symm
    exact ha (hsp (Ideal.subset_span ha'))
  · have : Module.Free (Localization.Away g) (LocalizedModule.Away g M) := hg
    exact Module.finitePresentation_of_projective _ _

set_option backward.isDefEq.respectTransparency false in
/-- A finite flat morphism of constant rank is locally of finite presentation. -/
theorem locallyOfFinitePresentation_of_finrank_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    [Flat f] {d : ℕ} (h : ∀ y, f.finrank y = d) : LocallyOfFinitePresentation f := by
  wlog hY : ∃ R, Y = Spec R
  · rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @LocallyOfFinitePresentation) Y.affineCover]
    intro i
    dsimp only [Scheme.Cover.pullbackHom]
    refine this _ (d := d) (fun y ↦ ?_) ⟨_, rfl⟩
    rw [Scheme.Hom.finrank_pullback_snd]
    exact h _
  obtain ⟨R, rfl⟩ := hY
  wlog hX : ∃ S, X = Spec S
  · have _ : IsAffine X := isAffine_of_isAffineHom f
    rw [← MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation X.isoSpec.inv]
    refine this _ _ (d := d) (fun x ↦ ?_) ⟨_, rfl⟩
    rw [Scheme.Hom.finrank_comp_left_of_isIso]
    exact h x
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  simp only [IsFinite.SpecMap_iff, Flat.SpecMap_iff, LocallyOfFinitePresentation.SpecMap_iff] at *
  rw [Scheme.Hom.finrank_SpecMap_eq_finrank ‹_› ‹_›] at h
  algebraize [φ.hom]
  have := finitePresentation_of_rankAtStalk_eq (R := R) (M := S) h
  exact Algebra.FinitePresentation.of_finitePresentation R S

end ComplementaryLemmas
