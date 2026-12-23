import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The relative dimension of a smooth morphism is unique
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace RingHom

variable {R S : Type u} [CommRing R] [CommRing S]

/-- A standard smooth map to a non-trivial ring has a unique relative dimension. -/
theorem IsStandardSmoothOfRelativeDimension.unique [Nontrivial S] {f : R →+* S} {n m : ℕ}
    (hn : f.IsStandardSmoothOfRelativeDimension n)
    (hm : f.IsStandardSmoothOfRelativeDimension m) : n = m := by
  let : Algebra R S := f.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension n R S := hn
  have : Algebra.IsStandardSmoothOfRelativeDimension m R S := hm
  exact_mod_cast (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := R) (S := S) n).symm.trans
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (S := S) m)

/-- A map that is locally standard smooth into a non-trivial ring has a unique relative
dimension. -/
theorem locally_isStandardSmoothOfRelativeDimension_unique [Nontrivial S] {f : R →+* S} {n m : ℕ}
    (hn : Locally (IsStandardSmoothOfRelativeDimension n) f)
    (hm : Locally (IsStandardSmoothOfRelativeDimension m) f) : n = m := by
  obtain ⟨s, hs, hs'⟩ := hn
  obtain ⟨t, ht, ht'⟩ := hm
  obtain ⟨g, hg, h, hh, hgh⟩ : ∃ g ∈ s, ∃ h ∈ t, ¬IsNilpotent (g * h) := by
    by_contra! hc
    have : Ideal.span s * Ideal.span t ≤ nilradical S := by
      rw [Ideal.span_mul_span', Ideal.span_le]
      rintro x ⟨g, hg, h, hh, rfl⟩
      exact hc g hg h hh
    rw [hs, ht, Ideal.top_mul] at this
    exact not_isNilpotent_one (this (Submodule.mem_top : (1 : S) ∈ ⊤))
  let L₁ := Localization.Away (algebraMap S (Localization.Away g) h)
  let L₂ := Localization.Away (algebraMap S (Localization.Away h) g)
  have h₁ : IsStandardSmoothOfRelativeDimension n ((algebraMap S L₁).comp f) := by
    have := (IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway (Rᵣ := L₁)
      (algebraMap S (Localization.Away g) h)).comp (hs' g hg)
    rwa [zero_add, ← comp_assoc, ← IsScalarTower.algebraMap_eq] at this
  have h₂ : IsStandardSmoothOfRelativeDimension m ((algebraMap S L₂).comp f) := by
    have := (IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway (Rᵣ := L₂)
      (algebraMap S (Localization.Away h) g)).comp (ht' h hh)
    rwa [zero_add, ← comp_assoc, ← IsScalarTower.algebraMap_eq] at this
  have : IsLocalization.Away (g * h) L₁ := IsLocalization.Away.mul' (Localization.Away g) L₁ g h
  have : IsLocalization.Away (g * h) L₂ := IsLocalization.Away.mul (Localization.Away h) L₂ h g
  have : Nontrivial L₂ := by
    refine (subsingleton_or_nontrivial L₂).resolve_left fun hL => hgh ?_
    obtain ⟨k, hk⟩ :=
      (IsLocalization.subsingleton_iff (M := Submonoid.powers (g * h)) (S := L₂)).1 hL
    exact ⟨k, hk⟩
  let e : L₁ ≃ₐ[S] L₂ := IsLocalization.algEquiv (Submonoid.powers (g * h)) L₁ L₂
  have he := (isStandardSmoothOfRelativeDimension_respectsIso (n := n)).left _ e.toRingEquiv h₁
  refine IsStandardSmoothOfRelativeDimension.unique ?_ h₂
  convert he using 1
  exact RingHom.ext fun x => (e.commutes (f x)).symm

end RingHom

namespace AlgebraicGeometry

/-- The relative dimension of a smooth morphism from a non-empty scheme to a scheme is unique. -/
theorem SmoothOfRelativeDimension.unique {X Y : Scheme.{u}} (f : X ⟶ Y) [Nonempty X] {n m : ℕ}
    (hn : SmoothOfRelativeDimension n f) (hm : SmoothOfRelativeDimension m f) : n = m := by
  obtain ⟨U, hU, V, hV, hx, e, -⟩ :=
    hn.exists_isStandardSmoothOfRelativeDimension (Classical.arbitrary X)
  have : Nonempty V := ⟨⟨_, hx⟩⟩
  have : Nontrivial Γ(X, V) := Scheme.component_nontrivial X V
  exact RingHom.locally_isStandardSmoothOfRelativeDimension_unique
    (HasRingHomProperty.appLE (@SmoothOfRelativeDimension n) f hn ⟨U, hU⟩ ⟨V, hV⟩ e)
    (HasRingHomProperty.appLE (@SmoothOfRelativeDimension m) f hm ⟨U, hU⟩ ⟨V, hV⟩ e)

end AlgebraicGeometry
