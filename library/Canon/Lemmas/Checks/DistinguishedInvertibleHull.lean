/-
The distinguished invertible object and the injective hull.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject.ExistsUnique
import Canon.TensorCat.DistinguishedInvertible

/-!
# The projective cover of the unit as an injective hull

In a finite tensor category projective objects are injective, so the projective cover of the unit
is the injective hull of its socle, the distinguished invertible object.

## Main statements

* `Checks.DistinguishedInvertibleHull.isDistinguishedInvertible_iff`: a simple object is
  distinguished if and only if a projective cover of the unit is an injective hull of it.
-/

universe w v u

namespace Checks.DistinguishedInvertibleHull

open CategoryTheory Limits MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

include k in
/-- In a finite abelian category an injective object is an injective hull of every subobject that
contains all simple subobjects. -/
theorem isInjectiveHull_of_factors [IsFiniteAbelian k C] {D P : C} [Injective P] (i : D ⟶ P)
    [Mono i] (hsoc : ∀ (S : C) (j : S ⟶ P), Simple S → Mono j → ∃ f : S ⟶ D, f ≫ i = j) :
    IsInjectiveHull i where
  injective := inferInstance
  mono := inferInstance
  exists_mono_fac {J} g hJ hg := by
    obtain ⟨h, hh⟩ : ∃ h : P ⟶ J, i ≫ h = g := ⟨_, Injective.comp_factorThru g i⟩
    refine ⟨h, Preadditive.mono_of_kernel_zero ?_, hh⟩
    by_contra hne
    have : IsArtinianObject (kernel h) :=
      (IsFiniteAbelian.isFiniteLengthObject (k := k) (kernel h)).isArtinianObject
    obtain ⟨Y, hY⟩ := exists_simple_subobject fun h0 : IsZero (kernel h) => hne (h0.eq_of_src _ _)
    obtain ⟨f, hf⟩ := hsoc Y (Y.arrow ≫ kernel.ι h) hY inferInstance
    have hf0 : f = 0 := by
      rw [← cancel_mono g, ← hh, ← Category.assoc, hf, Category.assoc, kernel.condition, comp_zero,
        zero_comp]
    have h0 : Y.arrow ≫ kernel.ι h = 0 := by rw [← hf, hf0, zero_comp]
    exact Simple.not_isZero (Y : C) ((IsZero.iff_id_eq_zero _).2 (by
      rw [← cancel_mono (Y.arrow ≫ kernel.ι h), h0, comp_zero, comp_zero]))

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteTensorCategory k C]

include k in
/-- In a finite tensor category with simple unit, a simple object is the distinguished invertible
object if and only if a projective cover of the unit is an injective hull of it. -/
theorem isDistinguishedInvertible_iff [Simple (𝟙_ C)] (D : C) [hD : Simple D] :
    TensorCat.IsDistinguishedInvertible D ↔ ∃ (P : C) (p : P ⟶ 𝟙_ C) (i : D ⟶ P),
      IsUniversalProjectiveCover p ∧ IsInjectiveHull i := by
  constructor
  · rintro ⟨P, p, hp, i, hi, hsoc, -⟩
    have := hp.projective
    have : Injective P := IsFiniteTensorCategory.injective_of_projective k P
    exact ⟨P, p, i, hp, isInjectiveHull_of_factors k i hsoc⟩
  · rintro ⟨P, p, i, hp, hi⟩
    have := hi.injective
    have := hi.mono
    have : IsArtinianObject P :=
      (IsFiniteAbelian.isFiniteLengthObject (k := k) P).isArtinianObject
    obtain ⟨Y, m, hY, hm, hsoc⟩ := exists_simple_mono_forall_factor_of_injective
      (fun h => Simple.not_isZero D (IsZero.of_mono i h)) (hp.isUnit_or_isNilpotent k)
    obtain ⟨f, hf⟩ := hsoc D i hD inferInstance
    have : Mono f := by
      have : Mono (f ≫ m) := hf ▸ hi.mono
      exact mono_of_mono f m
    have : IsIso f := isIso_of_mono_of_nonzero fun h0 => Simple.not_isZero D
      ((IsZero.iff_id_eq_zero D).2 (by rw [← cancel_mono f, h0, comp_zero, comp_zero]))
    have hfac (S : C) (j : S ⟶ P) (hS : Simple S) (hj : Mono j) : ∃ u : S ⟶ D, u ≫ i = j := by
      obtain ⟨u, hu⟩ := hsoc S j hS hj
      exact ⟨u ≫ inv f, by rw [← hf, Category.assoc, IsIso.inv_hom_id_assoc, hu]⟩
    exact ⟨P, p, hp, i, inferInstance, hfac, fun D' i' _ h => h D i hD inferInstance⟩

end Checks.DistinguishedInvertibleHull
