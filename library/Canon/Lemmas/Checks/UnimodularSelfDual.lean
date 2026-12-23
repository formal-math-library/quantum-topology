import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject.ExistsUnique
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.Unimodular
import Canon.Lemmas.CategoryTheory.AdjointMate
import Canon.Lemmas.CategoryTheory.LeftDualExact

/-!
# Unimodular categories and the projective cover of the unit

A finite tensor category with simple unit is unimodular if and only if the projective cover of the
unit is isomorphic to its dual (`isUnimodularCategory_iff_nonempty_iso`), that is if and only if it
is dual to itself, on either side (`isUnimodularCategory_iff_nonempty_exactPairing`).
-/

universe w v u

namespace Checks.UnimodularSelfDual

open CategoryTheory Limits MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteTensorCategory k C]

include k in
/-- A simple subobject of a projective cover of the unit is the distinguished invertible object. -/
theorem isDistinguishedInvertible_of_mono [Simple (𝟙_ C)] {P D : C} {p : P ⟶ 𝟙_ C}
    (hp : IsUniversalProjectiveCover p) [hD : Simple D] (i : D ⟶ P) [Mono i] :
    TensorCat.IsDistinguishedInvertible D := by
  have := hp.projective
  have : Injective P := IsFiniteTensorCategory.injective_of_projective k P
  have : IsArtinianObject P := (IsFiniteAbelian.isFiniteLengthObject (k := k) P).isArtinianObject
  obtain ⟨Y, m, hY, hm, hsoc⟩ := exists_simple_mono_forall_factor_of_injective
    (fun h => Simple.not_isZero D (IsZero.of_mono i h)) (hp.isUnit_or_isNilpotent k)
  obtain ⟨f, hf⟩ := hsoc D i hD inferInstance
  have : Mono f := mono_of_mono_fac hf
  have : IsIso f := isIso_of_mono_of_nonzero fun h0 => Simple.not_isZero D
    ((IsZero.iff_id_eq_zero D).2 (by rw [← cancel_mono f, h0, comp_zero, comp_zero]))
  refine ⟨P, p, hp, i, inferInstance, fun S j hS hj => ?_, fun D' i' _ h => h D i hD inferInstance⟩
  obtain ⟨u, hu⟩ := hsoc S j hS hj
  exact ⟨u ≫ inv f, by rw [← hf, Category.assoc, IsIso.inv_hom_id_assoc, hu]⟩

/-- **A finite tensor category with simple unit is unimodular if and only if the projective cover
of the unit is isomorphic to its dual.** -/
theorem isUnimodularCategory_iff_nonempty_iso [Simple (𝟙_ C)] {P : C} {p : P ⟶ 𝟙_ C}
    (hp : IsUniversalProjectiveCover p) (P' : C) [ExactPairing P' P] :
    IsUnimodularCategory k C ↔ Nonempty (P ≅ P') := by
  have := hp.projective
  have := hp.epi
  let : HasLeftDual P := ⟨P'⟩
  constructor
  · rintro ⟨-, -, P₀, p₀, hp₀, i₀, hi₀, -⟩
    have : FiniteDimensional k (P₀ ⟶ P₀) := IsFiniteAbelian.finiteDimensional_hom P₀ P₀
    obtain ⟨e, -⟩ := hp₀.nonempty_iso k hp
    have : Epi (ᘁ(i₀ ≫ e.hom)) := IsFiniteTensorCategory.epi_leftAdjointMate_of_mono k _
    have : Projective P' := IsFiniteTensorCategory.projective_of_exactPairing k P P'
    let u : (ᘁ(𝟙_ C)) ≅ 𝟙_ C := leftDualIso inferInstance exactPairingUnit
    obtain ⟨h, hh, -⟩ := hp.exists_epi_fac (Q := P') ((ᘁ(i₀ ≫ e.hom)) ≫ u.hom) inferInstance
      inferInstance
    obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) h
    have hb : (h ≫ s) ≫ h ≫ s = h ≫ s := by simp [reassoc_of% hs]
    obtain ⟨b, hbs⟩ : ∃ b : (ᘁP) ⟶ (ᘁP), b = h ≫ s := ⟨_, rfl⟩
    rw [← hbs] at hb
    have he : IsIdempotentElem (M := End P) (bᘁ) := by
      change (bᘁ) ≫ (bᘁ) = bᘁ
      rw [← comp_rightAdjointMate, hb]
    have hbb := leftAdjointMate_rightAdjointMate b
    rcases hp.isUnit_or_isNilpotent k (bᘁ) with hu | hn
    · rw [show (bᘁ) = 𝟙 P from (IsIdempotentElem.iff_eq_one_of_isUnit hu).1 he] at hbb
      exact ⟨s, h, hs, hbs.symm.trans (hbb.symm.trans leftAdjointMate_id)⟩
    · rw [show (bᘁ) = (0 : P ⟶ P) from he.eq_zero_of_isNilpotent hn, leftAdjointMate_zero] at hbb
      refine (Simple.not_isZero (𝟙_ C) (IsZero.of_epi p ((IsZero.iff_id_eq_zero P).2 ?_))).elim
      have h0 : h ≫ s = 0 := (hbb.trans hbs).symm
      calc 𝟙 P = s ≫ (h ≫ s) ≫ h := by simp [hs]
        _ = 0 := by rw [h0, zero_comp, comp_zero]
  · rintro ⟨e⟩
    let u : (ᘁ(𝟙_ C)) ≅ 𝟙_ C := leftDualIso inferInstance exactPairingUnit
    have : Mono (ᘁp) := mono_leftAdjointMate p fun Z => by
      let : HasRightDual Z := (IsFiniteTensorCategory.nonempty_hasRightDual (k := k) Z).some
      have := (tensorRightAdjunction Z Zᘁ).isLeftAdjoint
      exact (tensorRight Z).map_epi p
    exact ⟨inferInstance, inferInstance, isDistinguishedInvertible_of_mono k hp
      (u.inv ≫ (ᘁp) ≫ e.inv)⟩

/-- A finite tensor category with simple unit is unimodular if and only if the projective cover of
the unit is dual to itself. -/
theorem isUnimodularCategory_iff_nonempty_exactPairing [Simple (𝟙_ C)] {P : C} {p : P ⟶ 𝟙_ C}
    (hp : IsUniversalProjectiveCover p) :
    IsUnimodularCategory k C ↔ Nonempty (ExactPairing P P) := by
  let : HasLeftDual P := (IsFiniteTensorCategory.nonempty_hasLeftDual (k := k) P).some
  constructor
  · intro h
    obtain ⟨e⟩ := (isUnimodularCategory_iff_nonempty_iso k hp (ᘁP)).1 h
    exact ⟨exactPairingCongrLeft e⟩
  · rintro ⟨_⟩
    exact (isUnimodularCategory_iff_nonempty_iso k hp P).2 ⟨Iso.refl P⟩

end Checks.UnimodularSelfDual
