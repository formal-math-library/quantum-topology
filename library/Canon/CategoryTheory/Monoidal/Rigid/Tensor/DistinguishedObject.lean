import Canon.CategoryTheory.Abelian.LocallyFinite.ProjectiveCover
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Simple

universe v u

namespace CategoryTheory

open MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]

/-- An object `X` is the *distinguished invertible object* `X_ρ` of `C` if its right dual in
EGNO's sense, `*X` (an object `Y` with `ExactPairing Y X`: `1 → Y ⊗ X`, `X ⊗ Y → 1`; Mathlib's
left dual `ᘁX`), is the socle of the projective cover `P_0 = P(1)` of the unit: there are a
projective cover `p : P_0 ⟶ 1` and a monomorphism `i : *X ⟶ P_0` from the simple object `*X`
through which every simple subobject of `P_0` factors.

EGNO define `ρ = D(0)` by `P_0* = P_ρ`, so that `*X_ρ` is the socle of `P_0`, and prove that
`X_ρ` is invertible (Lemma 6.4.1); invertibility is a theorem there, not a clause, and is not
asked here. The predicate is stated for any monoidal category with zero morphisms; EGNO's
setting, a finite tensor category, is where it picks out exactly one object up to isomorphism
(not proved here). In a category without a projective cover of the unit no object meets it.
The dual taken here is the left dual in Mathlib's sense, `ᘁX` (an object `Y` with
`ExactPairing Y X`); the Conventions above read this as EGNO's right dual `*X`. The equivalence
with the definition through the top of the dual of the projective cover is not proved here.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §6.4, Definition 6.4.4 and the
paragraph opening §6.4, pdf p. 143-144.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 3.5.2, pdf p. 84
(`D_C`; its comparison with `X_ρ`, EGNO 7.18.7 `D ≅ X_ρ∗`, is not proved).

Catalogue: qt-def-spherical-structure-2. -/
def IsDistinguishedInvertibleObject (X : C) : Prop :=
  ∃ (P : C) (p : P ⟶ 𝟙_ C), IsUniversalProjectiveCover p ∧
    ∃ (Y : C) (_ : ExactPairing Y X) (i : Y ⟶ P), Simple Y ∧ Mono i ∧
      ∀ (S : C) (j : S ⟶ P), Simple S → Mono j → ∃ f : S ⟶ Y, f ≫ i = j

/-- If the unit is simple and projective (as in a semisimple finite tensor category), an object
is the distinguished invertible object exactly when it is isomorphic to the unit: the unit is its
own projective cover and its own socle, and its duals are the unit. This is EGNO's remark that
every semisimple finite tensor category is unimodular (`X_ρ = 1`), under the two hypotheses on
the unit that semisimplicity provides.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 6.5.9 and Definition 6.5.7,
pdf p. 145.

Catalogue: qt-def-spherical-structure-2. -/
theorem isDistinguishedInvertibleObject_iff_of_projective_unit [Simple (𝟙_ C)]
    [Projective (𝟙_ C)] (X : C) : IsDistinguishedInvertibleObject X ↔ Nonempty (X ≅ 𝟙_ C) := by
  constructor
  · rintro ⟨P, p, hp, Y, hY, i, hYs, hi, -⟩
    obtain ⟨h, hh, hhp⟩ := hp.exists_epi_fac (𝟙 (𝟙_ C)) inferInstance inferInstance
    have : IsSplitMono h := IsSplitMono.mk' ⟨p, hhp⟩
    have : IsIso h := isIso_of_epi_of_isSplitMono h
    have hm : Mono (i ≫ inv h) := mono_comp _ _
    have hne : i ≫ inv h ≠ 0 := by
      intro h0
      rw [h0] at hm
      exact Simple.not_isZero Y (IsZero.of_mono_zero Y (𝟙_ C))
    have := isIso_of_mono_of_nonzero hne
    let e : Y ≅ 𝟙_ C := asIso (i ≫ inv h)
    exact ⟨rightDualIso (exactPairingCongrLeft (Y := X) e.symm) exactPairingUnit⟩
  · rintro ⟨e⟩
    refine ⟨𝟙_ C, 𝟙 _, ⟨inferInstance, inferInstance, fun g _ hg => ⟨g, hg, by simp⟩⟩,
      𝟙_ C, exactPairingCongrRight (X := 𝟙_ C) e, 𝟙 _, inferInstance, inferInstance,
      fun S j _ _ => ⟨j, by simp⟩⟩

end CategoryTheory
