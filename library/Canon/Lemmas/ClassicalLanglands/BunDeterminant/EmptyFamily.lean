import Canon.ClassicalLanglands.DetCohomology
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.ZeroSections

/-!
# Determinants of cohomology over the empty curve

Over the empty curve and the spectrum of the rational numbers the determinant of cohomology is a
line on which the identity is not its own negative.

## Main results

* `AlgebraicGeometry.DetCohomology.EmptyFamily.neg_id_ne`.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.DetCohomology.EmptyFamily

/-- The empty curve over the rational numbers. -/
abbrev curve : (∅ : Scheme.{0}) ⟶ Spec (CommRingCat.of ℚ) :=
  Scheme.emptyTo _

/-- The spectrum of the rational numbers as a base. -/
abbrev base : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (𝟙 _)

/-- The structure sheaf of the empty scheme. -/
abbrev bundle : (Total curve base).Modules :=
  Scheme.Modules.structureModule _

/-- Modules on the empty scheme have no sections but zero. -/
theorem subsingleton (E : (Total curve base).Modules) (U) : Subsingleton Γ(E, U) :=
  subsingleton_sections_of_isEmpty E U

/-- On the determinant of cohomology the identity is not its own negative. -/
theorem neg_id_ne (E : (Total curve base).Modules) : -𝟙 (detCohomology curve base E) ≠ 𝟙 _ := by
  intro h
  let t := zeroTriv (subsingleton E)
  have h₁ := congrArg (fun χ => t.inv ≫ χ ≫ t.hom) h
  have h₂ : -𝟙 (Scheme.Modules.structureModule base.left) = 𝟙 _ := by simpa using h₁
  have h₃ : (-1 : Γ(Spec (CommRingCat.of ℚ), ⊤)) = 1 :=
    congrArg (fun φ : Scheme.Modules.structureModule (Spec (CommRingCat.of ℚ)) ⟶ _ =>
      Scheme.Modules.Hom.app φ ⊤ (1 : Γ(Spec (CommRingCat.of ℚ), ⊤))) h₂
  have h₄ := congrArg (Scheme.ΓSpecIso (.of ℚ)).hom h₃
  rw [map_neg, map_one] at h₄
  exact absurd (show (-1 : ℚ) = 1 from h₄) (by norm_num)

end AlgebraicGeometry.DetCohomology.EmptyFamily
