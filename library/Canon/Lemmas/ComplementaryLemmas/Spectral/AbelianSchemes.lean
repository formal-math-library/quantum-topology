import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveMonoids
import Canon.Lemmas.ComplementaryLemmas.Spectral.SchemesOver
import Canon.Lemmas.ComplementaryLemmas.Spectral.VarietyMorphisms
import Canon.Lemmas.SSet.FunctorComplexHo
import Mathlib.AlgebraicGeometry.Group.Abelian

/-!
# Variety morphisms in the geometry of schemes over a commutative ring
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet Simplicial Opposite ComplementaryLemmas.NerveMonoids

noncomputable section

namespace ComplementaryLemmas.Spectral

/-- The five properties of a variety. -/
theorem varietyMorphisms_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    varietyMorphisms f ↔ ∀ i, varietyProperty i f :=
  ⟨fun ⟨h₀, h₁, h₂, h₃, h₄⟩ i ↦
    match i with
    | 0 => h₀
    | 1 => h₁
    | 2 => h₂
    | 3 => h₃
    | 4 => h₄, fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩⟩

variable {R : CommRingCat.{u}}

end ComplementaryLemmas.Spectral
