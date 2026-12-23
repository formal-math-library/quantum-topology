import Canon.Lemmas.ClassicalLanglands.DeRham.CechBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Symmetry of de Rham cohomology descends along extensions of the ground field

De Rham cohomology keeps its dimension under extension of the ground field, so the symmetry of
the dimensions for smooth proper schemes over an extension of a field of characteristic zero,
such as an algebraic closure, gives it over the field.

## Main results

* `ClassicalLanglands.finrank_ext_symm_of_extension`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry CategoryTheory.Abelian

namespace ClassicalLanglands

attribute [local instance] hasExt_differentialOperatorSheaf

/-- **Symmetry of de Rham cohomology from an extension of the ground field.** -/
theorem finrank_ext_symm_of_extension {k K : Type u} [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K]
    {X : Over (Spec (CommRingCat.of k))} (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsProper X.hom]
    (hclosed : ∀ (Y : Over (Spec (CommRingCat.of K)))
      [SmoothOfRelativeDimension d Y.hom] [IsProper Y.hom] (i j : ℕ), i + j = 2 * d →
      Module.finrank K (Ext (structureModule Y) (structureModule Y) i) =
        Module.finrank K (Ext (structureModule Y) (structureModule Y) j))
    {i j : ℕ} (h : i + j = 2 * d) :
    Module.finrank k (Ext (structureModule X) (structureModule X) i) =
      Module.finrank k (Ext (structureModule X) (structureModule X) j) := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let Y : Over (Spec (CommRingCat.of K)) := Over.mk (pullback.snd X.hom φ)
  have hπ : IsPullback (pullback.fst X.hom φ) Y.hom X.hom
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := IsPullback.of_hasPullback X.hom φ
  have := smoothOfRelativeDimension_isStableUnderBaseChange d
  have : SmoothOfRelativeDimension d Y.hom :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) hπ ‹_›
  have : IsProper Y.hom := MorphismProperty.of_isPullback (P := @IsProper) hπ ‹_›
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth d _
  have : Smooth Y.hom := SmoothOfRelativeDimension.smooth d _
  rw [← finrank_ext_structureModule_baseChange
      (K := K) (Y := Y) _ hπ i,
    ← finrank_ext_structureModule_baseChange
      (K := K) (Y := Y) _ hπ j]
  exact hclosed Y i j h

end ClassicalLanglands

end
