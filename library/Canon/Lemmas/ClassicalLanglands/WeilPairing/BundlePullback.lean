import Canon.Lemmas.ClassicalLanglands.WeilPairing.WeilLine
import Canon.Lemmas.MainEquivalence.Lines.BundleTensor
import Canon.Lemmas.MainEquivalence.Lines.Transformations

/-!
# Inverse images of the Weil line

A map from a stack to the square of the Picard stack of a curve is a pair of families of line
bundles on the curve. The inverse image of the Weil line along it is the Weil pairing of the two
families.

## Main definitions and results

* `ClassicalLanglands.bundleFamily`: the family of line bundles of a map to the Picard stack.
* `ClassicalLanglands.nonempty_pullback_weilLine_iso`: inverse images of the Weil line.
-/

noncomputable section

universe u v v' v'' w w' w''

open CategoryTheory Opposite DerivedGeometry

namespace AlgebraicGeometry.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))} {Z : Type w'} [Category.{v'} Z] (Φ : Z ⥤ Y)
  {ρ : Z ⥤ Over (Spec (.of k))} (h : Φ ⋙ π = ρ)

/-- Inverse images of a family along two maps of stacks over the bases. -/
theorem StackFamily.along_along {P : ∀ S : Over (Spec (.of k)), (Total f S).Modules → Prop}
    (F : StackFamily f π P) {W : Type w''} [Category.{v''} W] (Ψ : W ⥤ Z)
    {σ : W ⥤ Over (Spec (.of k))} (h' : Ψ ⋙ ρ = σ) {Θ : W ⥤ Y} (hΘ : Ψ ⋙ Φ = Θ)
    (h'' : Θ ⋙ π = σ) : (F.along Φ h).along Ψ h' = F.along Θ h'' := by
  subst h h' hΘ
  rfl

/-- The Weil pairing of inverse images along a map of stacks over the bases. -/
theorem BundleFamily.heq_weilPairing_along [IsSmoothProjectiveCurve f]
    (E M : BundleFamily f π) : HEq (weilPairing (E.along Φ h) (M.along Φ h))
      ((E.weilPairing M).pullback Φ) := by
  subst h
  exact heq_of_eq (weilPairing_pullback E M Φ)

end AlgebraicGeometry.DetCohomology

namespace ClassicalLanglands

open AlgebraicGeometry LanglandsStatement AlgebraicGeometry.DetCohomology

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {V : ClassicalPrestack k}

/-- The family of line bundles of a map to the Picard stack. -/
def bundleFamily (F : V.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    BundleFamily X.hom (StackLine.spectra V) :=
  (picardFamily X).along _ (StackLine.comp_spectra F)

/-- The opposite of a composite of maps of prestacks. -/
theorem op_comp_op {Z W : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (G : Z.toBasedCategory ⥤ᵇ W.toBasedCategory) : F.op ⋙ G.op = (F.comp G).op :=
  rfl

/-- The family of a composite is an inverse image. -/
theorem bundleFamily_comp {Z : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (G : Z.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    bundleFamily X (F.comp G) = (bundleFamily X G).along F.op (StackLine.comp_spectra F) :=
  (StackFamily.along_along G.op (StackLine.comp_spectra G) (picardFamily X) F.op
    (StackLine.comp_spectra F) (Θ := (F.comp G).op) (op_comp_op F G)
    (StackLine.comp_spectra (F.comp G))).symm

variable [IsSmoothProjectiveCurve X.hom]

/-- The inverse image of the Weil line along a map to the square of the Picard stack is the Weil
pairing of the two families of line bundles. -/
theorem nonempty_pullback_weilLine_iso
    (F : V.toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory) :
    Nonempty (((weilLine X).pullback F).Iso (.ofBundle (BundleFamily.isLineBundle_weilPairing
      (bundleFamily X (F.comp (picardSquareFst X)))
      (bundleFamily X (F.comp (picardSquareSnd X)))))) := by
  refine StackLine.nonempty_pullback_ofBundle_iso F _ _ ?_
  rw [bundleFamily_comp, bundleFamily_comp]
  exact BundleFamily.heq_weilPairing_along F.op (StackLine.comp_spectra F) _ _

end ClassicalLanglands
