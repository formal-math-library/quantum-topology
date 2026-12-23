/-
Colimit cocones of sections on slices, on final parts of comma categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.SliceFinal
import Canon.Bridge.Proofs.InfinityCat.CommaSlice.Iso
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyFinal

/-!
# Colimit cocones on final parts of comma categories

The cocone of a section on the slice over an object on the image of a functor is a colimit exactly
when the diagram of the prism of the comma category is one on a final part of it.

## Main results

* `Canon.RelativeExtension.isColimitCylinder_sliceCocone_iff_of_final`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

noncomputable section

namespace Canon.RelativeExtension

/-- The diagram of a prism, restricted along a functor, is that of the restricted prism. -/
theorem whiskerRight_nerveCylinder_sectionDiagram {I : Type} [SmallCategory I] {D : Type u}
    [Category.{0} D] {K J : Type} [SmallCategory K] [SmallCategory J] {χ : D ⥤ I}
    {F : I ⥤ SSet.{u}} (Φ : PartialSection (nerveProj χ) F fun {_} _ ↦ True) (f : J ⥤ K)
    (G : Fin 2 × K ⥤ D) {c : I} (β : G ⋙ χ ⟶ (Functor.const _).obj c) :
    SSet.uliftFunctor.map (nerveMap f) ▷ Δ[1] ≫ Canon.nerveCylinder K ≫
        sectionDiagram χ Φ G β =
      Canon.nerveCylinder J ≫ sectionDiagram χ Φ ((𝟭 (Fin 2)).prod f ⋙ G)
        (Functor.whiskerLeft ((𝟭 (Fin 2)).prod f) β) :=
  rfl

/-- Colimit cylinders constant at the end restrict along homotopy final functors. -/
theorem isColimitCylinder_nerveMap_iff {A L : Type} [SmallCategory A] [SmallCategory L]
    (f : A ⥤ L) (hf : ∀ l, Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow l f))))
    {Y : SSet.{u}} [SSet.Quasicategory Y]
    {k : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (hk : SSet.ι₁ ≫ k = SSet.const z) :
    SSet.IsColimitCylinder (SSet.uliftFunctor.{u, 0}.map (nerveMap f) ▷ Δ[1] ≫ k) z ↔
      SSet.IsColimitCylinder k z :=
  SSet.IsColimitCylinder.precomp_iff hk _
    fun H H' e ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final f hf H H' e

/-- A restriction of the cocone of a section on a slice ends at the value at the vertex. -/
theorem ι₁_comp_whiskerRight_sliceCocone {I : Type} [SmallCategory I] {X K : SSet.{u}}
    {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}} {P : X _⦋0⦌ → Prop}
    (Φ : PartialSection p F fun {_} _ ↦ True) (v : X _⦋0⦌) {c : I} (h : vertexObj p v ⟶ c)
    (i : K ⟶ (slice P v : SSet.{u})) :
    SSet.ι₁ ≫ (i ▷ Δ[1] ≫ sliceCocone p Φ v h) = SSet.const (vertexValue p Φ v h) := by
  rw [SSet.ι₁_comp_assoc, ι₁_comp_sliceCocone, SSet.comp_const]

variable {I : Type} [SmallCategory I] {D : Type u} [Category.{0} D] (χ : D ⥤ I)
  {F : I ⥤ SSet.{u}} {K A : Type} [SmallCategory K] [SmallCategory A] (ι : K ⥤ D) [ι.Full]
  [ι.Faithful]

/-- The cocone of a section on the slice over an object on the image of a fully faithful functor,
injective on objects, is a colimit exactly when it is one on a final part of the comma
category. -/
theorem isColimitCylinder_sliceCocone_iff_of_final
    {P : (nerve D : SSet.{u}) _⦋0⦌ → Prop} (hP : ∀ k, P (ComposableArrows.mk₀ (ι.obj k)))
    (hι : Function.Injective ι.obj) (hP' : ∀ v, P v → ∃ k, v = ComposableArrows.mk₀ (ι.obj k))
    {d : D} (f : A ⥤ CostructuredArrow ι d)
    (hf : ∀ l, Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow l f))))
    (Φ : PartialSection (nerveProj χ) F fun {_} _ ↦ True) {c : I} [SSet.Quasicategory (F.obj c)]
    (h : χ.obj d ⟶ c) :
    SSet.IsColimitCylinder (sliceCocone (nerveProj χ) (P := P) Φ (ComposableArrows.mk₀ d) h)
        (vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ d) h) ↔
      SSet.IsColimitCylinder
        (Canon.nerveCylinder.{u} A ≫ sectionDiagram χ Φ ((𝟭 (Fin 2)).prod f ⋙ commaCylinder ι d)
          (Functor.whiskerLeft ((𝟭 (Fin 2)).prod f) (commaLeg χ ι d h)))
        (vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ d) h) := by
  have : IsIso (commaToSlice ι d P hP) := isIso_commaToSlice ι d P hP hι hP'
  let k := Canon.nerveCylinder.{u} (CostructuredArrow ι d) ≫
    sectionDiagram χ Φ (commaCylinder ι d) (commaLeg χ ι d h)
  let z := vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ d : (nerve D : SSet.{u}) _⦋0⦌) h
  have ek := commaToSlice_sliceCocone χ Φ ι d P hP h
  have hk₀ := ι₁_comp_whiskerRight_sliceCocone (P := P) Φ
    (ComposableArrows.mk₀ d : (nerve D : SSet.{u}) _⦋0⦌) h (commaToSlice ι d P hP)
  have hk : SSet.ι₁ ≫ k = SSet.const z :=
    Eq.mp (congrArg (fun k' ↦ SSet.ι₁ ≫ k' = SSet.const z) ek) hk₀
  have e₁ : SSet.IsColimitCylinder
        (commaToSlice ι d P hP ▷ Δ[1] ≫
          sliceCocone (nerveProj χ) (P := P) Φ (ComposableArrows.mk₀ d) h) z ↔
      SSet.IsColimitCylinder k z :=
    Iff.of_eq (congrArg (fun k' ↦ SSet.IsColimitCylinder k' z) ek)
  have e₂ := isColimitCylinder_nerveMap_iff f hf hk
  have e₃ := whiskerRight_nerveCylinder_sectionDiagram Φ f (commaCylinder ι d) (commaLeg χ ι d h)
  exact (isColimitCylinder_precomp_isIso_iff (commaToSlice ι d P hP)).symm.trans
    (e₁.trans (e₂.symm.trans (Iff.of_eq (congrArg (fun k' ↦ SSet.IsColimitCylinder k' z) e₃))))

end Canon.RelativeExtension

end
