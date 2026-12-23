import Canon.Bridge.Proofs.FactorizationHomology.Agree.Along
import Canon.Bridge.Proofs.FactorizationHomology.Agree.FinalSlices
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Total
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence

/-!
# Colimit cocones on slices along final maps

A map over the nerve which is an equivalence on maps out of the vertices with a property into
them and into a vertex, and essentially surjective between these vertices, preserves and reflects
colimit cocones on the slice over that vertex.

## Main results

* `Canon.RelativeExtension.isColimitCylinder_sliceCocone_along_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I] {X₀ Z₀ : SSet.{0}} {f : X₀ ⟶ Z₀}
  {r : Z₀ ⟶ CategoryTheory.nerve I} {F : I ⥤ SSet.{u}} {P : X₀ _⦋0⦌ → Prop}
  {Q : Z₀ _⦋0⦌ → Prop}

/-- A colimit cylinder restricts along an isomorphism to one, and conversely. -/
theorem isColimitCylinder_precomp_isIso_iff {K B Y : SSet.{u}} [SSet.Quasicategory Y] (q : K ⟶ B)
    [IsIso q] {k : B ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌} :
    SSet.IsColimitCylinder (q ▷ Δ[1] ≫ k) z ↔ SSet.IsColimitCylinder k z := by
  refine ⟨fun h ↦ ?_, isColimitCylinder_precomp_of_isIso q⟩
  have h' := isColimitCylinder_precomp_of_isIso (inv q) h
  rwa [← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp] at h'

variable [SSet.Quasicategory X₀] [SSet.Quasicategory Z₀] {x : X₀ _⦋0⦌} {c : I}
  [SSet.Quasicategory (F.obj c)]

/-- The cocone of a section on a part of a slice is a colimit exactly when that of the section
downstairs is one on the part over the image. -/
theorem isColimitCylinder_sliceCocone_along_iff (hPQ : ∀ a, P a → Q (f.app _ a))
    (hf : ∀ (a : (Δ[0] : SSet.{0}) ⟶ X₀) (b : X₀ _⦋0⦌), P (SSet.yonedaEquiv a) → P b →
      Canon.IsWeakEquivalence (SSet.fibreMap f a b))
    (hx : ∀ a : (Δ[0] : SSet.{0}) ⟶ X₀, P (SSet.yonedaEquiv a) →
      Canon.IsWeakEquivalence (SSet.fibreMap f a x))
    (hs : ∀ q, Q q → ∃ (a : X₀ _⦋0⦌) (e : SSet.Edge q (f.app _ a)),
      P a ∧ SSet.IsEquivalenceEdge_o e)
    {Ψ : PartialSection (upMap.{u} (f ≫ r)) F fun {_} _ ↦ True}
    (Φ : PartialSection (upMap.{u} r) F fun {_} _ ↦ True)
    (hval : ∀ {m : SimplexCategoryᵒᵖ} (y : (over (upMap.{u} (f ≫ r)) c : SSet.{u}).obj m),
      Ψ.val c y trivial = Φ.val c ((overAlong f r c).app m y) trivial)
    (h : vertexObj (upMap.{u} (f ≫ r)) ⟨x⟩ ⟶ c) :
    SSet.IsColimitCylinder
        (sliceCocone (upMap.{u} (f ≫ r)) (P := fun v ↦ P v.down) Ψ ⟨x⟩ h)
        (vertexValue (upMap.{u} (f ≫ r)) Ψ ⟨x⟩ h) ↔
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u} r) (P := fun v ↦ Q v.down) Φ ⟨f.app _ x⟩ h)
        (vertexValue (upMap.{u} r) Φ ⟨f.app _ x⟩ h) := by
  have : IsIso (sliceUp.{u} P x) := isIso_sliceUp P x
  have : IsIso (sliceUp.{u} Q (f.app _ x)) := isIso_sliceUp Q _
  have e : sliceUp.{u} P x ▷ Δ[1] ≫
      sliceCocone (upMap.{u} (f ≫ r)) (P := fun v ↦ P v.down) Ψ ⟨x⟩ h =
        SSet.uliftFunctor.{u, 0}.map (SSet.sliceMapOn f hPQ x) ▷ Δ[1] ≫
          sliceUp.{u} Q (f.app _ x) ▷ Δ[1] ≫
            sliceCocone (upMap.{u} r) (P := fun v ↦ Q v.down) Φ ⟨f.app _ x⟩ h := by
    rw [← comp_whiskerRight_assoc]
    exact sliceCocone_along (x := ⟨x⟩) h (sliceUp.{u} P x)
      (SSet.uliftFunctor.{u, 0}.map (SSet.sliceMapOn f hPQ x) ≫ sliceUp.{u} Q (f.app _ x))
      (fun _ _ ↦ rfl) Ψ Φ fun _ _ ↦ hval _
  have hk : SSet.ι₁ ≫ sliceUp.{u} Q (f.app _ x) ▷ Δ[1] ≫
      sliceCocone (upMap.{u} r) (P := fun v ↦ Q v.down) Φ ⟨f.app _ x⟩ h =
        SSet.const (vertexValue (upMap.{u} r) Φ ⟨f.app _ x⟩ h) := by
    refine (SSet.ι₁_comp_assoc _ _).trans ?_
    exact (congrArg (sliceUp.{u} Q (f.app _ x) ≫ ·)
      (ι₁_comp_sliceCocone (p := upMap.{u} r) (P := fun v ↦ Q v.down) Φ ⟨f.app _ x⟩ h)).trans
        (SSet.comp_const _ _)
  have hv : vertexValue (upMap.{u} (f ≫ r)) Ψ ⟨x⟩ h =
      vertexValue (upMap.{u} r) Φ ⟨f.app _ x⟩ h :=
    hval _
  refine (isColimitCylinder_precomp_isIso_iff (sliceUp.{u} P x)).symm.trans ?_
  refine (iff_of_eq (congrArg₂ SSet.IsColimitCylinder e hv)).trans ?_
  exact (SSet.IsColimitCylinder.precomp_sliceMapOn_iff hPQ hf hx hs hk).trans
    (isColimitCylinder_precomp_isIso_iff (sliceUp.{u} Q (f.app _ x)))

end Canon.RelativeExtension
