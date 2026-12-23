/-
Homology theories are determined by their values on disks, where the disks detect invertibility.
-/
import Canon.HomologyTheories.Proofs.Parametrised.ExtensionComparison
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Tracks
import Canon.FactorizationHomology.DiskOperad
import Canon.FactorizationHomology.Excision
import Canon.HomologyTheories.Proofs.KanExtension.Invariance
import Canon.HomologyTheories.Proofs.KanExtension.SectionColimit
import Canon.HomologyTheories.Proofs.Model.DiskVertex
import Canon.HomologyTheories.Proofs.Model.Members
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.FactorizationHomology.KanExtension
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# Excisive functors determined by the disks

Suppose that the disks detect invertibility: a transformation between excisive functors that is
invertible at the disks is invertible at every manifold.  An excisive functor `F` receives a
transformation from the extension of its restriction to the disks, invertible at the disks.  If
this extension is excisive, the transformation is invertible at every manifold and so at every
family, so that `F` is equivalent to it.

## Main results

* `HomologyTheories.DisksDetectInvertible`
* `HomologyTheories.exists_extension_equivalentOver_of_isExcisive`
* `HomologyTheories.leftKanExtendedFromDisks_of_isExcisive`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification FactorizationHomology
open Canon (SegalGamma)
open Canon.RelativeExtension
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace HomologyTheories

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

variable (n q) in
/-- The disks detect invertibility: a transformation over finite pointed sets between excisive
functors on `n`-manifolds that is invertible at the disks is invertible at every manifold. -/
def DisksDetectInvertible [IsSymmetricMonoidal q] : Prop :=
  ∀ ⦃F G : MfldOp.{u} n ⟶ V⦄ ⦃h : MfldOp.{u} n ⊗ Δ[1] ⟶ V⦄,
    IsExcisive n q F → IsExcisive n q G → ι₀ ≫ h = F → ι₁ ≫ h = G →
      h ≫ q = fst _ _ ≫ MfldOp.proj n →
      (∀ x ∈ (DiskOp.{u} n).obj (op ⦋0⦌), IsEquivalenceEdge_o (Edge.mk' (track h x))) →
        ∀ M : Mfld.{u} n, IsEquivalenceEdge_o (Edge.mk' (track h (MfldOp.pt M)))

variable [hq : IsSymmetricMonoidal q]

/-- An excisive functor is equivalent over finite pointed sets to the extension of its restriction
to the disks, as soon as the disks detect invertibility and the extension is excisive. -/
theorem exists_extension_equivalentOver_of_isExcisive
    (hdetect : DisksDetectInvertible n q)
    (hcol : ∀ (l : ((MfldOp.{u} n).fullSubcomplex_o (IsDiskVertex n) : SSet.{u + 1}) ⟶
        elements q)
      (hl : l ≫ elementsBase q =
        ((MfldOp.{u} n).fullSubcomplex_o (IsDiskVertex n)).ι ≫ MfldOp.proj n)
      (x : (MfldOp.{u} n) _⦋0⦌), ¬ IsDiskVertex n x →
      ∃ (k : (Canon.RelativeExtension.slice (IsDiskVertex n) x : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (straighten q).obj (FinPtd.ofSegal.obj (vertexObj (MfldOp.proj n ≫ toSegalNerve) x)))
        (z : ((straighten q).obj
          (FinPtd.ofSegal.obj (vertexObj (MfldOp.proj n ≫ toSegalNerve) x))) _⦋0⦌),
        SSet.ι₀ ≫ k = sliceDiagram _ (liftPartialSection (MfldOp.proj n) l hl) x (𝟙 _) ∧
          ∀ (c : SegalGamma) (h : vertexObj (MfldOp.proj n ≫ toSegalNerve) x ⟶ c),
            SSet.IsColimitCylinder (k ≫ (straighten q).map (FinPtd.ofSegal.map h))
              (((straighten q).map (FinPtd.ofSegal.map h)).app _ z))
    {F : MfldOp.{u} n ⟶ V} (hF : IsExcisive n q F)
    (hexc : ∀ (b : MfldOp.{u} n ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n),
      (∀ x, HasSectionColimit (IsDiskVertex n) b hb x) →
      AreNaturallyEquivalentOver q ((DiskOp.{u} n).ι ≫ b ≫ elementsToTotal q)
        ((DiskOp.{u} n).ι ≫ F) →
      IsExcisive n q (b ≫ elementsToTotal q)) :
    ∃ (b : MfldOp.{u} n ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n),
      (∀ x, HasSectionColimit (IsDiskVertex n) b hb x) ∧
      AreNaturallyEquivalentOver q ((DiskOp.{u} n).ι ≫ b ≫ elementsToTotal q)
        ((DiskOp.{u} n).ι ≫ F) ∧
      AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) F := by
  have key : ∀ {W : (MfldOp.{u} n).Subcomplex}, W = DiskOp n → ∀ {A B : MfldOp.{u} n ⟶ V},
      AreNaturallyEquivalentOver q (W.ι ≫ A) (W.ι ≫ B) →
        AreNaturallyEquivalentOver q ((DiskOp.{u} n).ι ≫ A) ((DiskOp.{u} n).ι ≫ B) := by
    rintro W rfl A B e
    exact e
  obtain ⟨b, hb, hcolb, hres, h, h₀, h₁, hhq, hi⟩ :=
    exists_transformation_from_extension (X := MfldOp.{u} n) hq hcol hF.1.1
  have hres' := key (fullSubcomplex_isDiskVertex n) hres
  have hG := hexc b hb hcolb hres'
  refine ⟨b, hb, hcolb, hres', ?_⟩
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hpt : ∀ M : Mfld.{u} n, IsEquivalenceEdge_o (Edge.mk' (track h (MfldOp.pt M))) :=
    hdetect hG hF h₀ h₁ hhq fun x hx => hi x ((InfinityCat.vertex_mem_fullSubcomplex_iff x).1 hx)
  refine areNaturallyEquivalentOver_of_transformation (q := q) h h₀ h₁ ?_ ?_
  · rw [hhq, ← hG.1.1]
  · exact (isInvertibleTransformation_iff_edges h).2 fun v =>
      isEquivalenceEdge_track_vertex hG.1 hF.1 h₀ h₁ hhq v fun i => hpt _

/-- **An excisive functor is a left Kan extension from the disks**, as soon as the disks detect
invertibility and the extensions from the disks are excisive. -/
theorem leftKanExtendedFromDisks_of_isExcisive
    (hdetect : DisksDetectInvertible n q)
    (hcol : ∀ (l : ((MfldOp.{u} n).fullSubcomplex_o (IsDiskVertex n) : SSet.{u + 1}) ⟶
        elements q)
      (hl : l ≫ elementsBase q =
        ((MfldOp.{u} n).fullSubcomplex_o (IsDiskVertex n)).ι ≫ MfldOp.proj n)
      (x : (MfldOp.{u} n) _⦋0⦌), ¬ IsDiskVertex n x →
      ∃ (k : (Canon.RelativeExtension.slice (IsDiskVertex n) x : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (straighten q).obj (FinPtd.ofSegal.obj (vertexObj (MfldOp.proj n ≫ toSegalNerve) x)))
        (z : ((straighten q).obj
          (FinPtd.ofSegal.obj (vertexObj (MfldOp.proj n ≫ toSegalNerve) x))) _⦋0⦌),
        SSet.ι₀ ≫ k = sliceDiagram _ (liftPartialSection (MfldOp.proj n) l hl) x (𝟙 _) ∧
          ∀ (c : SegalGamma) (h : vertexObj (MfldOp.proj n ≫ toSegalNerve) x ⟶ c),
            SSet.IsColimitCylinder (k ≫ (straighten q).map (FinPtd.ofSegal.map h))
              (((straighten q).map (FinPtd.ofSegal.map h)).app _ z))
    {F : MfldOp.{u} n ⟶ V} (hF : IsExcisive n q F)
    (hexc : ∀ (b : MfldOp.{u} n ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n),
      (∀ x, HasSectionColimit (IsDiskVertex n) b hb x) →
      AreNaturallyEquivalentOver q ((DiskOp.{u} n).ι ≫ b ≫ elementsToTotal q)
        ((DiskOp.{u} n).ι ≫ F) →
      IsExcisive n q (b ≫ elementsToTotal q)) :
    LeftKanExtendedFromDisks n q F := by
  obtain ⟨b, hb, hcolb, -, he⟩ :=
    exists_extension_equivalentOver_of_isExcisive hdetect hcol hF hexc
  exact leftKanExtendedFromDisks_of_areNaturallyEquivalentOver
    ((leftKanExtendedFromDisks_iff_hasSectionColimit b hb).2 fun M => hcolb _) he

end HomologyTheories

end
