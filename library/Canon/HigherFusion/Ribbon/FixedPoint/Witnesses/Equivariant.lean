/-
Ribbon categories as rigid braided categories with equivariant calculi.
-/
import Canon.HigherFusion.Ribbon.Calculus
import Canon.HigherFusion.Ribbon.FixedPoint
import Canon.Lemmas.FurtherTheory.RibbonTurns.Equivariant
import Canon.Lemmas.HigherCat.IdentityCompletion

/-!
# Fixed points of the turns

A triple simplicial space underlies a ribbon (∞,1)-category exactly when it presents a rigid
braided monoidal (∞,1)-category that has a graphical calculus with an equivariance for the turns
of the frames: the homotopy fixed points in the sense of equivariant maps.

## Main results

* `FurtherTheory.RibbonTurns.exists_ribbonCategory_extend`: from an equivariant calculus.
* `FurtherTheory.RibbonTurns.exists_ribbonCategory_iff`: the characterisation.
* `FurtherTheory.RibbonTurns.extend_ofExtension`: the extension is determined by the equivariance.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

noncomputable section

namespace FurtherTheory.RibbonTurns

/-- An equivariant calculus of a complete rigid braided category gives a ribbon category with
these values, on which the turns act as prescribed. -/
theorem exists_ribbonCategory_extend {Y : NUpleSimplicialSpace.{0} 3} (hY : IsKMonoidal 2 0 Y)
    (ha : HasAdjoints Y) (Γ : FramedPictureKanExtension Y) (E : Equivariance Γ.G) :
    ∃ D : RibbonCategory, D.Y = Y ∧ D.G = E.extend ∧
      FramedPictureCell.incl.op ⋙ D.G = Γ.G := by
  refine ⟨{ Y := Y
            isPresentation := ⟨hY.1.1, hY.2 1 rfl, Y, 𝟙 Y, isDwyerKanEquivalence_id_hom Y, hY, ha⟩
            G := E.extend
            kanComplex := fun _ => Γ.kanComplex _
            comparison := ?_
            isWeakEquivalence_comparison := ?_
            isKMonoidal := hY
            isComplete := hY.1.2.2.1 (Fin.last 2) le_rfl
            hasAdjoints := ha
            isRightKanExtension := ?_ }, rfl, rfl, E.incl_comp_extend⟩
  · exact E.incl_comp_extend.symm.rec (motive := fun H _ =>
      (coherentNat (BoxCell.toFramed.op ⋙ H) (BoxCell.toIndex.op ⋙ Y)) _⦋0⦌) Γ.comparison
  · intro J
    have key : ∀ (H : FramedPictureCellᵒᵖ ⥤ SSet.{0}) (e : Γ.G = H),
        IsWeakEquivalence (coherentNat.component (e.rec (motive := fun H _ =>
          (coherentNat (BoxCell.toFramed.op ⋙ H) (BoxCell.toIndex.op ⋙ Y)) _⦋0⦌) Γ.comparison)
            J) := by
      rintro H rfl
      exact Γ.isWeakEquivalence_comparison J
    exact key _ E.incl_comp_extend.symm
  · exact E.incl_comp_extend.symm ▸ Γ.isRightKanExtension

/-- **A ribbon category is a rigid braided category with a calculus equivariant for the turns.** -/
theorem exists_ribbonCategory_iff (Y : NUpleSimplicialSpace.{0} 3) :
    (∃ D : RibbonCategory, D.Y = Y) ↔ IsKMonoidal 2 0 Y ∧ HasAdjoints Y ∧
      ∃ Γ : FramedPictureKanExtension Y, Nonempty (Equivariance Γ.G) := by
  refine ⟨?_, fun ⟨hY, ha, Γ, ⟨E⟩⟩ => ?_⟩
  · rintro ⟨D, rfl⟩
    exact ⟨D.isKMonoidal, D.hasAdjoints, ⟨FramedPictureCell.incl.op ⋙ D.G, fun _ => D.kanComplex _,
      D.comparison, D.isWeakEquivalence_comparison, D.isRightKanExtension⟩,
      ⟨Equivariance.ofExtension D.G⟩⟩
  · obtain ⟨D, hD, -, -⟩ := exists_ribbonCategory_extend hY ha Γ E
    exact ⟨D, hD⟩

/-- An extension is the diagram of its own equivariance. -/
theorem extend_ofExtension (G : PictureCellᵒᵖ ⥤ SSet.{0}) :
    (Equivariance.ofExtension G).extend = G :=
  extension_ext (fun _ => rfl)
    (fun g hg => ((Equivariance.ofExtension G).mapPicture_framed g hg).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    fun J p => ((Equivariance.ofExtension G).mapPicture_turn J p).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end FurtherTheory.RibbonTurns

end
