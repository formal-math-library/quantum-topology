/-
Extensions from a part on some vertices, compared with the other maps of the same restriction.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.SliceTerminal
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Extension.Transformation
import Canon.Bridge.Proofs.InfinityCat.Rectification.ExtensionAlong
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionInvariance
import Canon.Bridge.Proofs.InfinityCat.Rectification.SliceValues

/-!
# Extensions compared with the other maps of the same restriction

Let `π : X ⟶ N(Fin_*)` be a quasicategory over finite pointed sets, `W` its part on some of the
vertices and `F : X ⟶ V` a map over finite pointed sets.  If the restriction of `F` to `W` has
colimits at the other vertices, it extends to a map whose section has colimit cocones everywhere
and which has a transformation to `F` that is invertible on `W`.

## Main results

* `HomologyTheories.hasSectionColimit_of_extension`
* `HomologyTheories.areNaturallyEquivalentOver_restrict_extension`
* `HomologyTheories.exists_transformation_from_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension
open FactorizationHomology.Bridge (HasSectionColimit exists_transformation_of_extension)

namespace HomologyTheories

noncomputable section

variable {X V : SSet.{u}} {q : V ⟶ NFin.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop}

/-- A map that is equivalent to the one given by a section with colimit cocones at the vertices
outside a part on some vertices has a section with colimit cocones at all vertices. -/
theorem hasSectionColimit_of_extension (hq : IsSymmetricMonoidal q)
    (Φ : PartialSection (π ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ straighten q)
      fun {_} _ => True)
    (hΦc : ∀ x : X _⦋0⦌, ¬ P x → ∀ (c : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone _ (P := P) Φ x h) (vertexValue _ Φ x h))
    {g : X ⟶ elements q}
    (hb : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π)
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (mapOfSection Φ)) (x : X _⦋0⦌) :
    HasSectionColimit P g hb x := by
  have hF : ∀ i, SSet.Quasicategory ((straighten q).obj i) := fun _ =>
    quasicategory_straightenObj hq.isCoCartesianFibration _
  refine (isColimitCylinder_sliceCocone_iff_of_areNaturallyEquivalentOver hF hb
    (mapOfSection_base Φ) hg x (𝟙 _)).2 ?_
  by_cases hx : P x
  · have : SSet.Quasicategory ((FinPtd.ofSegal.{u} ⋙ straighten q).obj
        (vertexObj (π ≫ toSegalNerve) x)) := hF _
    exact isColimitCylinder_sliceCocone_of_prop _ hx (𝟙 _)
  have hval : ∀ {c : SegalGamma} {m : SimplexCategoryᵒᵖ}
      (y : (Canon.RelativeExtension.over (π ≫ toSegalNerve) c : SSet.{u}).obj m),
      (sectionOfMap (mapOfSection Φ) (mapOfSection_base Φ)).val c y trivial =
        Φ.val c y trivial := fun y => sectionOfMap_mapOfSection_val Φ y
  refine (congrArg₂ SSet.IsColimitCylinder ?_ ?_).mpr (hΦc x hx _ (𝟙 _))
  · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => hval _
  · exact hval _

/-- A map given by an extension of a lift on the part on some vertices is, on that part, equivalent
over finite pointed sets to the map of the lift. -/
theorem areNaturallyEquivalentOver_restrict_extension (hq : IsSymmetricMonoidal q)
    {l : (X.fullSubcomplex_o P : SSet.{u}) ⟶ elements q}
    (hl : l ≫ elementsBase q = (X.fullSubcomplex_o P).ι ≫ π)
    (Φ : PartialSection (π ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ straighten q)
      fun {_} _ => True)
    (hΦ : ∀ (c : SegalGamma) {m : SimplexCategoryᵒᵖ}
      (y : (over (π ≫ toSegalNerve) c : SSet.{u}).obj m)
      (h : under y ∈ (X.fullSubcomplex_o P).obj m),
        Φ.val c y trivial = (liftPartialSection π l hl).val c y h)
    {g : X ⟶ elements q}
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (mapOfSection Φ)) :
    AreNaturallyEquivalentOver q ((X.fullSubcomplex_o P).ι ≫ g ≫ elementsToTotal q)
      (l ≫ elementsToTotal q) := by
  have := quasicategory_relativeNerve_finPtd (straighten q) fun _ =>
    quasicategory_straightenObj hq.isCoCartesianFibration _
  rw [← Category.assoc]
  refine areNaturallyEquivalentOver_of_lifts hq ?_
  have e : (X.fullSubcomplex_o P).ι ≫ mapOfSection Φ = l ≫ elementsToRelativeNerve q := by
    rw [mapOfSection, ← Category.assoc, PartialSection.ι_toMap Φ (liftToRelative l)
      (fun σ ↦ base_liftToRelative π hl σ) hΦ]
    simp [liftToRelative]
  have h : AreNaturallyEquivalentOver _ _ ((X.fullSubcomplex_o P).ι ≫ mapOfSection Φ) :=
    hg.precomp_of_quasicategory (X.fullSubcomplex_o P).ι
  rwa [e, ← Category.assoc] at h

/-- A map over finite pointed sets whose restriction to the part on some vertices has colimits at
the other vertices receives, from a map whose section has colimit cocones at every vertex and
whose restriction is equivalent to its own, a transformation over finite pointed sets that is
invertible on the part. -/
theorem exists_transformation_from_extension [Quasicategory X] (hq : IsSymmetricMonoidal q)
    (hcol : ∀ (l : (X.fullSubcomplex_o P : SSet.{u}) ⟶ elements q)
      (hl : l ≫ elementsBase q = (X.fullSubcomplex_o P).ι ≫ π) (x : X _⦋0⦌), ¬ P x →
      ∃ (k : (Canon.RelativeExtension.slice P x : SSet.{u}) ⊗ Δ[1] ⟶
          (straighten q).obj (FinPtd.ofSegal.obj (vertexObj (π ≫ toSegalNerve) x)))
        (z : ((straighten q).obj (FinPtd.ofSegal.obj (vertexObj (π ≫ toSegalNerve) x))) _⦋0⦌),
        SSet.ι₀ ≫ k = sliceDiagram _ (liftPartialSection π l hl) x (𝟙 _) ∧
          ∀ (c : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) x ⟶ c),
            SSet.IsColimitCylinder (k ≫ (straighten q).map (FinPtd.ofSegal.map h))
              (((straighten q).map (FinPtd.ofSegal.map h)).app _ z))
    {F : X ⟶ V} (hF : F ≫ q = π) :
    ∃ (g : X ⟶ elements q)
      (hb : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π),
      (∀ x, HasSectionColimit P g hb x) ∧
      AreNaturallyEquivalentOver q ((X.fullSubcomplex_o P).ι ≫ g ≫ elementsToTotal q)
        ((X.fullSubcomplex_o P).ι ≫ F) ∧
      ∃ h : X ⊗ Δ[1] ⟶ V, ι₀ ≫ h = g ≫ elementsToTotal q ∧ ι₁ ≫ h = F ∧
        h ≫ q = fst _ _ ≫ π ∧ ∀ x, P x → IsEquivalenceEdge_o (Edge.mk' (track h x)) := by
  let W := X.fullSubcomplex_o P
  have hc := hq.isCoCartesianFibration
  have hG : ∀ i, Quasicategory ((straighten q).obj i) := fun _ => quasicategory_straightenObj hc _
  have := quasicategory_relativeNerve_finPtd (straighten q) hG
  have := quasicategory_elements (I := FinPtd.{u}) hc
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hc.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  obtain ⟨l, hl, Φ, g, hΦ, hΦc, hgq, hg, hgF⟩ := exists_extension_over hq (W.ι ≫ F)
    (by rw [Category.assoc, hF]) fun l hl _ x hx => hcol l hl x hx
  have hRb : elementsToRelativeNerve q ≫ relativeNerveBase (straighten q) = elementsBase q :=
    elementsToRelativeNerve_base (I := FinPtd.{u})
  have hb : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π := by
    exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (hRb.trans
      (elementsToTotal_comp (I := FinPtd.{u}) (p := q)).symm)).trans
        ((Category.assoc _ _ _).symm.trans hgq))
  obtain ⟨h, h₀, h₁, hhq, _, _, _, hi⟩ := exists_transformation_of_extension hq hl Φ hΦ hΦc hg hF
    ((AreNaturallyEquivalentOver.symm_of_nerve hgF).trans_of_nerve
      (areNaturallyEquivalentOver_restrict_extension hq hl Φ hΦ hg))
  exact ⟨g, hb, hasSectionColimit_of_extension hq Φ hΦc hb hg, hgF, h, h₀, h₁, hhq,
    fun x hx => hi x fun n => absurd hx n⟩

end

end HomologyTheories
