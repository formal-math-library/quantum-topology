/-
Transformations out of factorization homology functors of surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Extension.Disks
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Extension.Surfaces
import Canon.FactorizationHomology.SurfaceHomologyFunctor

/-!
# Transformations out of factorization homology functors

A factorization homology functor with coefficients in an algebra over the disks has a
transformation over finite pointed sets to every map that restricts to the algebra on the disks,
invertible on the disks.

## Main results

* `FactorizationHomology.Bridge.exists_transformation_of_coefficients`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension

namespace FactorizationHomology.Bridge

noncomputable section

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A factorization homology functor with coefficients in `A` has a transformation to every map
that restricts to `A` on the disks, invertible on the disks, as soon as `A` has a symmetric
monoidal extension with colimit cocones and left Kan extensions at single surfaces have colimit
cocones there. -/
theorem exists_transformation_of_coefficients [hq : IsSymmetricMonoidal q]
    {A : (Disk2Op.{u} s false : SSet.{u + 1}) ⟶ V}
    {l : ((Mfld2Op.{u} s).1.fullSubcomplex_o (Mfld2Op.IsDisksVertex s) : SSet.{u + 1}) ⟶
      elements q}
    (hl : l ≫ elementsBase q =
      ((Mfld2Op.{u} s).1.fullSubcomplex_o (Mfld2Op.IsDisksVertex s)).ι ≫ (Mfld2Op.{u} s).2)
    (hlA : AreNaturallyEquivalentOver q (l ≫ elementsToTotal q) (Mfld2Op.disksVertexMap s A))
    (Φ : PartialSection ((Mfld2Op.{u} s).2 ≫ toSegalNerve)
      (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {_} _ => True)
    (hΦ : ∀ (c : SegalGamma) {m : SimplexCategoryᵒᵖ}
      (y : (over ((Mfld2Op.{u} s).2 ≫ toSegalNerve) c : SSet.{u + 1}).obj m)
      (h : under y ∈
        ((Mfld2Op.{u} s).1.fullSubcomplex_o (Mfld2Op.IsDisksVertex s)).obj m),
        Φ.val c y trivial = (liftPartialSection (Mfld2Op.{u} s).2 l hl).val c y h)
    (hΦc : ∀ x : (Mfld2Op.{u} s).1 _⦋0⦌, ¬ Mfld2Op.IsDisksVertex s x →
      ∀ (c : SegalGamma) (h : vertexObj ((Mfld2Op.{u} s).2 ≫ toSegalNerve) x ⟶ c),
        SSet.IsColimitCylinder (sliceCocone _ (P := Mfld2Op.IsDisksVertex s) Φ x h)
          (vertexValue _ Φ x h))
    {g : (Mfld2Op.{u} s).1 ⟶ elements q}
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (mapOfSection Φ))
    (hgT : IsSymMonFunctor (Mfld2Op.{u} s).2 q (g ≫ elementsToTotal q))
    (hsingle : ∀ (b : (Mfld2Op.{u} s).1 ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
        (Mfld2Op.{u} s).2) (M : Surface.{u} s),
      IsLeftKanExtendedAt q (Mfld2Op.{u} s).2 (Disk2Op.{u} s false) (b ≫ elementsToTotal q)
        (Mfld2Op.vertex M) →
      HasSectionColimit (Mfld2Op.IsDisksVertex s) b hb (Mfld2Op.pt M))
    {F G : (Mfld2Op.{u} s).1 ⟶ V}
    (hF : IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F)
    (hG : G ≫ q = (Mfld2Op.{u} s).2)
    (hGA : AreNaturallyEquivalentOver q ((Disk2Op.{u} s false).ι ≫ G) A) :
    ∃ h : (Mfld2Op.{u} s).1 ⊗ Δ[1] ⟶ V, ι₀ ≫ h = F ∧ ι₁ ≫ h = G ∧
      h ≫ q = fst _ _ ≫ (Mfld2Op.{u} s).2 ∧
      ∀ x, Mfld2Op.IsDisksVertex s x → IsEquivalenceEdge_o (Edge.mk' (track h x)) := by
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  exact exists_transformation_of_disks hl Φ hΦ hΦc hg hgT hsingle hF.1 hF.2.1 hG
    ((Mfld2Op.areNaturallyEquivalentOver_disksVertex hF.2.2).trans_of_nerve
      (AreNaturallyEquivalentOver.symm_of_nerve hlA))
    ((Mfld2Op.areNaturallyEquivalentOver_disksVertex hGA).trans_of_nerve
      (AreNaturallyEquivalentOver.symm_of_nerve hlA))

end

end FactorizationHomology.Bridge
