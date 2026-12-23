/-
Transformations out of left Kan extensions from disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.Setup
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Extension.Transformation
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.DecompositionClosed
import Canon.Bridge.Proofs.InfinityCat.LeftKanExtensionInvariant
import Canon.Bridge.Proofs.InfinityCat.Rectification.TransformationInvertible
import Canon.FactorizationHomology.SurfaceHomology

/-!
# Transformations out of left Kan extensions from disks

Let an extension from the families of disks with colimit cocones at the other families of
surfaces be symmetric monoidal.  Then it is equivalent to every symmetric monoidal left Kan
extension from disks with the same restriction, since the transformation to this is invertible at
the single surfaces and so at their families.  So a symmetric monoidal left Kan extension from
disks has a transformation, over finite pointed sets, to every map that is equivalent to it on
the disks, invertible on the disks.

## Main results

* `FactorizationHomology.Bridge.exists_transformation_of_disks`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension

namespace FactorizationHomology.Bridge

noncomputable section

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A symmetric monoidal left Kan extension from disks has a transformation over finite pointed
sets to every map equivalent to it on the disks, invertible on the disks, as soon as there is a
symmetric monoidal extension of the restriction with colimit cocones and left Kan extensions at
single surfaces have colimit cocones there. -/
theorem exists_transformation_of_disks [hq : IsSymmetricMonoidal q]
    {l : ((Mfld2Op.{u} s).1.fullSubcomplex_o (Mfld2Op.IsDisksVertex s) : SSet.{u + 1}) ⟶
      elements q}
    (hl : l ≫ elementsBase q =
      ((Mfld2Op.{u} s).1.fullSubcomplex_o (Mfld2Op.IsDisksVertex s)).ι ≫ (Mfld2Op.{u} s).2)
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
    {F G : (Mfld2Op.{u} s).1 ⟶ V} (hF : IsSymMonFunctor (Mfld2Op.{u} s).2 q F)
    (hFk : IsLeftKanExtendedFromDisk2.{u, u} s false q F) (hG : G ≫ q = (Mfld2Op.{u} s).2)
    (αF : AreNaturallyEquivalentOver q
      (((Mfld2Op.{u} s).1.fullSubcomplex_o (Mfld2Op.IsDisksVertex s)).ι ≫ F)
      (l ≫ elementsToTotal q))
    (αG : AreNaturallyEquivalentOver q
      (((Mfld2Op.{u} s).1.fullSubcomplex_o (Mfld2Op.IsDisksVertex s)).ι ≫ G)
      (l ≫ elementsToTotal q)) :
    ∃ h : (Mfld2Op.{u} s).1 ⊗ Δ[1] ⟶ V, ι₀ ≫ h = F ∧ ι₁ ≫ h = G ∧
      h ≫ q = fst _ _ ≫ (Mfld2Op.{u} s).2 ∧
      ∀ x, Mfld2Op.IsDisksVertex s x → IsEquivalenceEdge_o (Edge.mk' (track h x)) := by
  have := Mfld2Op.quasicategory.{u} s
  have hc := hq.isCoCartesianFibration
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hc.1
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  obtain ⟨H, H₀, H₁, Hq, bF, hbF, ebF, Hi⟩ :=
    exists_transformation_of_extension hq hl Φ hΦ hΦc hg hF.1 αF
  obtain ⟨K, K₀, K₁, Kq, _, _, _, Ki⟩ :=
    exists_transformation_of_extension hq hl Φ hΦ hΦc hg hG αG
  have hbase : ∀ {X : (Mfld2Op.{u} s).1 ⟶ V}, AreNaturallyEquivalentOver q F X →
      ∀ M : Surface.{u} s, IsLeftKanExtendedAt q (Mfld2Op.{u} s).2 (Disk2Op.{u} s false) X
        (Mfld2Op.vertex M) := fun e M =>
    (hFk M inferInstance).of_areNaturallyEquivalentOver hF.1 e
  have hHpt : ∀ M : Surface.{u} s, IsEquivalenceEdge_o (Edge.mk' (track H (Mfld2Op.pt M))) :=
    fun M => Hi _ fun _ => hsingle bF hbF M
      (hbase (AreNaturallyEquivalentOver.symm_of_nerve ebF) M)
  have hHall : IsInvertibleTransformation H :=
    (isInvertibleTransformation_iff_edges H).2 fun S => by
      rw [← OperadicNerve.vertex_family S]
      exact isEquivalenceEdge_track_vertex hgT hF H₀ H₁ Hq _ fun i => hHpt _
  obtain ⟨h, h₀, h₁, hb, hi⟩ :=
    exists_transformation_between H K (H₀.trans K₀.symm) H₁ K₁ Hq Kq hHall
  exact ⟨h, h₀, h₁, hb, fun x hx => hi x (Ki x fun n => absurd hx n)⟩

end

end FactorizationHomology.Bridge
