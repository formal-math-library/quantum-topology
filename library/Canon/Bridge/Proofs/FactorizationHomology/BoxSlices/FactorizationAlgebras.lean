/-
Factorization algebras as extensions from boxes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.ExtensionAlgebras
import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.LocalConstancy
import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.Uniqueness
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Extended
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Invariance

/-!
# Factorization algebras and extensions from boxes

Let `L` be a basis of boxes. A map equivalent over finite pointed sets to a factorization algebra on
`ℝⁿ` has colimit cocones on the boxes of `L` over every single open. So extensions from these boxes
with a parameter are equivalent to every family of factorization algebras with an equivalent
restriction to them. In particular families of factorization algebras that are equivalent on the
boxes of a basis, and constructible on them, are equivalent.

## Main results

* `FactorizationHomology.hasSectionColimit_single_of_isFactorizationAlgebra`
* `FactorizationHomology.areNaturallyEquivalentOver_boxExtension_of_isFactorizationAlgebra`
* `FactorizationHomology.areNaturallyEquivalentOver_of_boxBasis`

See more: Lurie, *Higher algebra*, 5.4.5.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open TopologicalSpace
open InfinityCat InfinityCat.Rectification HomologyTheories
open FactorizationHomology.Bridge (HasSectionColimit)
open Canon (SegalGamma)
open Canon.RelativeExtension (PartialSection under vertexObj vertexValue sliceCocone slice)

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {L : Set (RnBox n)} {C : SymmetricMonoidalInfinityCategory.{u + 1}}

/-- A map equivalent to a factorization algebra has colimit cocones at single opens. -/
theorem hasSectionColimit_single_of_isFactorizationAlgebra (hL : IsBoxBasis L)
    {A : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total} (hA : IsFactorizationAlgebra C A)
    (b : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ elements C.proj)
    (hb : (b ≫ elementsToRelativeNerve C.proj) ≫ relativeNerveBase (straighten C.proj) =
      OpenFam.proj _)
    (e : AreNaturallyEquivalentOver C.proj (b ≫ elementsToTotal C.proj) A)
    (W : Opens (ULift.{u + 1} (Fin n → ℝ))) :
    HasSectionColimit (IsBoxVertex L) b hb (ComposableArrows.mk₀ (OpenFam.single.obj W)) := by
  have hin : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have hA' : (b ≫ elementsToTotal C.proj) ≫ C.proj = OpenFam.proj _ := by
    obtain ⟨-, H, h₀, h₁, hH, -⟩ := id e
    have h := congrArg (ι₁ ≫ ·) hH
    simp only [ι₁_fst_assoc] at h
    rw [← Category.assoc, h₁] at h
    exact h.symm.trans hA.1.1
  have : InnerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj) := hin
  have : Quasicategory C.total :=
    quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj)
  have hm : IsBoxMultiplicative b := fun s hs =>
    e.symm_of_nerve.isCoCartesianEdge hin (hA.2.1 _ hs)
  refine (hasSectionColimit_single_iff L b hb C.isSymmetricMonoidal W).2 ?_
  exact (forall_isColimitCylinder_boxesInCocone_iff_opensDiagram L b hb hA' hm).2
    ((BoxesIn.isExtendedFromBoxes_of_hasWeissCodescent hL
      ((BoxesIn.hasWeissCodescent_opensDiagram_iff hA.1.1).2 hA.2.2)).of_areEquivalentMaps
      (BoxesIn.areEquivalentMaps_opensDiagram hA' hA.1.1 e).symm) W

variable {K : SSet.{u + 1}} [Quasicategory K]

/-- An extension from boxes with a parameter, made of operad maps, is equivalent to every family
of factorization algebras with an equivalent restriction to boxes. -/
theorem areNaturallyEquivalentOver_boxExtension_of_isFactorizationAlgebra (hL : IsBoxBasis L)
    {l : (((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ K).fullSubcomplex_o
      (prodVertices (IsBoxVertex L) K) : SSet.{u + 1}) ⟶ elements C.proj}
    (hl : l ≫ elementsBase C.proj = (((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) :
      SSet.{u + 1}) ⊗ K).fullSubcomplex_o (prodVertices (IsBoxVertex L) K)).ι ≫ fst _ K ≫
        OpenFam.proj _)
    (Φ : PartialSection ((fst _ K ≫ OpenFam.proj (ULift.{u + 1} (Fin n → ℝ))) ≫ toSegalNerve)
      (FinPtd.ofSegal.{u + 1} ⋙ straighten C.proj) fun {_} _ => True)
    (hΦ : ∀ (d : SegalGamma) {m : SimplexCategoryᵒᵖ}
      (y : (Canon.RelativeExtension.over
        ((fst _ K ≫ OpenFam.proj _) ≫ toSegalNerve) d : SSet.{u + 1}).obj m)
      (h : under y ∈ (((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗
        K).fullSubcomplex_o (prodVertices (IsBoxVertex L) K)).obj m),
        Φ.val d y trivial = (liftPartialSection (fst _ K ≫ OpenFam.proj _) l hl).val d y h)
    (hΦc : ∀ v, ¬ prodVertices (IsBoxVertex L) K v → ∀ (d : SegalGamma)
      (h : vertexObj ((fst _ K ≫ OpenFam.proj (ULift.{u + 1} (Fin n → ℝ))) ≫ toSegalNerve) v ⟶ d),
      SSet.IsColimitCylinder (sliceCocone _ (P := prodVertices (IsBoxVertex L) K) Φ v h)
        (vertexValue _ Φ v h))
    {g : (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ K ⟶ elements C.proj}
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten C.proj))
      (g ≫ elementsToRelativeNerve C.proj) (mapOfSection Φ))
    (hgc : ∀ c, IsOperadMap (OpenFam.proj _) C.proj
      (atVertex c ≫ g ≫ elementsToTotal C.proj))
    {G : (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ K ⟶ C.total}
    (hG : G ≫ C.proj = fst _ K ≫ OpenFam.proj _)
    (hGc : ∀ c, IsFactorizationAlgebra C (atVertex c ≫ G))
    (α : AreNaturallyEquivalentOver C.proj
      ((((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ K).fullSubcomplex_o
        (prodVertices (IsBoxVertex L) K)).ι ≫ G) (l ≫ elementsToTotal C.proj)) :
    AreNaturallyEquivalentOver C.proj (g ≫ elementsToTotal C.proj) G :=
  have := C.isSymmetricMonoidal
  areNaturallyEquivalentOver_boxExtension hl Φ hΦ hΦc hg hgc hG (fun c => (hGc c).1)
    (fun c b hb e W => hasSectionColimit_single_of_isFactorizationAlgebra hL (hGc c) b hb e W) α

/-- A map of operads sends a renumbering of boxes to a coCartesian edge if it inverts the inclusions
of the boxes. -/
theorem isCoCartesianEdge_selectionEdge_of_reindexing
    {A : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total}
    (hA : IsOperadMap (OpenFam.proj _) C.proj A) {U W : (BoxTuple.allIn L).FullSubcategory}
    (f : U ⟶ W)
    (hf : BoxTuple.reindexing f.hom) (h : ∀ a b (h : f.hom.1 a = some b), IsInvertibleEdge (Edge.mk'
      (A.app (op ⦋1⦌) (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE
        (((BoxTuple.toOpens.{u + 1} L).map f).2.1 a b h))))))) :
    IsCoCartesianEdge C.proj (A.app _ (selectionEdge f).1) := by
  obtain ⟨e, he⟩ := hf
  have : InnerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total :=
    quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj)
  exact isCoCartesianEdge_of_isInvertibleEdge (p := (show C.total ⟶ nerve FinPtd.{u + 1} from
    C.proj)) inferInstance (Edge.mk' _) ((isInvertibleEdge_iff_edge _).1
    (isInvertibleEdge_app_of_members hA ((BoxTuple.toOpens.{u + 1} L).map f) e he fun a =>
      h a (e a) (he a)))

/-- **Families of factorization algebras on `ℝⁿ` are determined by their restrictions to the boxes
of a basis**, if one of them sends the renumberings of boxes that keep flats to coCartesian edges.
-/
theorem areNaturallyEquivalentOver_of_boxBasis (hC : IsGood C.proj) (hL : IsBoxBasis L)
    {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))} (honce : ∀ b ∈ L, b.MeetsOnce S 𝒯)
    {G₁ G₂ : (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ K ⟶ C.total}
    (h₁ : G₁ ≫ C.proj = fst _ K ≫ OpenFam.proj _) (h₂ : G₂ ≫ C.proj = fst _ K ≫ OpenFam.proj _)
    (hG₁ : ∀ c, IsFactorizationAlgebra C (atVertex c ≫ G₁))
    (hG₂ : ∀ c, IsFactorizationAlgebra C (atVertex c ≫ G₂))
    (hre : ∀ (c : K _⦋0⦌) ⦃U W : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ W),
      BoxTuple.keepsFlats S 𝒯 f.hom →
        IsCoCartesianEdge C.proj ((atVertex c ≫ G₁).app _ (selectionEdge f).1))
    (e : AreNaturallyEquivalentOver C.proj
      ((((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ K).fullSubcomplex_o
        (prodVertices (IsBoxVertex L) K)).ι ≫ G₁)
      ((((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ K).fullSubcomplex_o
        (prodVertices (IsBoxVertex L) K)).ι ≫ G₂)) :
    AreNaturallyEquivalentOver C.proj G₁ G₂ := by
  have : InnerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total :=
    quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj)
  obtain ⟨l, hl, Φ, g, hg, hΦ, hΦc, hgΦ, hgq, -, hgA, hlA⟩ :=
    exists_boxExtension hC hL honce (_ ≫ G₁) (by rw [Category.assoc, h₁])
      (fun c U W f hf => ((hG₁ c).1.2 _ (isInertEdgeOver_selectionEdge f hf)).2) hre
  have hgc : ∀ c, IsOperadMap (OpenFam.proj _) C.proj
      (atVertex c ≫ g ≫ elementsToTotal C.proj) := fun c =>
    (isOperadMap_boxExtension _ Φ hΦc g hg hgΦ hgq hgA c
      fun U W f hf => ((hG₁ c).1.2 _ (isInertEdgeOver_selectionEdge f hf)).2).1
  exact (AreNaturallyEquivalentOver.symm_of_nerve
    (areNaturallyEquivalentOver_boxExtension_of_isFactorizationAlgebra hL hl Φ hΦ hΦc hgΦ hgc h₁
      hG₁ (AreNaturallyEquivalentOver.symm_of_nerve hlA))).trans_of_nerve
    (areNaturallyEquivalentOver_boxExtension_of_isFactorizationAlgebra hL hl Φ hΦ hΦc hgΦ hgc h₂
      hG₂ ((AreNaturallyEquivalentOver.symm_of_nerve e).trans_of_nerve
        (AreNaturallyEquivalentOver.symm_of_nerve hlA)))

end FactorizationHomology

end
