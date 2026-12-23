/-
Uniqueness of extensions from boxes to families of opens, with a parameter.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.Extension
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.RestrictBoxes
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Extension.Transformation
import Canon.HomologyTheories.Proofs.Parametrised.Members
import Canon.InfinityCat.OperadAlgebra

/-!
# Uniqueness of extensions from boxes

A family of opens has inert edges to its members.  So a transformation between families of
operad maps out of families of opens is invertible as soon as it is at single opens, and an
extension from boxes with colimit cocones is equivalent over pointed finite sets to every family
of operad maps with an equivalent restriction to boxes and colimit cocones at single opens.

## Main results

* `InfinityCat.isInvertibleTransformation_of_operadMembers`
* `FactorizationHomology.areNaturallyEquivalentOver_boxExtension`

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.15.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open TopologicalSpace
open InfinityCat InfinityCat.Rectification HomologyTheories
open FactorizationHomology.Bridge (HasSectionColimit exists_transformation_of_extension)
open Canon (SegalGamma)
open Canon.RelativeExtension (PartialSection under vertexObj vertexValue sliceCocone slice)

noncomputable section

namespace InfinityCat

variable {X C V : SSet.{u}} {q : V ⟶ NFin.{u}} {π : X ⟶ NFin.{u}}

/-- A transformation over pointed finite sets between families of operad maps is invertible as
soon as it is invertible, for every parameter, at the ends of inert edges over the projections to
one point. -/
theorem isInvertibleTransformation_of_operadMembers [hq : IsSymmetricMonoidal q]
    {T : X _⦋0⦌ → Prop}
    (hT : ∀ x, ∃ m, π.app _ x = NFin.pt m ∧ ∀ i : Fin m, ∃ r : X _⦋1⦌, X.δ 1 r = x ∧
      π.app _ r = (NFin.rho m i).edge ∧ IsInertEdgeOver π r ∧ T (X.δ 0 r))
    {F G : X ⊗ C ⟶ V} {H : (X ⊗ C) ⊗ Δ[1] ⟶ V} (h₀ : ι₀ ≫ H = F) (h₁ : ι₁ ≫ H = G)
    (hH : H ≫ q = fst _ _ ≫ fst X C ≫ π)
    (hF : ∀ c, IsOperadMap π q (atVertex c ≫ F)) (hG : ∀ c, IsOperadMap π q (atVertex c ≫ G))
    (hHT : ∀ x (c : C _⦋0⦌), T x → IsEquivalenceEdge_o (Edge.mk' (track H (x, c)))) :
    IsInvertibleTransformation H := by
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine (isInvertibleTransformation_iff_edges H).2 fun v => ?_
  obtain ⟨m, hm, hrho⟩ := hT v.1
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (track_restrict H v.2 v.1)
    (isEquivalenceEdge_track_of_forall_rho (restrict_comp_eq_fst_comp hH v.2) v.1 hm fun i => ?_)
  obtain ⟨r, hr, hrf, hrc, hrT⟩ := hrho i
  refine ⟨r, hr, hrf, ?_, ?_, isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
    (track_restrict H v.2 _).symm (hHT _ v.2 hrT)⟩
  · rw [ι₀_comp_assoc, h₀]
    exact ((hF v.2).2 r hrc).2
  · rw [ι₁_comp_assoc, h₁]
    exact ((hG v.2).2 r hrc).2

end InfinityCat

namespace FactorizationHomology

section Opens

variable {X : Type u} [TopologicalSpace X]

/-- Every family of opens has inert edges to its members. -/
theorem exists_inert_rho (v : (nerve (OpenFam X) : SSet.{u}) _⦋0⦌) :
    ∃ m, (OpenFam.proj X).app _ v = NFin.pt m ∧ ∀ i : Fin m,
      ∃ r : (nerve (OpenFam X) : SSet.{u}) _⦋1⦌, (nerve (OpenFam X) : SSet.{u}).δ 1 r = v ∧
        (OpenFam.proj X).app _ r = (NFin.rho m i).edge ∧ IsInertEdgeOver (OpenFam.proj X) r ∧
          ∃ W : Opens X, (nerve (OpenFam X) : SSet.{u}).δ 0 r =
            ComposableArrows.mk₀ (OpenFam.single.obj W) := by
  obtain ⟨U, rfl⟩ : ∃ U, v = ComposableArrows.mk₀ U := ⟨v.obj 0, ComposableArrows.ext₀ rfl⟩
  refine ⟨U.card, ComposableArrows.ext₀ rfl, fun i => ⟨ComposableArrows.mk₁ (OpenFam.toMember U i),
    ComposableArrows.ext₀ rfl, ?_, OpenFam.isInertEdgeOver_toMember U i, U.mem i,
    ComposableArrows.ext₀ rfl⟩⟩
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end Opens

variable {n : ℕ} {L : Set (RnBox n)}

/-- A selection of boxes is an inert edge of families of opens. -/
theorem isInertEdgeOver_selectionEdge {U W : (BoxTuple.allIn L).FullSubcategory} (f : U ⟶ W)
    (hf : BoxTuple.IsSelection f.hom) :
    IsInertEdgeOver (OpenFam.proj (ULift.{u + 1} (Fin n → ℝ))) (selectionEdge.{u} f).1 := by
  refine OpenFam.isInertEdgeOver_of_keeps ((BoxTuple.toOpens.{u + 1} L).map f) hf.1
    fun a b h => ?_
  exact congrArg RnBox.openSet (hf.2 a b h).symm

variable {C V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]
  [Quasicategory C]

/-- An extension from boxes with a parameter is equivalent to every map with an equivalent
restriction to boxes, as soon as both are at every parameter maps of operads and the latter has
colimit cocones there at single opens. -/
theorem areNaturallyEquivalentOver_boxExtension
    {l : (((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ C).fullSubcomplex_o
      (prodVertices (IsBoxVertex L) C) : SSet.{u + 1}) ⟶ elements q}
    (hl : l ≫ elementsBase q = (((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗
      C).fullSubcomplex_o (prodVertices (IsBoxVertex L) C)).ι ≫ fst _ C ≫ OpenFam.proj _)
    (Φ : PartialSection ((fst _ C ≫ OpenFam.proj (ULift.{u + 1} (Fin n → ℝ))) ≫ toSegalNerve)
      (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {_} _ => True)
    (hΦ : ∀ (d : SegalGamma) {m : SimplexCategoryᵒᵖ}
      (y : (Canon.RelativeExtension.over
        ((fst _ C ≫ OpenFam.proj _) ≫ toSegalNerve) d : SSet.{u + 1}).obj m)
      (h : under y ∈ (((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗
        C).fullSubcomplex_o (prodVertices (IsBoxVertex L) C)).obj m),
        Φ.val d y trivial = (liftPartialSection (fst _ C ≫ OpenFam.proj _) l hl).val d y h)
    (hΦc : ∀ v, ¬ prodVertices (IsBoxVertex L) C v → ∀ (d : SegalGamma)
      (h : vertexObj ((fst _ C ≫ OpenFam.proj (ULift.{u + 1} (Fin n → ℝ))) ≫ toSegalNerve) v ⟶ d),
      SSet.IsColimitCylinder (sliceCocone _ (P := prodVertices (IsBoxVertex L) C) Φ v h)
        (vertexValue _ Φ v h))
    {g : (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ C ⟶ elements q}
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (mapOfSection Φ))
    (hgc : ∀ c, IsOperadMap (OpenFam.proj _) q (atVertex c ≫ g ≫ elementsToTotal q))
    {G : (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ C ⟶ V}
    (hG : G ≫ q = fst _ C ≫ OpenFam.proj _)
    (hGc : ∀ c, IsOperadMap (OpenFam.proj _) q (atVertex c ≫ G))
    (hGx : ∀ c (b : (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = OpenFam.proj _),
      AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) (atVertex c ≫ G) →
        ∀ W, HasSectionColimit (IsBoxVertex L) b hb (ComposableArrows.mk₀ (OpenFam.single.obj W)))
    (α : AreNaturallyEquivalentOver q
      ((((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ C).fullSubcomplex_o
        (prodVertices (IsBoxVertex L) C)).ι ≫ G) (l ≫ elementsToTotal q)) :
    AreNaturallyEquivalentOver q (g ≫ elementsToTotal q) G := by
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  have := quasicategory_elements (I := FinPtd.{u + 1}) hq.isCoCartesianFibration
  obtain ⟨h, h₀, h₁, hb, b, hbb, hbG, hi⟩ :=
    exists_transformation_of_extension hq hl Φ hΦ hΦc hg hG α
  refine areNaturallyEquivalentOver_of_transformation h h₀ h₁ ?_
    (isInvertibleTransformation_of_operadMembers
      (T := fun x => ∃ W : Opens _, x = ComposableArrows.mk₀ (OpenFam.single.obj W))
      (fun x => ?_) h₀ h₁ hb hgc hGc ?_)
  · rw [hb, ← h₀, Category.assoc, hb, ι₀_fst_assoc]
  · exact exists_inert_rho x
  rintro x c ⟨W, rfl⟩
  refine hi _ fun _ => ?_
  have hbc : ((atVertex c ≫ b) ≫ elementsToRelativeNerve q) ≫
      relativeNerveBase (straighten q) = OpenFam.proj _ := by
    rw [Category.assoc, Category.assoc, ← Category.assoc b, hbb]
    exact atVertex_fst_comp c
  refine (congrArg (HasSectionColimit (prodVertices (IsBoxVertex L) C) b hbb)
    (lift_id_const_app_vertex _ c)).mp ?_
  refine (hasSectionColimit_atVertex_iff b hbb c hbc _).1 (hGx c _ hbc ?_ W)
  rw [Category.assoc]
  exact hbG.precomp_of_quasicategory _

end FactorizationHomology

end
