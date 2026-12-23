/-
Edges and restrictions of the partial section of a lift on a part.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentEdges
import Canon.Bridge.Proofs.InfinityCat.Rectification.LargeSections
import Canon.Bridge.Proofs.InfinityCat.Rectification.ExtensionAlong
import Canon.HomologyTheories.Proofs.Parametrised.SectionNaturality

/-!
# Partial sections of lifts on a part

The partial section of a lift on the part on some vertices is the section of the lift on that part.
So it inverts the edges that the lift sends to coCartesian edges, and its slice diagrams restrict
along maps over pointed finite sets that respect the parts.

## Main results

* `InfinityCat.Rectification.isEquivalenceEdge_liftPartialSection_val`
* `InfinityCat.Rectification.sliceRestrict_sliceDiagram`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite
open Canon (SegalGamma)
open Canon.RelativeExtension

namespace InfinityCat.Rectification

noncomputable section

variable {X V : SSet.{u}} {q : V ⟶ NFin.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop}
  (l : (X.fullSubcomplex_o P : SSet.{u}) ⟶ elements q)
  (hl : l ≫ elementsBase q = (X.fullSubcomplex_o P).ι ≫ π)

include hl in
/-- A lift on a part lies over pointed finite sets through the relative nerve. -/
theorem lift_relativeNerveBase :
    (l ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
      (X.fullSubcomplex_o P).ι ≫ π :=
  (Category.assoc _ _ _).trans
    ((congrArg (l ≫ ·) (elementsToRelativeNerve_base (I := FinPtd.{u}) (p := q))).trans hl)

/-- The partial section of a lift is the section of the lift on its part. -/
theorem liftPartialSection_val_eq {c : SegalGamma} {m : SimplexCategoryᵒᵖ}
    (y : (over (π ≫ toSegalNerve) c : SSet.{u}).obj m)
    (h : under y ∈ (X.fullSubcomplex_o P).obj m) :
    (liftPartialSection π l hl).val c y h =
      (sectionOfMap (l ≫ elementsToRelativeNerve q) (lift_relativeNerveBase l hl)).val c
        (⟨(⟨under y, h⟩, y.1.2), y.2⟩ :
          (over (((X.fullSubcomplex_o P).ι ≫ π) ≫ toSegalNerve) c : SSet.{u}).obj m) trivial :=
  rfl

/-- The partial section of a lift inverts the edges of the part that the lift sends to coCartesian
edges. -/
theorem isEquivalenceEdge_liftPartialSection_val (hq : IsSymmetricMonoidal q) (e : X _⦋1⦌)
    (he : e ∈ (X.fullSubcomplex_o P).obj (op ⦋1⦌))
    (hcc : IsCoCartesianEdge q ((l ≫ elementsToTotal q).app _ ⟨e, he⟩)) {c : SegalGamma}
    (k : (baseChain (π ≫ toSegalNerve) e).obj (Fin.last 1) ⟶ c) :
    SSet.IsEquivalenceEdge_o (Edge.mk' ((liftPartialSection π l hl).val c
      (Canon.RelativeExtension.mk (π ≫ toSegalNerve) (m := op ⦋1⦌) e k) he)) := by
  let W := X.fullSubcomplex_o P
  let Φ := sectionOfMap (l ≫ elementsToRelativeNerve q) (lift_relativeNerveBase l hl)
  have := quasicategory_relativeNerve_finPtd (straighten q) fun _ =>
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (l ≫ elementsToRelativeNerve q)
      (Φ.toMap ≫ (segalReindexIso (straighten q)).hom) := by
    have := innerFibration_of_quasicategory_nerve (relativeNerveBase (straighten q))
    have e₀ : mapOfSection Φ = l ≫ elementsToRelativeNerve q :=
      mapOfSection_sectionOfMap _ (lift_relativeNerveBase l hl)
    exact e₀.symm ▸ AreNaturallyEquivalentOver.refl_of_quasicategory _ _
  exact isEquivalenceEdge_val_of_isCoCartesianEdge hq (Φ := Φ) hg
    (e := (⟨e, he⟩ : (W : SSet.{u}) _⦋1⦌)) hcc k

variable {X' : SSet.{u}} (j : X' ⟶ X) {P' : X' _⦋0⦌ → Prop} (hP : ∀ v, P' v → P (j.app _ v))

/-- A map that respects the parts, on the parts. -/
def partMap : (X'.fullSubcomplex_o P' : SSet.{u}) ⟶ X.fullSubcomplex_o P :=
  Subfunctor.lift ((X'.fullSubcomplex_o P').ι ≫ j) (by
    rintro m - ⟨σ, rfl⟩ i
    exact (congrArg P (NatTrans.naturality_apply j _ σ.1)).mp (hP _ (σ.2 i)))

include hl in
/-- A lift restricted along a map that respects the parts lies over the restricted base. -/
theorem partMap_comp_base :
    (partMap j hP ≫ l) ≫ elementsBase q = (X'.fullSubcomplex_o P').ι ≫ j ≫ π :=
  (Category.assoc _ _ _).trans ((congrArg (partMap j hP ≫ ·) hl).trans rfl)

/-- The partial section of a restricted lift has the values at the images. -/
theorem partMap_liftPartialSection_val {c : SegalGamma} {m : SimplexCategoryᵒᵖ}
    (y : (over ((j ≫ π) ≫ toSegalNerve) c : SSet.{u}).obj m)
    (h' : under y ∈ (X'.fullSubcomplex_o P').obj m)
    (h : under ((HomologyTheories.overPush (π ≫ toSegalNerve) j c).app m y) ∈
      (X.fullSubcomplex_o P).obj m) :
    (liftPartialSection (j ≫ π) (partMap j hP ≫ l) (partMap_comp_base l hl j hP)).val c y h' =
      (liftPartialSection π l hl).val c
        ((HomologyTheories.overPush (π ≫ toSegalNerve) j c).app m y) h := by
  rw [liftPartialSection_val_eq, liftPartialSection_val_eq]
  rfl

/-- The slice diagram of a restricted lift is the restricted slice diagram. -/
theorem sliceRestrict_sliceDiagram (x : X' _⦋0⦌) {c : SegalGamma}
    (h : vertexObj ((j ≫ π) ≫ toSegalNerve) x ⟶ c) :
    HomologyTheories.sliceRestrict j hP x ≫
        sliceDiagram (π ≫ toSegalNerve) (liftPartialSection π l hl) (j.app _ x) h =
      sliceDiagram ((j ≫ π) ≫ toSegalNerve)
        (liftPartialSection (j ≫ π) (partMap j hP ≫ l) (partMap_comp_base l hl j hP)) x h := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  let y := (sliceOver (P := P') ((j ≫ π) ≫ toSegalNerve) h).app m σ
  have e : (sliceOver (P := P) (π ≫ toSegalNerve) h).app m
      ((HomologyTheories.sliceRestrict j hP x).app m σ) =
      (HomologyTheories.overPush (π ≫ toSegalNerve) j c).app m y :=
    (NatTrans.naturality_apply (HomologyTheories.overPush (π ≫ toSegalNerve) j c) _
      (extendOver ((j ≫ π) ≫ toSegalNerve) h σ)).symm
  have hm : under ((HomologyTheories.overPush (π ≫ toSegalNerve) j c).app m y) ∈
      (X.fullSubcomplex_o P).obj m := fun i ↦
    (congrArg P (NatTrans.naturality_apply j _ (under y))).mp (hP _ (forget_mem P' σ i))
  exact ((liftPartialSection π l hl).val_congr e _ hm).trans
    (partMap_liftPartialSection_val l hl j hP y (forget_mem P' σ) hm).symm

end

end InfinityCat.Rectification
