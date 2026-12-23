import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Labels
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Regular

/-!
# Forgetting the labels of surfaces without critical points

Framings are fields of two vectors.  Scaling the labels down to zero leaves the family as it is,
so forgetting them is a weak equivalence also between the bordisms without critical points of
the last time.

## Main definitions

* `CobordismLow.Slices.framesIso`: the continuous framed bordisms as bordisms with fields of
  two vectors.
* `CobordismLow.Slices.forgetRegular`: forgetting labels, on bordisms without critical points.

## Main results

* `CobordismLow.Slices.isWeakEquivalence_forgetRegular_app`, `isLocal_forgetRegular`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed

noncomputable section

namespace CobordismLow.Slices

/-- The continuous framed bordisms are the bordisms with fields of two vectors. -/
def framesIso : Functor.uncurry.obj (continuousBord 2) ≅ Opens.fieldBord (frameType 2 2) :=
  have := isIso_ofFraming 2
  Functor.uncurry.mapIso (Functor.isoWhiskerLeft Bridge.toCanonGamma
    (Functor.curry.mapIso (asIso (ofFraming 2))))

/-- The framing of a bordism with two vectors has the same underlying family. -/
theorem fst_framesIso_inv {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (y : ((Opens.fieldBord (frameType 2 2)).obj d).obj L) :
    ((framesIso.inv.app d).app L y).1 = y.1 :=
  congrArg (fun t : Opens.fieldBord (frameType 2 2) ⟶ Opens.fieldBord (frameType 2 2) ↦
    ((t.app d).app L y).1) framesIso.inv_hom_id

/-- Forgetting the labels, on bordisms without critical points of the last time. -/
def forgetRegular : (regularSub (fieldStructure labelType)).toDiagram ⟶
    (regularSub (framingStructure 2)).toDiagram :=
  Local.Sub.lift ((regularSub _).ι ≫ forgetLabels ≫ framesIso.inv) _ fun {d L} z ↦
    (congrArg IsRegular (fst_framesIso_inv ((forgetLabels.app d).app L z.1))).mpr z.2

/-- The labels zero, on bordisms without critical points of the last time. -/
def zeroRegular : (regularSub (framingStructure 2)).toDiagram ⟶
    (regularSub (fieldStructure labelType)).toDiagram :=
  Local.Sub.lift ((regularSub _).ι ≫ framesIso.hom ≫ zeroLabels) _ fun z ↦ z.2

/-- Forgetting the labels is a weak equivalence at every index. -/
theorem isWeakEquivalence_forgetRegular_app (d : Local.Index 2) :
    IsWeakEquivalence (forgetRegular.app d) := by
  let H : (regularSub (fieldStructure labelType)).toDiagram.obj d ⊗ Δ[1] ⟶
      (regularSub (fieldStructure labelType)).toDiagram.obj d :=
    { app := fun L ↦ ↾fun z ↦
        ⟨((regularSub _).ι.app d ▷ Δ[1] ≫ labelHomotopy d).app L z, z.1.2⟩
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
        (NatTrans.naturality_apply ((regularSub _).ι.app d ▷ Δ[1] ≫ labelHomotopy d) g z) }
  refine isWeakEquivalence_of_homotopyInverse (forgetRegular.app d) (zeroRegular.app d) ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := H, h₀ := ?_, h₁ := ?_, rel := ?_ }).symm
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      exact scaleLabels_of_zero z.1 _ fun s ↦ edgeParam_ι₀ z s
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      refine (scaleLabels_of_one z.1 _ fun s ↦ edgeParam_ι₁ z s).trans ?_
      exact congrArg ((zeroLabels.app d).app L) (congrArg
        (fun t : Opens.fieldBord (frameType 2 2) ⟶ Opens.fieldBord (frameType 2 2) ↦
          (t.app d).app L ((forgetLabels.app d).app L z.1)) framesIso.inv_hom_id).symm
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · refine congrArg HomotopyClass.mk (SSet.hom_ext fun L ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
    exact congrArg (fun t : Functor.uncurry.obj (continuousBord 2) ⟶
      Functor.uncurry.obj (continuousBord 2) ↦ (t.app d).app L z.1) framesIso.hom_inv_id

/-- Forgetting the labels of bordisms without critical points of the last time is local. -/
theorem isLocal_forgetRegular : Local.IsLocal forgetRegular :=
  Local.isLocal_of_levelwise isWeakEquivalence_forgetRegular_app

end CobordismLow.Slices
