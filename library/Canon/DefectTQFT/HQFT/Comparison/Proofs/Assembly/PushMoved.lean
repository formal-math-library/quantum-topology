/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.InnerFactor
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.PushBack

/-!
# The pushes take a moved coupon back to the rim

Across the collar of a coupon the side of the degree of its element pushes through the slits.  The
pushes take the mate of the coupon moved by that element to the mate on the rim, so the weights
of the two ends of the collar fit.

## Main results

* `FurtherProofs.HQFTComparison.pushCuts_movedMate`: the mate of a moved coupon past the pushes.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CouponWeights
open HQFT HQFT.StateSum DefectTQFT DefectTQFT.SurgeryHQFT
open TensorCat.Grading TensorCat.Grading.GCentre
open CenterInduction Pivotal CategoryTheory.Semisimple
open _root_.StateSum (slotsObj)

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) (R : Reps k γ)
  [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)
  (P : Filling (Crossing.structure' hγ.anchor cr) φ) (κ : Choices hγ R dec P) (F : Finset G)
  (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)

/-- **The pushes by a side of degree `g` take the mate of a coupon moved by `g`** to that on the
rim. -/
theorem pushCuts_movedMate (g : G) (z : R.FinLabel F)
    (hz : _root_.StateSum.Graded.labelDeg F z = g) (c : Fin P.graph.coupons)
    (e : (dualRow (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
        ((P.colouring.outputs c).map (moveLabel g))).map
          (shiftSlit (_root_.StateSum.Graded.labelDeg F) z) =
      dualRow (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
        ((P.colouring.outputs c).map (moveLabel 1)))
    (e' : (dualRow (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
        ((P.colouring.inputs c).map (moveLabel g))).map
          (shiftSlit (_root_.StateSum.Graded.labelDeg F) z) =
      dualRow (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
        ((P.colouring.inputs c).map (moveLabel 1))) (Y : C) :
    pushCuts (_root_.StateSum.Graded.label R.S F)
        (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) (fun j => R.finTraceDual j)
        R.isRepresentative
        (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem z
        (dualRow (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
          ((P.colouring.outputs c).map (moveLabel g))) Y ≫
        eqToHom (congrArg (fun l => slotsObj (_root_.StateSum.Graded.label R.S F)
          (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) R.S l
          (Y ⊗ _root_.StateSum.Graded.label R.S F z)) e) ≫
        slotsHom R.S (_root_.StateSum.Graded.label R.S F)
          (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) (movedMate hγ R dec P κ F hF 1 c)
          (Y ⊗ _root_.StateSum.Graded.label R.S F z) =
      slotsHom R.S (_root_.StateSum.Graded.label R.S F)
          (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C))
          (movedMate hγ R dec P κ F hF g c) Y ▷ _root_.StateSum.Graded.label R.S F z ≫
        pushCuts (_root_.StateSum.Graded.label R.S F)
          (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) (fun j => R.finTraceDual j)
          R.isRepresentative
          (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem z
          (dualRow (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
            ((P.colouring.inputs c).map (moveLabel g))) Y ≫
        eqToHom (congrArg (fun l => slotsObj (_root_.StateSum.Graded.label R.S F)
          (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) R.S l
          (Y ⊗ _root_.StateSum.Graded.label R.S F z)) e') := by
  have := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
  exact pushCuts_slotsHom_movedBack hγ.anchor cr R.isRepresentative (fun j => R.finTraceDual j)
    (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
    (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF) (scalarDim_reps_ne_zero hγ R)
    (fun _ _ => PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hγ.unit_end _)
    z hz _ _ (couponHom hγ R dec P κ F hF c) Y e e'

end FurtherProofs.HQFTComparison

end
