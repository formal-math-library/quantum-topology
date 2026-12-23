/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Union
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.RimPlace
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Weight

/-!
# The factor of a coupon on the squeezed book

On the inner end of its collar a coupon of a presentation acts on the slits by the mate of its
morphism moved by the element of the coupon.  Its factor there reads the labels and states of the
squeezed book at the free faces along its segment.

## Main definitions

* `FurtherProofs.HQFTComparison.movedMate`: the mate of a moved coupon between the summands.
* `FurtherProofs.HQFTComparison.cutSheet`: the cells on a free sheet of the squeezed book.
* `FurtherProofs.HQFTComparison.innerFactor`: the factor of a coupon and of its arcs there.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.TetraSystem
open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior FieldTheoryResults.CouponRows
open FieldTheoryResults.PinchCollar
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple
open CategoryTheory.PivotalCategoryB (categoryDim)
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

section Mate

variable (P : Filling (Crossing.structure' hγ.anchor cr) φ) (κ : Choices hγ R dec P) (F : Finset G)
  (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)

/-- The action of a coupon moved by `g` on the slits along its track. -/
def movedMate (g : G) (c : Fin P.graph.coupons) :
    slotsObj (_root_.StateSum.Graded.label R.S F)
        (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) R.S
        (dualRow (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
          ((P.colouring.outputs c).map (moveLabel g))) (𝟙_ C) ⟶
      slotsObj (_root_.StateSum.Graded.label R.S F)
        (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) R.S
        (dualRow (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
          ((P.colouring.inputs c).map (moveLabel g))) (𝟙_ C) :=
  letI := rowPairing R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j)
    (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF) (scalarDim_reps_ne_zero hγ R)
    ((P.colouring.inputs c).map (moveLabel g))
  letI := rowPairing R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j)
    (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF) (scalarDim_reps_ne_zero hγ R)
    ((P.colouring.outputs c).map (moveLabel g))
  rightMate
    (rowObj (Crossing.structure' hγ.anchor cr) (slitIn hγ R dec P κ F hF)
      ((P.colouring.inputs c).map (moveLabel g))).1 _
    (rowObj (Crossing.structure' hγ.anchor cr) (slitIn hγ R dec P κ F hF)
      ((P.colouring.outputs c).map (moveLabel g))).1 _
    ((rowMoveIso (Crossing.structure' hγ.anchor cr) (slitIn hγ R dec P κ F hF) g
          (P.colouring.inputs c)).hom ≫
      ((Crossing.structure' hγ.anchor cr).action.F g).map (couponHom hγ R dec P κ F hF c) ≫
      (rowMoveIso (Crossing.structure' hγ.anchor cr) (slitIn hγ R dec P κ F hF) g
        (P.colouring.outputs c)).inv).f

end Mate

variable {P : Filling (Crossing.structure' hγ.anchor cr) φ} (Q : SurgeryPresentation P)

/-- The middle of a side of a free face over the segment of a coupon, by the opposite corner. -/
abbrev cutSide (c : Fin P.graph.coupons) (d : (Q.layout.segment c).Cell × Bool) (l : Fin 3) :
    Q.layout.squeezedSet :=
  Q.layout.cutPart.sideCentre (Q.layout.seamFace c d) l

/-- The middle of a free face over the segment of a coupon. -/
abbrev cutMiddle (c : Fin P.graph.coupons) (d : (Q.layout.segment c).Cell × Bool) :
    Q.layout.squeezedSet :=
  Q.layout.cutPart.faceCentre (Q.layout.seamFace c d).1 (Q.layout.seamFace c d).2

/-- The cells on a free sheet over the segment of a coupon, at the start of the book for
`e = true`. -/
def cutSheet {J I₀ : Type*} (χ : Q.layout.squeezedSet → J) (s : Q.layout.squeezedSet → I₀)
    (c : Fin P.graph.coupons) (e : Bool) : List (Cell J I₀) :=
  List.ofFn fun j : Fin (P.graph.size c) =>
    ⟨χ (cutSide hγ Q c ((j, .inr false), e) 0), χ (cutSide hγ Q c ((j, .inr false), e) 2),
      χ (cutSide hγ Q c ((j, .inr true), e) 0), χ (cutSide hγ Q c ((j, .inr true), e) 2),
      χ (cutSide hγ Q c ((j, .inr true), e) 1),
      fun m => s (cutMiddle hγ Q c ((j, sideCell m), e))⟩

variable (κ : Choices hγ R dec P) (F : Finset G)
  (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)

open scoped Classical in
/-- **The factor of a coupon on the squeezed book** in finitely many degrees: the pairing of its
moved mate at the two free sheets, over the dimensions of the cuts at the start of the book, and
the conditions and dimensions of the arcs that start at it and the conditions of those that end
there. -/
def innerFactor (χ : Q.layout.squeezedSet → R.Label) (s : Q.layout.squeezedSet → ℕ)
    (c : Fin P.graph.coupons) : k :=
  let j₀ := lowerIn hγ R dec P κ F hF ⟨c, 0, P.graph.size_pos c⟩
  (∏ j : Fin (P.graph.size c),
    if χ (cutSide hγ Q c ((j, .inl true), false) 2) =
          upperAt hγ R dec P κ (sideArc P.graph c true j) ∧
        χ (cutSide hγ Q c ((j, .inl false), false) 0) =
          lowerAt hγ R dec P κ (sideArc P.graph c true j) then (1 : k)
    else 0) *
  (∏ j : Fin (P.graph.size c),
    if χ (cutSide hγ Q c ((j, .inl true), true) 2) = upperAt hγ R dec P κ ⟨c, j⟩ ∧
        χ (cutSide hγ Q c ((j, .inl false), true) 0) = lowerAt hγ R dec P κ ⟨c, j⟩ then
      categoryDim k (R.S 1) ^ 2 *
        (R.weight (upperAt hγ R dec P κ ⟨c, j⟩) * R.weight (lowerAt hγ R dec P κ ⟨c, j⟩))⁻¹
    else 0) *
  segPairing (_root_.StateSum.Graded.label R.S F)
    (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) (fun j => R.finTraceDual j)
    (fun a b e => R.B (R.incl F a) (R.incl F b) (R.incl F e))
    (fun a b e => R.B' (R.incl F a) (R.incl F b) (R.incl F e)) R.isRepresentative
    (deg := _root_.StateSum.Graded.labelDeg F)
    (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
    (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF) P.colouring.inputs P.colouring.outputs
    Q.shift (fun c => movedMate hγ R dec P κ F hF (Q.shift c) c) c
    (finLabel R F j₀
      (χ (cutSide hγ Q c ((⟨0, (Q.layout.segment c).size_pos⟩, .inr false), true) 1)))
    (finLabel R F j₀ (χ (cutSide hγ Q c ((⟨(Q.layout.segment c).size - 1,
      Nat.sub_one_lt (Q.layout.segment c).size_pos.ne'⟩, .inr true), true) 1)))
    (cutSheet hγ Q (fun p => finLabel R F j₀ (χ p)) s c false)
    (cutSheet hγ Q (fun p => finLabel R F j₀ (χ p)) s c true) *
  ((cutSheet hγ Q χ s c true).map fun y => R.weight y.cut).prod⁻¹

end FurtherProofs.HQFTComparison

end
