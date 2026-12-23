/-
The left Frobeniusator of the built data is a mapping cylinder.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.MateHalves
import Canon.Lemmas.BordismPresentation.Model.Proofs.MiddleReal
import Canon.Lemmas.BordismPresentation.Model.Rigidity.HalfClosed
import Canon.Lemmas.BordismPresentation.Model.Rigidity.LeftHalved
import Canon.Lemmas.BordismPresentation.Model.Rigidity.LeftShape

/-!
# The left Frobeniusator is a mapping cylinder

The left mate has the product model as shape, with a middle which keeps the real points, and its
two surfaces are halved by the halves of the pieces.  So the mate is a mapping cylinder, by an
isomorphism whose inverse is isotopic to a map which carries halves to halves, and the left
Frobeniusator is a mapping cylinder.

## Main results

* `BordismPresentation.Rigidity.exists_isotopic_ofDiffeo_leftMate`: the mate.
* `exists_ofDiffeo_leftFrobeniusator`: the Frobeniusator.
-/

open scoped ContDiff
open CategoryTheory Bicategory Set
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open Manifold (halfLineMk)
open scoped CategoryTheory.Prod
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Rigidity

variable {I : BuildInput} {ι : BordismB.carrier I.mul → ℂ}

/-- The halves of the three circles of the target of `1 ⊗ Δ`. -/
abbrev tripleHalf (b : Bool) : Set (circle.sum (circle.sum circle)).carrier :=
  endSum (halfCircle b) (endSum (halfCircle b) (halfCircle b))

/-- The halves of the segments over three circles meet in their real points. -/
theorem segmentSet_tripleHalf_inter :
    segmentSet (tripleHalf true) ∩ segmentSet (tripleHalf false) =
      segmentSet (endSum circleReal (endSum circleReal circleReal)) := by
  have h : tripleHalf true ∩ tripleHalf false =
      endSum circleReal (endSum circleReal circleReal) := by
    ext w
    rcases w with w | w | w <;> exact (Set.ext_iff.1 halfCircle_inter w)
  exact congrArg
    (fun R => {c : (cylinder (circle.sum (circle.sum circle))).carrier |
      (cylinderDiffeomorph _ c).2 ∈ R}) h

/-- The halves of three circles are closed. -/
theorem isClosed_tripleHalf (b : Bool) : IsClosed (tripleHalf b) :=
  isClosed_sum_iff.2 ⟨isClosed_halfCircle b,
    isClosed_sum_iff.2 ⟨isClosed_halfCircle b, isClosed_halfCircle b⟩⟩

/-- The halves of `1 ⊗ m`. -/
abbrev leftFHalf (ι : BordismB.carrier I.mul → ℂ) (b : Bool) :
    Set (BordismB.sum (cylinder circle) I.mul).carrier :=
  sumSet (segmentSet (halfCircle b)) (pantsHalf ι b)

/-- The halves of `1 ⊗ Δ`. -/
abbrev leftRHalf (ι : BordismB.carrier I.mul → ℂ) (b : Bool) :
    Set (BordismB.sum (cylinder circle) (BordismB.reverse I.mul)).carrier :=
  sumSet (segmentSet (halfCircle b)) (show Set (BordismB.reverse I.mul).carrier from pantsHalf ι b)

/-- The halves of `a⁻¹ ≫ (m ⊗ 1)`. -/
abbrev leftF'Half (ι : BordismB.carrier I.mul → ℂ) (b : Bool) :
    Set (glue ((BordismBicat 1).monoidal.assocInvApp circleObj circleObj circleObj)
      (BordismB.sum I.mul (cylinder circle))).carrier :=
  glueSet (companionSet (Tight.sumAssoc circleObj circleObj circleObj).symm (tripleHalf b))
    (sumSet (pantsHalf ι b) (segmentSet (halfCircle b)))

/-- **The left mate over halves.**  If its two surfaces are halved by the halves of the pieces,
the left mate is a mapping cylinder, by an isomorphism whose inverse is isotopic to a map which
carries the halves exactly to the halves. -/
theorem exists_isotopic_ofDiffeo_leftMate (hI : I.IsCircleInput) (hι : IsStandardPants I.mul ι)
    (hα : Keeps (glueSet (sumSet {p | (ι p).im = 0} (segmentSet circleReal)) {p | (ι p).im = 0})
      (glueSet (companionSet (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle)
          (CobBicat.of circle)) (endSum (endSum circleReal circleReal) circleReal))
        (glueSet (sumSet (segmentSet circleReal) {p | (ι p).im = 0}) {p | (ι p).im = 0}))
      I.assoc.hom)
    {κ : Type} [Finite κ]
    {e : κ → Set (glue (glue (BordismB.sum (cylinder circle) (BordismB.reverse I.mul))
      (glue ((BordismBicat 1).monoidal.assocInvApp circleObj circleObj circleObj)
        (BordismB.sum I.mul (cylinder circle)))) (cylinder (circle.sum circle))).carrier}
    {arc : κ → Set (glue (BordismB.sum (cylinder circle) I.mul) I.mul).carrier}
    (hS : IsHalved _ (fun b => glueSet (glueSet (leftRHalf ι b) (leftF'Half ι b))
      (segmentSet (halfCircles b))) e)
    (hF : IsHalved _ (fun b => glueSet (leftFHalf ι b) (pantsHalf ι b)) arc)
    (x : κ → (circle.sum (circle.sum circle)).carrier)
    (he : ∀ k, glueL _ (cylinder (circle.sum circle)) (glueL _
      (glue ((BordismBicat 1).monoidal.assocInvApp circleObj circleObj circleObj)
        (BordismB.sum I.mul (cylinder circle)))
      ((BordismB.sum (cylinder circle) (BordismB.reverse I.mul)).outCollar
        (halfLineMk 0, x k))) ∈ e k)
    (harc : ∀ k, glueL _ I.mul ((BordismB.sum (cylinder circle) I.mul).inCollar
      (halfLineMk 0, x k)) ∈ arc k) :
    ∃ p h, leftMate I.data = Class.ofDiffeo p ∧ IsotopicToInverse h p ∧
      ∀ b q, h q ∈ glueSet (glueSet (leftRHalf ι b) (leftF'Half ι b))
          (segmentSet (halfCircles b)) ↔
        q ∈ glueSet (segmentSet (halfCircles b))
          (glueSet (pantsHalf ι b)
            (show Set (BordismB.reverse I.mul).carrier from pantsHalf ι b)) := by
  obtain ⟨k, hk, hkeep⟩ := exists_leftAssoc_keeps (D := I.data) (RD := circleReal)
    (isRealSet_pants hι) hα
  obtain ⟨D, hr, hrg, hc, hD⟩ := exists_mateData_leftMate hI hk
  have hH := fun b => isRealSet_pantsHalf hι b
  have hseg : ∀ b, IsRealSet (halfCircle b) (halfCircle b) (cylinder circle)
      (segmentSet (halfCircle b)) := fun b => isRealSet_segmentSet _
  have hm := isRealSet_pants hι
  have hid : IsRealSet circleReal circleReal (cylinder circle) (segmentSet circleReal) :=
    isRealSet_segmentSet _
  have hf : ∀ b, IsRealSet (tripleHalf b) (halfCircles b) (BordismB.sum (cylinder circle) I.mul)
      (leftFHalf ι b) := fun b => (hseg b).sum (hH b)
  have hR : ∀ b, IsRealSet (halfCircles b) (tripleHalf b)
      (BordismB.sum (cylinder circle) (BordismB.reverse I.mul)) (leftRHalf ι b) :=
    fun b => (hseg b).sum (isRealSet_reverse (hH b))
  have ha : ∀ b, IsRealSet (tripleHalf b)
      (endSum (endSum (halfCircle b) (halfCircle b)) (halfCircle b))
      ((BordismBicat 1).monoidal.assocInvApp circleObj circleObj circleObj)
      (companionSet (Tight.sumAssoc circleObj circleObj circleObj).symm (tripleHalf b)) :=
    fun b => isRealSet_companion (X := CobBicat.of (circle.sum (circle.sum circle)))
      (Tight.sumAssoc circleObj circleObj circleObj).symm (sumAssoc_symm_mem (halfCircle b))
  have ha₀ := isRealSet_companion (Tight.sumAssoc circleObj circleObj circleObj).symm
    (sumAssoc_symm_mem circleReal)
  have hf' : ∀ b, IsRealSet (tripleHalf b) (halfCircles b)
      (glue ((BordismBicat 1).monoidal.assocInvApp circleObj circleObj circleObj)
        (BordismB.sum I.mul (cylinder circle))) (leftF'Half ι b) :=
    fun b => (ha b).glue ((hH b).sum (hseg b))
  refine D.exists_isotopic_ofDiffeo_of_halves hD hR hf hf' hH (fun b => ⟨?_, ?_⟩) ?_
    pantsHalf_union ?_ (fun b => isRealSet_reverse (hH b)) ?_ ?_ exists_mem_halfCircle_notMem
    hS hF x he harc
  · exact isClosed_glueSet (isClosed_segmentSet (isClosed_tripleHalf b))
      (isClosed_sumSet (isClosed_pantsHalf hι b) (isClosed_segmentSet (isClosed_halfCircle b)))
  · exact isClosed_pantsHalf hι b
  · refine eq_univ_of_forall fun z => ?_
    rcases glue_cases _ _ z with ⟨c, rfl⟩ | ⟨p, rfl⟩
    · have hc' : ∀ w, w ∈ tripleHalf true ∨ w ∈ tripleHalf false := by
        rintro (w | w | w) <;> exact halfCircle_union.symm.subset (mem_univ w)
      exact (hc' _).imp (fun h => Or.inl (mem_image_of_mem _ h))
        fun h => Or.inl (mem_image_of_mem _ h)
    · rcases p with p | p
      · exact (pantsHalf_union.symm.subset (mem_univ p)).imp
          (fun h => Or.inr ⟨Sum.inl p, h, rfl⟩) fun h => Or.inr ⟨Sum.inl p, h, rfl⟩
      · exact (halfCircle_union.symm.subset (mem_univ _)).imp
          (fun h => Or.inr ⟨Sum.inr p, h, rfl⟩) fun h => Or.inr ⟨Sum.inr p, h, rfl⟩
  · rintro b (p | p)
    · rw [hr]
      exact cylinderFlip_mem_segmentSet circle (halfCircle b) p
    · rw [hr]
      rfl
  · intro b p
    rw [hrg]
    rfl
  · intro z
    refine (Iff.of_eq (congrArg (D.c z ∈ ·)
      ((glueSet_inter (hf true) (hf false) (hH true) (hH false)).trans (congrArg₂ glueSet
        ((sumSet_inter _ _ _ _).trans
          (congrArg₂ sumSet segmentSet_halfCircle_inter (pantsHalf_inter ι)))
        (pantsHalf_inter ι))))).trans ?_
    rw [hc]
    refine (hkeep z).trans (Iff.of_eq (congrArg (z ∈ ·) (Eq.symm ?_)))
    exact (glueSet_inter (hf' true) (hf' false) (hH true) (hH false)).trans (congrArg₂ glueSet
      ((glueSet_inter (ha true) (ha false) ((hH true).sum (hseg true))
        ((hH false).sum (hseg false))).trans (congrArg₂ glueSet segmentSet_tripleHalf_inter
          ((sumSet_inter _ _ _ _).trans
            (congrArg₂ sumSet (pantsHalf_inter ι) segmentSet_halfCircle_inter))))
      (pantsHalf_inter ι))

/-- **The left Frobeniusator is a mapping cylinder.** -/
theorem exists_ofDiffeo_leftFrobeniusator (hI : I.IsCircleInput) :
    ∃ p, I.data.frobeniusatorLeft = Class.ofDiffeo p := by
  obtain ⟨ι, hι, hα⟩ := exists_pants_keeps_assoc hI
  obtain ⟨e, hS, he⟩ := exists_isHalved_leftSource hι
  obtain ⟨arc, hF, harc⟩ := exists_isHalved_leftF hι
  obtain ⟨p, h, hp, -⟩ :=
    exists_isotopic_ofDiffeo_leftMate hI hι hα hS hF leftAnchor he harc
  exact exists_ofDiffeo_frobeniusatorLeft I.data ⟨p, hp⟩

end BordismPresentation.Rigidity
