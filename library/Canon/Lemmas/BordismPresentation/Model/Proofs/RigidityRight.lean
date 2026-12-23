/-
The right Frobeniusator is a mapping cylinder.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.MateHalves
import Canon.Lemmas.BordismPresentation.Model.Proofs.MiddleReal
import Canon.Lemmas.BordismPresentation.Model.Rigidity.HalfInter
import Canon.Lemmas.BordismPresentation.Model.Rigidity.RightHalved
import Canon.Lemmas.BordismPresentation.Model.Rigidity.RightShape

/-!
# The right Frobeniusator is a mapping cylinder

The isomorphism behind the right Frobeniusator keeps the real points of a standard model of the
pants, so its mate is a mapping cylinder by the criterion of halves, and so is the Frobeniusator.

## Main results

* `BordismPresentation.Rigidity.exists_ofDiffeo_rightMate`: the mate.
* `BordismPresentation.Rigidity.exists_ofDiffeo_frobeniusatorRight_of_isCircleInput`: the right
  Frobeniusator.
-/

open scoped Manifold ContDiff unitInterval
open Set Function BordismB BordismB.TwoBordism
open Oriented Oriented.CobBicat
open Manifold (halfLineMk)
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Rigidity

/-- The halves of the three circles at the seam. -/
abbrev threeHalves (b : Bool) : Set ((circle.sum circle).sum circle).carrier :=
  endSum (M := circle.sum circle) (M' := circle) (halfCircles b) (halfCircle b)

variable {B : BuildInput}

/-- The halves of `Δ ⊗ 1`. -/
abbrev rightR (ι : BordismB.carrier B.mul → ℂ) (b : Bool) :
    Set (BordismB.sum (BordismB.reverse B.mul) (cylinder circle)).carrier :=
  sumSet (pantsHalf ι b) (segmentSet (halfCircle b))

/-- The halves of `m ⊗ 1`. -/
abbrev rightF (ι : BordismB.carrier B.mul → ℂ) (b : Bool) :
    Set (BordismB.sum B.mul (cylinder circle)).carrier :=
  sumSet (pantsHalf ι b) (segmentSet (halfCircle b))

/-- The halves of `a ≫ (1 ⊗ m)`. -/
abbrev rightF' (ι : BordismB.carrier B.mul → ℂ) (b : Bool) :
    Set (glue ((BordismBicat 1).monoidal.assocApp circleObj circleObj circleObj)
      (BordismB.sum (cylinder circle) B.mul)).carrier :=
  glueSet (companionSet (Tight.sumAssoc circleObj circleObj circleObj) (threeHalves b))
    (sumSet (segmentSet (halfCircle b)) (pantsHalf ι b))

/-- **The right mate is a mapping cylinder.** -/
theorem exists_ofDiffeo_rightMate (hB : B.IsCircleInput) :
    ∃ p, rightMate B.data = Class.ofDiffeo p := by
  obtain ⟨ι, hι, hα⟩ := exists_pants_keeps_assoc hB
  obtain ⟨k, hk, hkeep⟩ := exists_rightAssoc_keeps (D := B.data) (RD := circleReal)
    (Rm := {p | (ι p).im = 0}) (isRealSet_pants hι) hα
  obtain ⟨D, hr, hrg, hc, hD⟩ := exists_mateData_rightMate hB hk
  obtain ⟨e, hS, he⟩ := exists_isHalved_rightS hι
  obtain ⟨arc, hF, harc⟩ := exists_isHalved_rightF hι
  have hcyl : ∀ b, IsRealSet (halfCircle b) (halfCircle b) (cylinder circle)
      (segmentSet (halfCircle b)) := fun b => isRealSet_segmentSet _
  have hm := fun b => isRealSet_pantsHalf hι b
  have ha : ∀ b, IsRealSet (threeHalves b) (endSum (M := circle)
      (M' := circle.sum circle) (halfCircle b) (halfCircles b))
      ((BordismBicat 1).monoidal.assocApp circleObj circleObj circleObj)
      (companionSet (Tight.sumAssoc circleObj circleObj circleObj) (threeHalves b)) := fun b =>
    isRealSet_companion _ (sumAssoc_mem (halfCircle b) (halfCircle b) (halfCircle b))
  have hR : ∀ b, IsRealSet (halfCircles b) (threeHalves b)
      (BordismB.sum (BordismB.reverse B.mul) (cylinder circle)) (rightR ι b) := fun b =>
    (isRealSet_reverse (hm b)).sum (hcyl b)
  have hf : ∀ b, IsRealSet (threeHalves b) (halfCircles b)
      (BordismB.sum B.mul (cylinder circle)) (rightF ι b) := fun b => (hm b).sum (hcyl b)
  have hsum : ∀ b, IsRealSet (endSum (M := circle) (M' := circle.sum circle)
      (halfCircle b) (halfCircles b)) (halfCircles b)
      (BordismB.sum (cylinder circle) B.mul)
      (sumSet (segmentSet (halfCircle b)) (pantsHalf ι b)) := fun b => (hcyl b).sum (hm b)
  have hf' : ∀ b, IsRealSet (threeHalves b) (halfCircles b) _ (rightF' ι b) := fun b =>
    (ha b).glue (hsum b)
  have hccl : ∀ b, IsClosed (halfCircle b) := fun b =>
    (isClosed_halfPlane b).preimage continuous_circleVal
  have hcsu : segmentSet (halfCircle true) ∪ segmentSet (halfCircle false) = univ :=
    eq_univ_of_forall fun z => halfCircle_union.symm.subset (mem_univ _)
  have hthree : threeHalves true ∪ threeHalves false = univ := by
    refine eq_univ_of_forall ?_
    rintro ((w | w) | w) <;> exact halfCircle_union.symm.subset (mem_univ w)
  refine Exists.imp (fun p ⟨_, hp, _⟩ => hp) (D.exists_isotopic_ofDiffeo_of_halves hD hR hf hf' hm
    (fun b => ?_) ?_ pantsHalf_union (fun b z => ?_) (fun b => isRealSet_reverse (hm b))
    (fun b z => ?_) (fun z => ?_) (fun b => ?_) hS hF rightAnchor he harc)
  · exact ⟨isClosed_glueSet (isClosed_segmentSet (isClosed_sum_iff.2
      ⟨isClosed_sum_iff.2 ⟨hccl b, hccl b⟩, hccl b⟩))
      (isClosed_sumSet (isClosed_segmentSet (hccl b)) (isClosed_pantsHalf hι b)),
      isClosed_pantsHalf hι b⟩
  · refine eq_univ_of_forall fun z => ?_
    rcases glue_cases _ _ z with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact (hthree.symm.subset (mem_univ (cylinderDiffeomorph _ q).2)).imp
        (fun h => .inl (mem_image_of_mem _ h)) fun h => .inl (mem_image_of_mem _ h)
    · rcases q with q | q
      · exact (hcsu.symm.subset (mem_univ q)).imp
          (fun h => .inr ⟨_, (show Sum.inl q ∈ sumSet _ _ from h), rfl⟩)
          fun h => .inr ⟨_, (show Sum.inl q ∈ sumSet _ _ from h), rfl⟩
      · exact (pantsHalf_union.symm.subset (mem_univ q)).imp
          (fun h => .inr ⟨_, (show Sum.inr q ∈ sumSet _ _ from h), rfl⟩)
          fun h => .inr ⟨_, (show Sum.inr q ∈ sumSet _ _ from h), rfl⟩
  · rw [hr]
    rcases z with z | z <;> rfl
  · rw [hrg]
    rfl
  · have h3 : threeHalves true ∩ threeHalves false =
        endSum (M := circle.sum circle) (M' := circle)
          (endSum (M := circle) (M' := circle) circleReal circleReal) circleReal := by
      ext ((w | w) | w) <;> exact Set.ext_iff.1 halfCircle_inter w
    have hseg : segmentSet (halfCircle true) ∩ segmentSet (halfCircle false) =
        segmentSet circleReal := by
      ext z
      exact Set.ext_iff.1 halfCircle_inter _
    have hcomp : companionSet (Tight.sumAssoc circleObj circleObj circleObj) (threeHalves true) ∩
        companionSet (Tight.sumAssoc circleObj circleObj circleObj) (threeHalves false) =
      companionSet (Tight.sumAssoc circleObj circleObj circleObj)
        (endSum (M := circle.sum circle) (M' := circle)
          (endSum (M := circle) (M' := circle) circleReal circleReal) circleReal) :=
      congrArg (companionSet (Tight.sumAssoc circleObj circleObj circleObj)) h3
    have e₁ := (glueSet_inter (hf true) (hf false) (hm true) (hm false)).trans
      (congrArg₂ glueSet ((sumSet_inter _ _ _ _).trans
        (congrArg₂ sumSet (pantsHalf_inter ι) hseg)) (pantsHalf_inter ι))
    have e₂ := (glueSet_inter (hf' true) (hf' false) (hm true) (hm false)).trans
      (congrArg₂ glueSet ((glueSet_inter (ha true) (ha false) (hsum true) (hsum false)).trans
        (congrArg₂ glueSet hcomp ((sumSet_inter _ _ _ _).trans
          (congrArg₂ sumSet hseg (pantsHalf_inter ι))))) (pantsHalf_inter ι))
    exact ((Iff.of_eq (congrArg (· ∈ _) (hc z))).trans (Set.ext_iff.1 e₁ _)).trans
      ((hkeep z).trans (Set.ext_iff.1 e₂ z).symm)
  · refine ⟨(⟨⟨0, if b then 1 else -1⟩, ?_⟩ : Circle), ?_, ?_⟩
    · rw [Submonoid.unitSphere, ← Submonoid.mem_carrier]
      refine mem_sphere_zero_iff_norm.2 ?_
      cases b <;> simp [Complex.norm_def, Complex.normSq_mk]
    · show (⟨0, if b then 1 else -1⟩ : ℂ) ∈ halfPlane b
      cases b <;> simp [halfPlane]
    · show (⟨0, if b then 1 else -1⟩ : ℂ) ∉ halfPlane (!b)
      cases b <;> simp [halfPlane]

/-- **The right Frobeniusator is a mapping cylinder.** -/
theorem exists_ofDiffeo_frobeniusatorRight_of_isCircleInput (hB : B.IsCircleInput) :
    ∃ p, B.data.frobeniusatorRight = Class.ofDiffeo p :=
  exists_ofDiffeo_frobeniusatorRight B.data (exists_ofDiffeo_rightMate hB)

end BordismPresentation.Rigidity
