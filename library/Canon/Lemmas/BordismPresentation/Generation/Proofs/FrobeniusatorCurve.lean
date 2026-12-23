/-
The left Frobeniusator carries the middle circle to the curve of the junction.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.FrobeniusatorHalves
import Canon.Lemmas.BordismPresentation.Generation.Proofs.FrobeniusatorSeam
import Canon.Lemmas.BordismPresentation.Model.Proofs.RigidityLeft

/-!
# The left Frobeniusator and the curve of the junction

The left Frobeniusator of an input of the circle is the mapping cylinder of an isomorphism from
`(1 ⊗ Δ) ≫ a⁻¹ ≫ (m ⊗ 1)` onto `m ≫ Δ` whose inverse is isotopic, keeping the ends, to a map
which keeps the halves.  So it carries the middle circle of the seam after `1 ⊗ Δ` to a curve
isotopic to the curve of the junction.

## Main results

* `BordismPresentation.Generation.exists_isotopic_middleSeam`: the statement for every positive
  depth of the circle.
-/

open scoped ContDiff
open CategoryTheory Bicategory Set
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open Manifold (halfLineMk)
open scoped CategoryTheory.Prod
open BordismPresentation.Model BordismPresentation.Rigidity

noncomputable section

namespace BordismPresentation.Generation

variable {I : BuildInput}

/-- **The left Frobeniusator carries the middle circle to the curve of the junction**, up to
isotopy fixing the ends. -/
theorem exists_isotopic_middleSeam (hI : I.IsCircleInput) {t : ℝ} (ht : 0 < t) :
    ∃ ι : BordismB.carrier I.mul → ℂ, IsStandardPants I.mul ι ∧
      ∃ p : CollarDiffeo (glue (splitPiece I.mul) (mergePiece I.mul))
          (glue I.mul (BordismB.reverse I.mul)),
        I.data.frobeniusatorLeft = Class.ofDiffeo p ∧
          IsotopicFixingEnds (glue I.mul (BordismB.reverse I.mul)) (p '' middleSeam I.mul t)
            (junctionCurve I.mul ι) := by
  obtain ⟨ι, hι, hα⟩ := exists_pants_keeps_assoc hI
  obtain ⟨e, hS, he⟩ := exists_isHalved_leftSource hι
  obtain ⟨arc, hF, harc⟩ := exists_isHalved_leftF hι
  have hY : ∀ b, IsRealSet (halfCircles b) (halfCircles b) (I.data.mul ≫ I.data.comul)
      (glueSet (pantsHalf ι b)
        (show Set (BordismB.reverse I.mul).carrier from pantsHalf ι b)) := fun b =>
    (isRealSet_pantsHalf hι b).glue (isRealSet_pantsHalf_reverse hι b)
  obtain ⟨p, h, hp, ⟨G, hG, hGb, hG0, hG1, hGe⟩, hmem⟩ :=
    exists_isotopic_frobeniusatorLeft_of_mate I.data (RA := halfCircles)
      (X := fun b => glueSet (leftRHalf ι b) (leftF'Half ι b))
      (fun b => (isRealSet_splitHalf hι b).glue (isRealSet_mergeHalf hι b)) hY
      (exists_isotopic_ofDiffeo_leftMate hI hι hα hS hF leftAnchor he harc)
  let p' : CollarDiffeo (glue (splitPiece I.mul) (mergePiece I.mul))
    (glue I.mul (BordismB.reverse I.mul)) := p
  let G' : unitInterval → (glue I.mul (BordismB.reverse I.mul)).carrier →
    (glue (splitPiece I.mul) (mergePiece I.mul)).carrier := G
  have hG' : Continuous fun q : unitInterval × (glue I.mul (BordismB.reverse I.mul)).carrier =>
    G' q.1 q.2 := hG
  refine ⟨ι, hι, p', hp, ?_⟩
  have hiso := isotopic_preimage_middleSeam (h := G' 0) (ι := ι)
    (hG'.comp (Continuous.prodMk_right 0)) (hGb 0) (hGe 0)
    (fun b q => (Iff.of_eq (congrArg (· ∈ _) (hG0 q))).trans (hmem b q)) ht hι
  have h₁ : G' 1 ⁻¹' middleSeam I.mul t = p' '' middleSeam I.mul t := by
    rw [show G' 1 = p'.symm from funext hG1]
    exact (p'.toDiffeomorph.toHomeomorph.image_eq_preimage_symm _).symm
  refine h₁ ▸ (IsotopicFixingEnds.of_family G' hG' hGb (fun s x hx => ?_) _).symm.trans hiso
  rw [← range_endsCollar_eq] at hx
  obtain ⟨z, rfl⟩ := hx
  exact (hGe s z).trans (hGe 0 z).symm

end BordismPresentation.Generation
