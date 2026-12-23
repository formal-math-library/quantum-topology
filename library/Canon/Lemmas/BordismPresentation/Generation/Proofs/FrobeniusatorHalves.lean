/-
The left Frobeniusator over the halves of its two surfaces.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.CylinderOfHomeomorph
import Canon.Lemmas.BordismPresentation.Model.Rigidity.Equation
import Canon.Lemmas.BordismPresentation.Model.RealPoints

/-!
# The left Frobeniusator carries halves to halves

When the mate behind the left Frobeniusator is an isomorphism of surfaces whose inverse is
isotopic, keeping the ends, to a map which carries halves exactly to halves, so is the
Frobeniusator: the unitors at the two ends keep the halves.

## Main results

* `BordismPresentation.Generation.exists_isotopic_frobeniusatorLeft_of_mate`: the passage from
  the mate to the Frobeniusator.
-/

open CategoryTheory Bicategory Set BordismB BordismB.TwoBordism
open Oriented Oriented.CobBicat
open BordismPresentation.Model BordismPresentation.Rigidity

noncomputable section

namespace BordismPresentation.Generation

variable (D : ModularObjectData (BordismBicat 1))

/-- The source surface of the left Frobeniusator. -/
abbrev leftSource :=
  (BordismBicat 1).monoidal.tensorHom (𝟙 D.obj) D.comul ≫
    (BordismBicat 1).monoidal.assocInvApp D.obj D.obj D.obj ≫
      (BordismBicat 1).monoidal.tensorHom D.mul (𝟙 D.obj)

/-- **From the mate to the Frobeniusator.**  The sets of halves of the two surfaces, extended
by segments over the unit cylinders, are matched by the mate, so they are matched by the
Frobeniusator. -/
theorem exists_isotopic_frobeniusatorLeft_of_mate
    {RA : Bool → Set ((BordismBicat 1).monoidal.tensorObj D.obj D.obj).as.carrier}
    {X : Bool → Set (BordismB.carrier (leftSource D))}
    {Y : Bool → Set (BordismB.carrier (D.mul ≫ D.comul))}
    (hX : ∀ b, IsRealSet (RA b) (RA b) (leftSource D) (X b))
    (hY : ∀ b, IsRealSet (RA b) (RA b) (D.mul ≫ D.comul) (Y b))
    (hmate : ∃ p h, leftMate D = Class.ofDiffeo p ∧ IsotopicToInverse h p ∧
      ∀ b q, h q ∈ glueSet (X b) (segmentSet (RA b)) ↔
        q ∈ glueSet (segmentSet (RA b)) (Y b)) :
    ∃ p h, D.frobeniusatorLeft = Class.ofDiffeo p ∧ IsotopicToInverse h p ∧
      ∀ b q, h q ∈ X b ↔ q ∈ Y b := by
  obtain ⟨p, h, hp, hiso, hmem⟩ := hmate
  refine ⟨(rightUnitDiffeo _ 1 one_pos).symm.trans (p.trans (leftUnitDiffeo _ 1 one_pos)), _, ?_,
    hiso.conj (rightUnitDiffeo _ 1 one_pos).symm (leftUnitDiffeo _ 1 one_pos), fun b q => ?_⟩
  · rw [frobeniusatorLeft_eq_mate, hp]
    exact (congrArg (fun t => Class.vcomp _ t) (Class.vcomp_ofDiffeo _ _)).trans
      (Class.vcomp_ofDiffeo _ _)
  · refine ((rightUnitDiffeo_mem_iff (hX b) _).trans (hmem b _)).trans ?_
    refine (leftUnitDiffeo_mem_iff (hY b) _).symm.trans (Iff.of_eq (congrArg (· ∈ Y b) ?_))
    exact CollarDiffeo.apply_symm_apply _ q

end BordismPresentation.Generation
