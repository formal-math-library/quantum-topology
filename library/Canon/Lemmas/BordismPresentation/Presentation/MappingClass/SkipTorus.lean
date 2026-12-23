/-
The skipped pair and the loop of the torus.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Braid
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.SkipBraid

/-!
# The skipped pair braids with the loop

Past the braiding the skipped pair of `m ≫ T` is the right tube, and a cell of the torus which
both slides carry stays itself.  So the skipped pair braids with such a cell when the right tube
does.

## Main definitions

* `BordismPresentation.MappingClass.skipHom`: cells of `T` on `m ≫ T` past the braiding.

## Main results

* `skipHom_rightTube`, `skipHom_of_mem`: the two values.
* `skipTwist_braid`: the braid relation.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- Automorphisms of `T` carried round the braiding of the inputs of `m ≫ T`. -/
def skipHom (h : D.IsRibbon) : Aut (torus D) →* Aut (D.mul ≫ torus D) :=
  (carryHom (iotaR h ≪≫ outerTorus D.mul D.braid (torus D)).symm).comp
    ((beforeHom (N.symmetric.braiding.bApp D.obj D.obj) _).comp
      ((carryHom (iotaL h)).comp (beforeHom D.mul (torus D))))

/-- The right tube goes to the skipped pair. -/
theorem skipHom_rightTube (h : D.IsRibbon) : skipHom h (rightTube D) = skipTwist D h := by
  have hK : (lastAut D).hom = lastPair D.mul D.assoc D.twist := by
    simp only [lastAut, carryHom_hom, beforeHom_hom, afterHom_hom, tensorAut_hom,
      lastPair, atLeft, rightInner, Iso.symm_inv, Iso.symm_hom]
    rfl
  rw [skipTwist_eq D h]
  simp only [skipHom, MonoidHom.comp_apply]
  refine congrArg (fun t => carryHom _ (beforeHom _ _ t)) (Iso.ext ?_)
  simp only [lastLeft, carryHom_hom, beforeHom_hom, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_inv, Iso.symm_hom, whiskerRightIso_inv, whiskerRightIso_hom, Category.assoc, hK]
  rw [Iso.inv_comp_eq, iotaL_rightTube h]

/-- A cell carried by both slides stays itself. -/
theorem skipHom_of_mem (h : D.IsRibbon) {b : Aut (torus D)} (hL : b ∈ carriedLeft h)
    (hR : b ∈ carriedRight h) : skipHom h b = beforeHom D.mul (torus D) b := by
  have hl : carryHom (iotaL h) (beforeHom D.mul (torus D) b) = onLeft D b := hL
  have hr : carryHom (iotaR h) (beforeHom D.mul (torus D) b) = onRight D b := hR
  simp only [skipHom, MonoidHom.comp_apply, hl]
  apply carryHom_injective (iotaR h)
  rw [hr]
  refine Iso.ext ?_
  simp only [carryHom_hom, beforeHom_hom, onLeft_hom, onRight_hom, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [← reassoc_of% outerTorus_natural (β := N.symmetric.braiding) D.mul D.braid b.hom,
    Iso.hom_inv_id, Category.comp_id]

/-- **The skipped pair braids with the loop**, as the right tube does. -/
theorem skipTwist_braid (h : D.IsRibbon) {b : Aut (torus D)} (hL : b ∈ carriedLeft h)
    (hR : b ∈ carriedRight h) (hd : rightTube D * b * rightTube D = b * rightTube D * b) :
    skipTwist D h * beforeHom D.mul (torus D) b * skipTwist D h =
      beforeHom D.mul (torus D) b * skipTwist D h * beforeHom D.mul (torus D) b := by
  rw [← skipHom_rightTube h, ← skipHom_of_mem h hL hR, ← map_mul, ← map_mul, hd, map_mul,
    map_mul]

end BordismPresentation.MappingClass
