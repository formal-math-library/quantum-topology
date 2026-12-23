/-
Cutting the neck of a free circle on labelled states.
-/
import Canon.Bridge.Proofs.LevineZemke.MorseDots

/-!
# Neck cutting

On labelled states the identity is the sum of the two ways to replace a free circle by a new one
with a dot on one of the two.

## Main definitions

* `Canon.LinkHomology.rebirthChains`: the death of the last circle followed by its birth.

## Main results

* `Canon.LinkHomology.pointDot_mul_rebirthChains_add`: the neck is cut.
-/

noncomputable section

namespace Canon.LinkHomology

variable (R : Type*) [CommRing R]

/-- The death of the last circle followed by its birth. -/
def rebirthChains (D : LinkDiagram) : Module.End R (Chains R D.addCircle) :=
  birthChains R D ∘ₗ deathChains R D

/-- **Cutting the neck of a free circle**: the identity is the sum of the two ways to replace the
circle by a new one with a dot on one of the two. -/
theorem pointDot_mul_rebirthChains_add (D : LinkDiagram) :
    pointDot R D.addCircle (newPoint D) * rebirthChains R D +
      rebirthChains R D * pointDot R D.addCircle (newPoint D) = 1 := by
  set X := pointDot R D.addCircle (newPoint D)
  have hkept : ∀ p, rebirthChains R D * pointDot R D.addCircle (keptPoint D p) =
      pointDot R D.addCircle (keptPoint D p) * rebirthChains R D := fun p => by
    rw [rebirthChains, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc,
      deathChains_comp_pointDot, ← LinearMap.comp_assoc, birthChains_comp_pointDot,
      LinearMap.comp_assoc]
  have hcomm : ∀ p, (X * rebirthChains R D + rebirthChains R D * X) * pointDot R D.addCircle p =
      pointDot R D.addCircle p * (X * rebirthChains R D + rebirthChains R D * X) := by
    have hk : ∀ p, (X * rebirthChains R D + rebirthChains R D * X) *
        pointDot R D.addCircle (keptPoint D p) = pointDot R D.addCircle (keptPoint D p) *
          (X * rebirthChains R D + rebirthChains R D * X) := fun p => by
      have hX : X * pointDot R D.addCircle (keptPoint D p) =
          pointDot R D.addCircle (keptPoint D p) * X := pointDot_comm R _ _ _
      rw [add_mul, mul_add, mul_assoc, hkept, ← mul_assoc, hX, mul_assoc,
        mul_assoc (rebirthChains R D), hX, ← mul_assoc (rebirthChains R D), hkept, mul_assoc]
    have hn : (X * rebirthChains R D + rebirthChains R D * X) * X =
        X * (X * rebirthChains R D + rebirthChains R D * X) := by
      have h0 : X * X = 0 := pointDot_mul_self _ _
      rw [add_mul, mul_add, mul_assoc _ X X, h0, mul_zero, ← mul_assoc X X, h0, zero_mul, zero_add,
        add_zero, mul_assoc]
    rintro (x | i)
    · exact hk (.inl x)
    · revert i
      show ∀ i : Fin (D.numFreeCircles + 1), _
      intro i
      induction i using Fin.lastCases with
      | last => exact hn
      | cast i => exact hk (.inr i)
  refine linearMap_ext_pointDot (fun p => pointDot R D.addCircle p) (fun p => hcomm p)
    (fun p => rfl) fun B => ?_
  have h1 : rebirthChains R D (onesChain R D.addCircle B) = 0 :=
    (congrArg (birthChains R D) (deathChains_onesChain R D B)).trans (map_zero _)
  have h2 : rebirthChains R D (X (onesChain R D.addCircle B)) = onesChain R D.addCircle B :=
    (congrArg (birthChains R D) (deathChains_pointDot_onesChain R D B)).trans
      (birthChains_onesChain R D B)
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, h1, h2, map_zero, zero_add,
    Module.End.one_apply]

end Canon.LinkHomology

end
