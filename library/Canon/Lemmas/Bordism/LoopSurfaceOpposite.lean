/-
The connected surfaces of genus `g` with `n` boundary circles, with the opposite orientation.
-/
import Canon.Lemmas.Bordism.GenusOpposite
import Canon.Lemmas.Bordism.LoopSurface
import Canon.Lemmas.Bordism.SurfaceTheory

/-!
# The connected surfaces with `n` boundary circles, with the opposite orientation

A connected surface of genus `g` with `n` boundary circles is diffeomorphic to its mirror image.
In terms of classes: the class `BordismB.loopSurface g n` with the opposite orientation, whose
boundary is `n` circles with the opposite orientation, is the class `loopSurface g n` with its
boundary read through any orientation-preserving diffeomorphism from the `n` circles to the `n`
circles with the opposite orientation, for instance a reflection of each circle.  Indeed, the
opposite class read back through the inverse diffeomorphism is again a class of connected
surfaces of genus `g` with boundary `n` standard circles, and there is only one such class.

## Main results

* `BordismB.loopSurface_opposite`: the class of the connected surfaces of genus `g` with `n`
  boundary circles, with the opposite orientation.
* `BordismB.UnitarySurfaceTheory.star_loopFunction`: in a unitary topological quantum field
  theory in two dimensions, the map `y ↦ y*` carries the partition function of the connected
  surfaces of genus `g` with `n` boundary circles to its image under the map of any
  orientation-preserving diffeomorphism from the `n` circles to the `n` circles with the opposite
  orientation.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace BordismB

open ClosedOrientedManifold

/-- **The class of the connected surfaces of genus `g` with `n` boundary circles is carried to
its opposite by every orientation-preserving diffeomorphism from the `n` circles to the `n`
circles with the opposite orientation**: the surfaces of the class with the opposite orientation
are those of the class with their boundary read through the diffeomorphism. -/
theorem loopSurface_opposite (g n : ℕ)
    (τ : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (BraidRep.tensorPow circle n).reverse.carrier)
    (hτ : (BraidRep.tensorPow circle n).orientation.Preserves
      (BraidRep.tensorPow circle n).reverse.orientation τ) :
    (loopSurface g n).opposite = (loopSurface g n).comp (Hom.ofDiffeo τ hτ) := by
  have hgeo : IsGeometric (isoOfDiffeo τ hτ).symm := (isGeometric_isoOfDiffeo τ hτ).symm
  let s : 𝟙_ (ClosedOrientedManifold 1) ⟶ (BraidRep.tensorPow circle n).reverse :=
    (loopSurface g n).opposite
  have hc : Hom.compCount (s ≫ (isoOfDiffeo τ hτ).symm.hom) = 1 := by
    rw [hgeo.compCount_comp_hom]
    exact (Hom.compCount_opposite (loopSurface g n)).trans (compCount_loopSurface g n)
  have hs : Hom.genusSum (s ≫ (isoOfDiffeo τ hτ).symm.hom) = g := by
    rw [hgeo.genusSum_comp_hom]
    exact (Hom.genusSum_opposite (loopSurface g n)).trans (genusSum_loopSurface g n)
  have key : s ≫ (isoOfDiffeo τ hτ).inv = loopSurface g n := by
    have h := eq_loopSurface_of_compCount_eq_one _ hc
    rwa [hs] at h
  calc (loopSurface g n).opposite
      = (s ≫ (isoOfDiffeo τ hτ).inv) ≫ (isoOfDiffeo τ hτ).hom := by
        rw [Category.assoc, Iso.inv_hom_id]
        exact (Category.comp_id s).symm
    _ = (loopSurface g n).comp (Hom.ofDiffeo τ hτ) := by
        rw [key]
        rfl

namespace UnitarySurfaceTheory

/-- In a unitary topological quantum field theory in two dimensions, the map `y ↦ y*` carries
the partition function of the connected surfaces of genus `g` with `n` boundary circles to its
image under the map of any orientation-preserving diffeomorphism from the `n` circles to the `n`
circles with the opposite orientation. -/
theorem star_loopFunction (T : UnitarySurfaceTheory) (g n : ℕ)
    (τ : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (BraidRep.tensorPow circle n).reverse.carrier)
    (hτ : (BraidRep.tensorPow circle n).orientation.Preserves
      (BraidRep.tensorPow circle n).reverse.orientation τ) :
    T.star _ (T.loopFunction g n) = T.U τ hτ (T.loopFunction g n) := by
  rw [loopFunction, ← T.Z_opposite, loopSurface_opposite g n τ hτ, T.U_Z_comp_ofDiffeo]

end UnitarySurfaceTheory

end BordismB
