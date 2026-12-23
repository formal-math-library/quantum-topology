/-
The values of points at families of planes are lawful.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Cocone
import Canon.Bridge.Proofs.SkeinHomology.Points.LawsInterchange
import Canon.Bridge.Proofs.SkeinHomology.Points.LawsMotion
import Canon.Bridge.Proofs.SkeinHomology.Points.LawsRelabel
import Canon.Bridge.Proofs.SkeinHomology.Points.LawsTwist

/-!
# The laws of the operations on points

With the twist of a ribbon category as balancing, the operations on the points and coupons at the
families of planes of a surface satisfy the laws of a cocone.

## Main statements

* `RibbonGraphB.laws_pointsOps`: the laws.
* `RibbonGraphB.arrow_mk_pointsOps_relabelAt_inPlanes`: renumbering as a morphism inside planes.
-/

open CategoryTheory MonoidalCategory TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w zM uS

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {M : Type zM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {S : Surface.{max uS zM} false} {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U)

/-- Renumbering is the image of renumbering in copies of the plane. -/
theorem arrow_mk_pointsOps_relabelAt_inPlanes {r : ℕ} (τ : Equiv.Perm (Fin r))
    (e : TamePlanes S r) (X : Fin r → C) :
    Arrow.mk ((pointsOps k θ hθ hι).relabelAt τ e X).hom = Arrow.mk ((SkeinCat.inPlanes k θ
      (pairwiseDisjoint_planeFamily (e.postcomp ι)) (planesWithin_postcomp hι e)).map
        ((relabelPlanes k θ hθ τ).hom.app (X ∘ τ))) := by
  have h : ((pointsOps k θ hθ hι).relabelAt τ e X).hom =
      ((relabelIso (whiskeringLeft_relabel_inv_comp (SkeinCat k θ U) τ)
        (configIso k θ hθ (relabelPlanes k θ hθ τ) hι)).hom.app ⟨e⟩).app X := rfl
  rw [h]
  refine (arrow_mk_relabelIso_hom_app (whiskeringLeft_relabel_inv_comp (SkeinCat k θ U) τ)
    (configIso k θ hθ (relabelPlanes k θ hθ τ) hι) ⟨e⟩ X).trans ?_
  exact arrow_mk_configIso_hom_app k θ hθ (relabelPlanes k θ hθ τ) hι e
    ((Canon.DiscTuple.relabel C τ).obj X)

/-- **The operations on points are lawful.** -/
theorem laws_pointsOps :
    letI := HalfPlane.balancedOfTwist θ hθ.1
    (pointsOps k θ hθ hι).Laws := by
  let : Canon.BalancedBraided C := HalfPlane.balancedOfTwist θ hθ.1
  exact {
    relabel_one := fun e _ X => relabelAt_one k θ hθ hι e X
    relabel_mul := fun τ τ' e _ X => relabelAt_mul k θ hθ hι τ τ' e X
    fuse_relabel := fun τ e _ X => relabelAt_fuseAt k θ hθ hι τ e X
    unit_relabel := fun τ e _ X => relabelAt_unitAt k θ hθ hι τ e X
    fuse_fuse := fun e _ a b c d T => fuseAt_fuseAt k θ hθ hι e a b c d T
    unit_unit := fun e _ T => unitAt_unitAt k θ hθ hι e T
    fuse_unit := fun e _ a b T => fuseAt_unitAt k θ hθ hι e a b T
    fuse_assoc := fun e _ a b c T => pointsOps_fuse_assoc k θ hθ hι e a b c T
    fuse_unit_left := fun e _ a T => pointsOps_fuse_unit_left k θ hθ hι e a T
    fuse_unit_right := fun e _ a T => pointsOps_fuse_unit_right k θ hθ hι e a T
    fuse_braiding := fun e _ a b T => pointsOps_fuse_braiding k θ hθ hι e a b T
    turn_twist := fun e _ a T => transportMotion_fullTurn k θ hθ hι e a T }

end RibbonGraphB

end
