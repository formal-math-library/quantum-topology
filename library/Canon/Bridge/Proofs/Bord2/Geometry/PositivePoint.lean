/-
The positive point of the Moore model and that of oriented manifolds.
-/
import Canon.Bordism.PositivePoint
import Canon.Bridge.Proofs.Bord2.Geometry.Biequivalence
import Canon.Other.Proofs.TQFT.Extended.Point

/-!
# The positive point

The point of `ℓ²` with sign `1` is carried by an orientation-preserving diffeomorphism to the
positive point `BordismB.point`, so the two are equivalent objects of the bordism bicategory.

## Main results

* `Bridge.Bord2.exists_orientedDiffeo_point`: the diffeomorphism.
* `Bridge.Bord2.nonempty_equivalence_point`: the equivalence.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory Module Function

noncomputable section

namespace Bridge.Bord2

open Canon BordismB Oriented Oriented.CobBicat SignedSubmanifold

/-- The point of sign `1` is diffeomorphic to the positive point, preserving orientations. -/
theorem exists_orientedDiffeo_point :
    Nonempty (Tight (CobBicat.of (orientedPoints (BordismPoints.point (1 : ℤˣ))))
      (CobBicat.of BordismB.point)) := by
  set P := (BordismPoints.point (1 : ℤˣ)).toSubmanifold
  set c : P.Space := P.point 0 rfl
  have hsub : Subsingleton P.Space := ⟨fun x y => P.isEmbedding_incl.injective
    ((P.incl_mem x).trans (P.incl_mem y).symm)⟩
  let e : EuclideanSpace ℝ (Fin 0) ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.Space :=
    { toFun := fun _ => c
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      contMDiff_toFun := contMDiff_const
      contMDiff_invFun := contMDiff_const }
  have he : (Manifold.Orientation.euclidean 0).Preserves
      (Manifold.Orientation.ofOther P.orientation) e := fun q => by
    refine preservesAt_of_hasSign (s := 1) (e.mdifferentiable (by simp) q)
      finrank_euclideanSpace_fin Fin.elim0 ?_ ⟨P.incl_mem _, rfl⟩
    rw [orientationOfSign, if_pos rfl]
    show IsPositiveFrame (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 0))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)
      (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation) _
    rw [← Module.Basis.orientation_reindex]
    exact (congrArg (IsPositiveFrame _)
      (funext fun i => (Fin.cast finrank_euclideanSpace_fin i).elim0)).mpr
      (isPositiveFrame_orientation_self _)
  exact ⟨⟨e.symm, he.diffeomorph_symm⟩⟩

/-- The point of sign `1` and the positive point are equivalent in the bordism bicategory. -/
theorem nonempty_equivalence_point :
    Nonempty (CobBicat.of (orientedPoints (BordismPoints.point (1 : ℤˣ))) ≌
      CobBicat.of BordismB.point) := by
  obtain ⟨φ⟩ := exists_orientedDiffeo_point
  obtain ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ := areEquivalentObjects_of_tight φ
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩

end Bridge.Bord2
