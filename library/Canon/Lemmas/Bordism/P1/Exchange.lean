/-
The exchange of two spheres.
-/
import Canon.Bordism.P1.Cylinder
import Canon.Bordism.P1.Relabel
import Canon.Lemmas.Bordism.P1.Coherence
import Canon.Lemmas.FurtherTheory.SphereSpin
import Canon.Lemmas.Manifold.P1Sphere
import Canon.Lemmas.SpinTQFT.Rigid.BordismSum

/-!
# The exchange of two spheres

The cylinder over two copies of the 2-sphere connects each sphere of the incoming end with the same
sphere of the outgoing end.  If one end is read through the exchange of the two spheres, which
carries the p₁-structure and the spin structure, it connects each sphere with the other one.

## Main results

* `BordismB.joined_cylinder_iff`: points of the ends connected in a cylinder.
* `BordismB.exists_exchange`: the two spheres.
-/

open Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- Points of the two ends of a cylinder are connected exactly if they are so in the surface. -/
theorem joined_cylinder_iff (M : ClosedOrientedManifold 2) (x y : M.carrier) :
    Joined ((cylinder M).inCollar (halfLineMk 0, x)) ((cylinder M).outCollar (halfLineMk 0, y)) ↔
      Joined x y := by
  refine ⟨fun h => h.map (P1Cylinder.contMDiff_proj M).continuous, fun ⟨γ⟩ => ?_⟩
  have := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  exact Joined.map (x := cylinderInCollar M.carrier (halfLineMk 0, x))
    (y := cylinderOutCollar M.carrier (halfLineMk 0, y))
    ⟨(PathConnectedSpace.somePath _ _).prod γ⟩ (cylinderDiffeomorph M).symm.continuous

/-- **The exchange of two spheres**: a surface with both structures and an involution `f` that
carries them to themselves, but moves a point to another component. -/
theorem exists_exchange : ∃ (M : P1Surface) (σ : RigidSpinStructure M.manifold.orientation)
    (f : M.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.manifold.carrier), M.Preserves M f ∧
      σ.IsPullback f σ univ ∧ (∀ x, f (f x) = x) ∧ ∃ x, ¬ Joined (f x) x := by
  let S : SpinSurface := ⟨{ carrier := P1Sphere.S2, orientation := sphereOrientation 2 },
    Sphere.nonempty_rigidSpinStructure.some⟩
  let M : P1Surface := ⟨S.surface, P1Sphere.sphere⟩
  obtain ⟨σ, h, h'⟩ := S.exists_sum S
  refine ⟨M.sum M, σ, _, P1Surface.preserves_sumComm M M, S.isPullback_sumComm h h',
    Sum.swap_swap, Sum.inl P1Sphere.pole, fun ⟨γ⟩ => ?_⟩
  obtain ⟨y, hy⟩ := ((isClopen_range_inl.preimage γ.continuous).eq_univ
    ⟨1, P1Sphere.pole, γ.target.symm⟩).symm.subset (mem_univ 0)
  exact Sum.inl_ne_inr (hy.trans γ.source)

end BordismB
