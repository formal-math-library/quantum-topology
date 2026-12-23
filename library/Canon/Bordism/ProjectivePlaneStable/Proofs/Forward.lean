/-
In a `CP²`-stable theory the Gluck twist acts trivially.
-/
import Canon.Bordism.GluckTwist
import Canon.Bordism.ProjectivePlaneStable
import Canon.Lemmas.Bordism.GluckCriterion.TwistSum

/-!
# Stable theories do not see the Gluck twist

The mapping cylinder of the Gluck twist and the cylinder become equal after one sum with a
projective plane, so they are `CP²`-stably diffeomorphic.

## Main results

* `BordismB.TQFT.gluckTwistActsTrivially_of_isProjectivePlaneStable`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace BordismB

/-- Two bordisms with a common sum with a plane of either orientation are `CP²`-stably
diffeomorphic. -/
theorem IsProjectivePlaneStablyDiffeomorphic.of_common_sum {A B : ClosedOrientedManifold 3}
    {oS : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane} {W W' V : BordismB A B}
    (ho : oS = Kirby.ProjectivePlane.orientation ∨ oS = -Kirby.ProjectivePlane.orientation)
    (h : IsProjectivePlaneSum oS W V) (h' : IsProjectivePlaneSum oS W' V) :
    W.IsProjectivePlaneStablyDiffeomorphic W' := by
  rcases ho with rfl | rfl
  · exact ⟨1, 0, V, V, V, V, ⟨W, Equiv.refl W, h⟩, Equiv.refl V, ⟨W', Equiv.refl W', h'⟩,
      Equiv.refl V, Equiv.refl V⟩
  · exact ⟨0, 1, W, V, W', V, Equiv.refl W, ⟨W, Equiv.refl W, h⟩, Equiv.refl W',
      ⟨W', Equiv.refl W', h'⟩, Equiv.refl V⟩

namespace TQFT

open CategoryTheory

/-- In a `CP²`-stable theory the Gluck twist acts trivially. -/
theorem gluckTwistActsTrivially_of_isProjectivePlaneStable {k : Type u} [Field k]
    (Z : TQFT 3 (ModuleCat.{u} k)) (h : Z.IsProjectivePlaneStable) :
    Z.GluckTwistActsTrivially := by
  intro Y e τ hτ he hg
  obtain ⟨oS, V, ho, hW, hC⟩ := exists_isProjectivePlaneSum_gluckTwist Y e he τ hτ hg
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace Y.carrier := e.symm.toHomeomorph.surjective.connectedSpace
    e.symm.continuous
  have hI : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  have hc : ConnectedSpace (cylinder Y).carrier :=
    (cylinderDiffeomorph Y).symm.toHomeomorph.surjective.connectedSpace
      (cylinderDiffeomorph Y).symm.continuous
  have hmap : Z.map (Hom.ofDiffeo τ hτ) = 𝟙 (Z.obj Y) :=
    (h (ofDiffeo τ hτ) (cylinder Y) hc hc (.of_common_sum ho hW hC)).trans (Z.map_id Y)
  exact (congrArg ModuleCat.Hom.hom hmap).trans ModuleCat.hom_id

end TQFT

end BordismB
