/-
Compactly supported motions of the plane, read on the sphere.
-/
import Canon.Lemmas.Bordism.StereographicSphere
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# Motions of the Riemann sphere supported in the plane

A continuous family of homeomorphisms of the plane which begins at the identity and fixes the
outside of a disc extends to the sphere, fixing the point at infinity, and every stage preserves
the orientation.  This gives the turns about a point and the half twist of the holes at `0`
and `2` as orientation-preserving homeomorphisms of the sphere.

## Main results

* `BordismB.StereoSphere.sphereMap` and `BordismB.StereoSphere.preserves_sphereMap`.
* `BordismB.StereoSphere.turnMap`, `BordismB.StereoSphere.halfTwistMap`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Metric Set Filter

noncomputable section

namespace BordismB.StereoSphere

open Surface.Planar (profile turn turnHomeo halfTwist)

/-- A homeomorphism of the plane as one of the sphere, fixing the point at infinity. -/
def sphereMap (h : ℂ ≃ₜ ℂ) :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier :=
  model.symm.trans (h.onePointCongr.trans model)

theorem sphereMap_model (h : ℂ ≃ₜ ℂ) (z : ℂ) :
    sphereMap h (model (z : OnePoint ℂ)) = model (h z : OnePoint ℂ) := by
  simp [sphereMap]

theorem sphereMap_infty (h : ℂ ≃ₜ ℂ) :
    sphereMap h (model OnePoint.infty) = model OnePoint.infty := by
  simp [sphereMap]

/-- A family of homeomorphisms of the plane from the identity which fixes the outside of a disc
gives orientation-preserving homeomorphisms of the sphere. -/
theorem preserves_sphereMap {F : I → ℂ ≃ₜ ℂ} (hF : Continuous fun p : I × ℂ => F p.1 p.2)
    (h0 : ∀ z, F 0 z = z) {R : ℝ} (hR : ∀ t z, R ≤ ‖z‖ → F t z = z) (t : I) :
    (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
      (ClosedOrientedManifold.sphere 2).orientation (sphereMap (F t)) := by
  refine Surface.homeomorphPreserves_of_isotopy (F := fun s => sphereMap (F s)) ?_ ?_
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint) t
  · have hG : Continuous fun p : I × OnePoint ℂ => (F p.1).onePointCongr p.2 := by
      rw [continuous_iff_continuousAt]
      rintro ⟨s, x⟩
      induction x using OnePoint.rec with
      | infty =>
        have hN : {x : OnePoint ℂ | x ∉ ((↑) '' closedBall (0 : ℂ) R : Set (OnePoint ℂ))} ∈
            𝓝 (OnePoint.infty : OnePoint ℂ) :=
          (OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall,
            isCompact_closedBall _ _⟩).mem_nhds OnePoint.infty_notMem_image_coe
        refine continuous_snd.continuousAt.congr ?_
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hN] with p hp
        obtain ⟨s', y⟩ := p
        induction y using OnePoint.rec with
        | infty => rfl
        | coe z =>
          have hz : R < ‖z‖ := by
            by_contra h
            exact hp ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
          simp [hR s' z hz.le]
      | coe z =>
        have hopen : Topology.IsOpenEmbedding (Prod.map id (↑) : I × ℂ → I × OnePoint ℂ) :=
          Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
        refine (hopen.continuousAt_iff (x := (s, z))).1 ?_
        exact (OnePoint.continuous_coe.comp hF).continuousAt.congr
          (Eventually.of_forall fun p => by simp)
    exact model.continuous.comp (hG.comp
      (continuous_fst.prodMk (model.symm.continuous.comp continuous_snd)))
  · ext x
    obtain ⟨y, rfl⟩ := model.surjective x
    induction y using OnePoint.rec with
    | infty => simp [sphereMap_infty]
    | coe z => simp [sphereMap_model, h0]

/-- The turn about `a`, read on the sphere. -/
def turnMap (a : ℂ) (θ r s : ℝ) :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier :=
  sphereMap (turnHomeo a θ r s)

theorem continuous_turn_family (a : ℂ) (θ r s : ℝ) :
    Continuous fun p : ℝ × ℂ => turn a (p.1 * θ) r s p.2 := by
  have := Surface.Planar.continuous_profile r s
  unfold turn
  fun_prop

/-- A turn preserves the orientation of the sphere. -/
theorem preserves_turnMap (a : ℂ) (θ r s : ℝ) (hrs : r < s) :
    (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
      (ClosedOrientedManifold.sphere 2).orientation (turnMap a θ r s) := by
  have h := preserves_sphereMap (F := fun t : I => turnHomeo a ((t : ℝ) * θ) r s)
    (R := ‖a‖ + s) ?_ ?_ ?_ 1
  · simpa [turnMap] using h
  · exact (continuous_turn_family a θ r s).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · exact fun z => by simp [turnHomeo, turn]
  · intro t z hz
    exact Surface.Planar.turn_of_ge hrs (by linarith [norm_sub_norm_le z a])

/-- The half twist of the discs of radius `1/2` about `0` and `2`, on the sphere. -/
def halfTwistMap :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier :=
  ((turnMap 2 (-Real.pi) (1 / 2) (3 / 5)).trans (turnMap 0 (-Real.pi) (1 / 2) (3 / 5))).trans
    (turnMap 1 Real.pi (8 / 5) 2)

theorem preserves_halfTwistMap :
    (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
      (ClosedOrientedManifold.sphere 2).orientation halfTwistMap :=
  ((preserves_turnMap _ _ _ _ (by norm_num)).trans_of_isInteriorPoint
    (preserves_turnMap _ _ _ _ (by norm_num))
      fun _ _ => BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint
    (preserves_turnMap _ _ _ _ (by norm_num)) fun _ _ => BoundarylessManifold.isInteriorPoint

theorem halfTwistMap_model (z : ℂ) :
    halfTwistMap (model (z : OnePoint ℂ)) = model (1 + halfTwist (z - 1) : ℂ) := by
  have e : ∀ (a : ℂ) (θ r s : ℝ) (w : ℂ),
      turn (a + 1) θ r s (1 + w) = 1 + turn a θ r s w := fun a θ r s w => by
    simp only [turn, show 1 + w - (a + 1) = w - a by ring]
    ring
  simp only [halfTwistMap, turnMap, Homeomorph.trans_apply, sphereMap_model]
  change model (turn 1 _ _ _ (turn 0 _ _ _ (turn 2 _ _ _ z)) : ℂ) = _
  obtain ⟨w, rfl⟩ : ∃ w, z = 1 + w := ⟨z - 1, by ring⟩
  rw [show (2 : ℂ) = 1 + 1 by norm_num, e]
  have e0 : ∀ θ r s : ℝ, ∀ u : ℂ, turn 0 θ r s (1 + u) = 1 + turn (-1) θ r s u :=
    fun θ r s u => by simpa using e (-1) θ r s u
  have e1 : ∀ θ r s : ℝ, ∀ u : ℂ, turn 1 θ r s (1 + u) = 1 + turn 0 θ r s u :=
    fun θ r s u => by simpa using e 0 θ r s u
  rw [e0, e1, add_sub_cancel_left]
  rfl

end BordismB.StereoSphere
