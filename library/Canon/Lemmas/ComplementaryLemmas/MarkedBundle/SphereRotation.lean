/-
The map of the unit quaternions to the rotations of space is not null-homotopic.
-/
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.UnitQuaternion
import Canon.Lemmas.Brouwer.Sphere
import Mathlib.Topology.Homotopy.Lifting

/-!
# The unit quaternions over the group of rotations

* `ContinuousMap.not_nullhomotopic_of_isCoveringMap`: a covering map by a connected space that does
  not contract to a point is not null-homotopic.
* `ComplementaryLemmas.AddedInstanton.not_nullhomotopic_ofUnitQuaternion`: so the map that takes a unit
  quaternion to its rotation of space is not null-homotopic.
-/

open Set Metric Topology Published2.Rotation
open scoped Quaternion

/-- A covering map whose domain is connected and does not contract to a point is not
null-homotopic. -/
theorem ContinuousMap.not_nullhomotopic_of_isCoveringMap {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [ConnectedSpace E] {p : C(E, X)} (hp : IsCoveringMap p)
    (h : ¬ (ContinuousMap.id E).Nullhomotopic) : ¬ p.Nullhomotopic := by
  rintro ⟨x, ⟨H⟩⟩
  have h0 : ∀ a, H.toContinuousMap (0, a) = p (ContinuousMap.id E a) := fun a => H.apply_zero a
  let L := hp.liftHomotopy H.toContinuousMap (ContinuousMap.id E) h0
  have h1 : ∀ a, p (L (1, a)) = x := fun a =>
    (congrFun (hp.liftHomotopy_lifts _ _ h0) (1, a)).trans (H.apply_one a)
  obtain ⟨a⟩ : Nonempty E := inferInstance
  exact h ⟨L (1, a), ⟨⟨L, fun b => hp.liftHomotopy_zero _ _ h0 b, fun b => hp.const_of_comp
    (L.continuous.comp (continuous_const.prodMk continuous_id))
    (fun b c => (h1 b).trans (h1 c).symm) b a⟩⟩⟩

namespace ComplementaryLemmas.AddedInstanton

/-- The map from the unit quaternions to the rotations of space is not null-homotopic. -/
theorem not_nullhomotopic_ofUnitQuaternion :
    ¬ (⟨ofUnitQuaternion, continuous_ofUnitQuaternion⟩ : C(_, _)).Nullhomotopic := by
  have := Quaternion.simplyConnectedSpace_sphere
  refine ContinuousMap.not_nullhomotopic_of_isCoveringMap ?_ Brouwer.not_nullhomotopic_id_sphere
  have h2 : IsQuotientMap ofUnitQuaternion := continuous_ofUnitQuaternion.isClosedMap.isQuotientMap
    continuous_ofUnitQuaternion ofUnitQuaternion_surjective
  have h3 : (ofUnitQuaternion.ker : Set (sphere (0 : ℍ[ℝ]) 1)) ⊆ {1, -1} := fun q hq =>
    ofUnitQuaternion_eq_iff.1 ((map_one _).trans (MonoidHom.mem_ker.1 hq).symm)
  exact (h2.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    ((Set.toFinite {1, -1}).subset h3).isDiscrete).isCoveringMap

end ComplementaryLemmas.AddedInstanton
