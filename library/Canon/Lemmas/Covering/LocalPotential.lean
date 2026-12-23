/-
Potentials of a path transport near a point.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Covering.TransportPotential

/-!
# Local potentials of a path transport

On a locally path-connected, semilocally simply connected space every path transport has potentials
near every point: the transports of paths from the point inside a small path-connected open set.

## Main results

* `PathTransport.exists_isPotentialOn_nhds`: potentials near every point.
-/

namespace PathTransport

variable {X G : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] [Group G]
  (τ : PathTransport X G)

/-- On a semilocally simply connected space a path transport has a potential near every point. -/
theorem exists_isPotentialOn_nhds (hX : SemilocallySimplyConnected X) (x : X) :
    ∃ (U : Set X) (u : X → G), IsOpen U ∧ x ∈ U ∧ τ.IsPotentialOn U u := by
  classical
  obtain ⟨U, hUo, hxU, -, hUp, hUs⟩ := hX.exists_isOpen_isPathConnected (x := x) Filter.univ_mem
  refine ⟨U, fun y => if hy : y ∈ U then τ.toFun (hUp.joinedIn x hxU y hy).somePath else 1,
    hUo, hxU, fun a b γ hγ => ?_⟩
  have ha : a ∈ U := by simpa using hγ 0
  have hb : b ∈ U := by simpa using hγ 1
  simp only [dif_pos ha, dif_pos hb]
  rw [eq_inv_mul_iff_mul_eq, ← τ.map_trans]
  exact τ.map_homotopic (hUs _ _ (Path.trans_mem (hUp.joinedIn x hxU a ha).somePath_mem hγ)
    (hUp.joinedIn x hxU b hb).somePath_mem)

end PathTransport
