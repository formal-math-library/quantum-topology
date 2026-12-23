/-
The genus of a bordism whose underlying space is an annulus.
-/
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Topology.BruschlinskyCylinder

/-!
# Annuli have genus zero

A two-dimensional bordism whose underlying space is homeomorphic to the annulus
`Circle × [0, 1]` is connected and has genus zero, whatever its ends and its collars are: the
classes of maps of the annulus to the circle are detected by the degree along one circle, so that
they form a group of rank at most one, and the genus is half the rank of a subgroup.

## Main results

* `BordismB.connectedSpace_of_homeomorph_annulus`: such a bordism is connected.
* `BordismB.genus_eq_zero_of_homeomorph_annulus`: such a bordism has genus zero.
-/

open Module Bruschlinsky

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1} (W : BordismB M N)

/-- A bordism whose underlying space is homeomorphic to the annulus `Circle × [0, 1]` is
connected. -/
theorem connectedSpace_of_homeomorph_annulus (e : W.carrier ≃ₜ Circle × unitInterval) :
    ConnectedSpace W.carrier :=
  e.symm.surjective.connectedSpace e.symm.continuous

/-- A bordism whose underlying space is homeomorphic to the annulus `Circle × [0, 1]` has genus
zero: the classes of maps to the circle inject into the integers, by the degree along the circle
`Circle × {0}`. -/
theorem genus_eq_zero_of_homeomorph_annulus (e : W.carrier ≃ₜ Circle × unitInterval)
    (c : ConnectedComponents W.carrier) : genus W c = 0 := by
  let e' : W.carrier ≃ₜ unitInterval × Circle := e.trans (Homeomorph.prodComm _ _)
  let s : C(Circle, W.carrier) := ⟨fun z => e'.symm (0, z), by fun_prop⟩
  have hs : Function.Bijective (pullback s) :=
    bijective_pullback_of_homeomorph_prod e' s 0 fun z => e'.apply_symm_apply _
  let f : genusModule W c →ₗ[ℤ] ℤ :=
    (degree (ContinuousMap.id Circle)).comp ((pullback s).comp (genusModule W c).subtype)
  have hf : Function.Injective f :=
    degree_id_injective.comp (hs.1.comp (genusModule W c).injective_subtype)
  have h1 : finrank ℤ (genusModule W c) ≤ finrank ℤ ℤ :=
    LinearMap.finrank_le_finrank_of_injective hf
  rw [finrank_self] at h1
  rw [genus]
  omega

end BordismB
