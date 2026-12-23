/-
The base of a quotient covering map as the orbit space of its group.
-/
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The base of a quotient covering map is the orbit space

A quotient covering map `f : E → X` for the action of a group `G` on `E` identifies `X` with the
orbit space `E/G`.

## Main results

* `IsQuotientCoveringMap.quotientMk`: the orbit map `E → E/G` is then a quotient covering map.
* `IsQuotientCoveringMap.homeomorphQuotient`: the homeomorphism from `X` onto `E/G` that sends
  `f p` to the orbit of `p`.
-/

open Topology

namespace IsQuotientCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {G : Type*} [Group G]
  [MulAction G E] {f : E → X}

/-- The orbit map of the action of the group of a quotient covering map is a quotient covering
map. -/
theorem quotientMk (hf : IsQuotientCoveringMap f G) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G E)) G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul := hf.continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint := hf.disjoint

/-- The map from the orbit space to the base induced by a quotient covering map is a
homeomorphism. -/
theorem isHomeomorph_quotientLift (hf : IsQuotientCoveringMap f G) :
    IsHomeomorph (Quotient.lift f fun _ _ h => hf.apply_eq_iff_mem_orbit.2 h :
      MulAction.orbitRel.Quotient G E → X) := by
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨?_, ?_⟩
  · exact IsQuotientMap.of_comp continuous_quotient_mk'
      (hf.continuous.quotient_lift _) hf.toIsQuotientMap
  · intro a b
    induction a using Quotient.inductionOn with | _ p =>
    induction b using Quotient.inductionOn with | _ q =>
    exact fun h => Quotient.sound (hf.apply_eq_iff_mem_orbit.1 h)

/-- The homeomorphism from the base of a quotient covering map onto the orbit space of its
group: the image of a point `p` is sent to the orbit of `p`. -/
noncomputable def homeomorphQuotient (hf : IsQuotientCoveringMap f G) :
    X ≃ₜ MulAction.orbitRel.Quotient G E :=
  (hf.isHomeomorph_quotientLift.homeomorph _).symm

/-- The inverse of the homeomorphism onto the orbit space sends the orbit of a point to its
image. -/
theorem homeomorphQuotient_symm_mk (hf : IsQuotientCoveringMap f G) (p : E) :
    hf.homeomorphQuotient.symm (Quotient.mk _ p) = f p :=
  rfl

/-- The homeomorphism onto the orbit space sends the image of a point to its orbit. -/
theorem homeomorphQuotient_apply (hf : IsQuotientCoveringMap f G) (p : E) :
    hf.homeomorphQuotient (f p) = Quotient.mk _ p :=
  ((Homeomorph.symm_apply_eq _).1 (hf.homeomorphQuotient_symm_mk p)).symm

end IsQuotientCoveringMap
