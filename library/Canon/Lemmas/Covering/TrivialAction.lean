/-
The trivial action of the one-element group as a covering space action.
-/
import Mathlib.Algebra.Module.PUnit
import Mathlib.Topology.Covering.Quotient

/-!
# The trivial action of the one-element group

Every space `E` is the orbit space of the trivial action of the one-element group on itself.
When `E` is simply connected, this exhibits `E` as its own universal cover, with trivial group of
covering transformations.

## Main results

* `Homeomorph.quotientPUnit E`: the homeomorphism from `E` onto its orbit space under the trivial
  action of the one-element group.
* `isQuotientCoveringMap_quotientMk_punit E`: the orbit map of this action is a quotient covering
  map.
-/

open Topology

variable (E : Type*) [TopologicalSpace E]

/-- The homeomorphism from a space onto its orbit space under the trivial action of the
one-element group. -/
def Homeomorph.quotientPUnit : E ≃ₜ MulAction.orbitRel.Quotient PUnit.{1} E where
  toFun := Quotient.mk _
  invFun := Quotient.lift id fun a b h => by
    obtain ⟨g, rfl⟩ := h
    rfl
  left_inv _ := rfl
  right_inv x := Quotient.inductionOn x fun _ => rfl
  continuous_toFun := continuous_quotient_mk'
  continuous_invFun := continuous_id.quotient_lift _

/-- The orbit map of the trivial action of the one-element group is a quotient covering map. -/
theorem isQuotientCoveringMap_quotientMk_punit :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel PUnit.{1} E)) PUnit.{1} where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul _ := continuous_id
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint _ := ⟨Set.univ, Filter.univ_mem, fun _ _ => Subsingleton.elim _ _⟩
