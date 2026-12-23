import Canon.Lemmas.Coxeter.GeometricLiftable
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# The canonical representation of a Coxeter group and the Tits cone

The Coxeter group `W` of a Coxeter matrix acts on the real vector space `V` with basis
`(e_s)` by the reflections `v ↦ v - 2⟨e_s, v⟩ e_s` for the bilinear form with
`⟨e_s, e_t⟩ = -cos (π / m_st)`, and on the dual space `V*` by the contragredient action. The Tits
cone is the union in `V*` of the translates of the closed chamber.

## Main definitions

* `CoxeterMatrix.titsRepresentation`: the action on `V`, in coordinates.
* `CoxeterMatrix.dualTitsRepresentation`: the action on `V*`, in coordinates.
* `CoxeterMatrix.titsCone`: the Tits cone.
-/

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The **canonical representation** (geometric or Tits representation) of the Coxeter group of
`M` on `V = ⊕_s ℝ e_s`, for a finite index set: the generator `s` acts by
`v ↦ v - 2⟨e_s, v⟩ e_s`, where `⟨e_s, e_t⟩ = -cos (π / m_st)`, read as `-1` for an infinite
`m_st`. A vector is written by its coordinates in the basis `(e_s)`.

See more: paris-braid-groups-artin p.15 ; paris-braid-groups-artin p.16
Convention: an infinite `m_st` is the entry `0` of `M`, as in Mathlib; `V` is written `B → ℝ` through the basis `(e_s)`, so that it has the topology of a finite-dimensional space. -/
noncomputable def titsRepresentation [Finite B] : Representation ℝ M.Group (B → ℝ) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ B).conjRingEquiv.toMonoidHom.comp
    (M.geometricRepresentation M.toCoxeterSystem M.isLiftable_geometricReflection)

/-- The **contragredient** of the canonical representation, on the dual space `V*`:
`(w f)(v) = f (w⁻¹ v)`. A linear form `f` on `V = ⊕_s ℝ e_s` is written by its values
`(f e_s)_s`.

See more: standard textbooks
Convention: `V*` is written `B → ℝ` through `f ↦ (f e_s)_s`, with the product topology. -/
noncomputable def dualTitsRepresentation : Representation ℝ M.Group (B → ℝ) :=
  (Finsupp.llift ℝ ℝ ℝ B).symm.conjRingEquiv.toMonoidHom.comp
    (M.geometricRepresentation M.toCoxeterSystem M.isLiftable_geometricReflection).dual

/-- The **Tits cone** of the Coxeter group of `M`: the union, over the elements `w` of the group,
of the translates `w (closure C)` in `V*` of the closure of the chamber
`C = {f | ∀ s, 0 < f e_s}`.

See more: standard textbooks
See more: paris-braid-groups-artin p.20
Convention: the cone lies in the dual space `V*`, written `B → ℝ` through `f ↦ (f e_s)_s`; it is the whole cone, not its interior. -/
def titsCone : Set (B → ℝ) :=
  ⋃ w : M.Group, M.dualTitsRepresentation w '' closure {f | ∀ s, 0 < f s}

end CoxeterMatrix
