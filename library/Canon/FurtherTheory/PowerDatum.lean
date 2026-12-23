/-
The weights, the form and the simple roots of a power of a reductive group.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi

/-!
# The power of a group

The quantum group of a reductive group `G` depends on its Cartan subalgebra `𝔥`, the set `Λ` of its
weights, the form `B` on the dual of `𝔥` and the simple roots `α`. This file has the same data for
the power `G ^ V`, with one factor for each element of a finite type `V`, whose Cartan subalgebra is
`V → 𝔥`.

## Main definitions

* `FurtherTheory.powerLattice V Λ`, `FurtherTheory.powerForm V B`, `FurtherTheory.powerRoot V α`:
  the weights, the form and the simple roots of the power.
-/

noncomputable section

namespace FurtherTheory

variable {V : Type*} {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}

open Classical in
/-- The restriction of a linear form on `V → 𝔥` to the factor at `v`. -/
def factorWeight (v : V) : Module.Dual ℂ (V → 𝔥) →ₗ[ℂ] Module.Dual ℂ 𝔥 :=
  (LinearMap.single ℂ (fun _ => 𝔥) v).dualMap

variable (V) in
/-- The **weights of a power** `G ^ V` of a group, with `V` finite: the linear forms on `V → 𝔥`
whose restriction to each factor is a weight of `G`.

See more: standard textbooks -/
def powerLattice (Λ : AddSubgroup (Module.Dual ℂ 𝔥)) : AddSubgroup (Module.Dual ℂ (V → 𝔥)) :=
  ⨅ v, Λ.comap (factorWeight v).toAddMonoidHom

variable (V) in
/-- The **form of a power** `G ^ V` of a group with the form `B` on its weights: the sum over the
factors of the values of `B` on the restrictions of two weights, so that different factors are
orthogonal.

See more: standard textbooks -/
def powerForm [Finite V] (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) :
    LinearMap.BilinForm ℂ (Module.Dual ℂ (V → 𝔥)) :=
  letI := Fintype.ofFinite V
  ∑ v, B.comp (factorWeight v) (factorWeight v)

variable (V) in
/-- The **simple roots of a power** `G ^ V` of a group with simple roots `α`, with `V` finite: for
each element `v` of `V` and each `i`, the root `α i` on the factor at `v`.

See more: standard textbooks -/
def powerRoot (α : ι → Module.Dual ℂ 𝔥) (p : V × ι) : Module.Dual ℂ (V → 𝔥) :=
  α p.2 ∘ₗ LinearMap.proj p.1

end FurtherTheory
