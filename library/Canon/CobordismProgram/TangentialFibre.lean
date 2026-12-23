import Canon.Topology.InfiniteGrassmannian
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# The fibres of the bundle of a tangential structure

A tangential structure of rank `d` is a map `θ : X → BO(d)`, into the infinite Grassmannian of
`d`-planes of `ℝ^∞`; the fibre at `x` of its bundle `θ^*γ_d` is the plane `θ x`. The topology
and the bundle structure are in `Canon.CobordismProgram.TangentialStructure`.

## Main definitions

* `CobordismProgram.TangentialFibre θ x`: the plane `θ x` as the fibre of `θ^*γ_d` at `x`, a
  real vector space with an injection `TangentialFibre.vec` into `ℝ^∞`.
-/

namespace CobordismProgram

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The fibre at `x` of the **pullback `θ^*γ_d` of the tautological bundle** along a map
`θ : X → BO(d)`: the plane `θ x` of `ℝ^∞`, a real vector space of dimension `d`. The dot product,
the total space and the bundle structure are those of `TangentialFibre.fiberBundle` and the
instances beside it.

See more: schommer-pries-invertible-tft p.12
See more: gmtw-homotopy-type-cobordism p.22
Convention: γ_d is the tautological bundle over BO(d) = G_d(ℝ^∞), with ℝ^∞ the finitely supported real sequences; the declaration is the family of fibres, of which the bundle structure is a separate declaration. -/
def TangentialFibre (x : X) : Type :=
  ↥(θ x).1

namespace TangentialFibre

variable {θ}

/-- The vector of `ℝ^∞` of a point of a fibre. -/
def vec {x : X} (v : TangentialFibre θ x) : ℕ →₀ ℝ :=
  Subtype.val v

noncomputable instance (x : X) : AddCommGroup (TangentialFibre θ x) :=
  fast_instance% (Submodule.addCommGroup _)

noncomputable instance (x : X) : Module ℝ (TangentialFibre θ x) :=
  fast_instance% (Submodule.module _)

theorem vec_injective {x : X} : Function.Injective (vec : TangentialFibre θ x → ℕ →₀ ℝ) :=
  fun _ _ h => Subtype.ext h

theorem vec_add {x : X} (v w : TangentialFibre θ x) : vec (v + w) = vec v + vec w :=
  rfl

theorem vec_smul {x : X} (c : ℝ) (v : TangentialFibre θ x) : vec (c • v) = c • vec v :=
  rfl

theorem vec_mem {x : X} (v : TangentialFibre θ x) : vec v ∈ (θ x).1 :=
  Subtype.prop v

theorem finrank_eq (x : X) : Module.finrank ℝ (TangentialFibre θ x) = d :=
  Module.finrank_eq_of_rank_eq (θ x).2

end TangentialFibre

end CobordismProgram
