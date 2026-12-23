/-
Symplectic geometry of Kähler submanifolds of a Hermitian vector space.
-/
import Canon.Bordism.Higher.Submanifold
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Kähler submanifolds of a Hermitian vector space

A complex vector space with a Hermitian inner product carries the symplectic form
`ω(v, w) = Im ⟪v, w⟫`, the primitive `θ_y = ω(y, ·) / 2` and the Kähler potential `‖y‖² / 4`,
whose gradient `y / 2` is the Liouville vector field.  A complex submanifold `Y` inherits the
restricted structures; more generally a symplectic submanifold inherits the form and its primitive.
Submanifolds are subsets, their tangent spaces are the spans of their tangent cones, and maps of
them are maps of the ambient space that are used on the subset only.

## Main definitions

* `EmbeddedKahler.symplecticForm`, `EmbeddedKahler.liouvilleForm`, `EmbeddedKahler.tangent`.
* `EmbeddedKahler.IsSymplecticSubmanifold Y`.
* `EmbeddedKahler.IsCompactExactLagrangian Y L`.
* `EmbeddedKahler.IsExactHamiltonianIsotopy Y H Φ`: `Φ` is the flow of the time dependent function
  `H`, and `EmbeddedKahler.IsHamiltonianFlow Y H Φ`: moreover `H` has compact support.
* `EmbeddedKahler.AreHamiltonianIsotopic Y L L'`: a Hamiltonian isotopy carries `L` onto `L'`.
* `EmbeddedKahler.IsExactSymplectomorphism Y f`, `EmbeddedKahler.AreHamiltonianIsotopicMaps`.
-/

open Set
open scoped ContDiff InnerProductSpace

noncomputable section

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The symplectic form of a Hermitian vector space, `ω(v, w) = Im ⟪v, w⟫`; on `ℂ` it is
`dx ∧ dy`.  It is the form `-ddᶜψ` of the Kähler potential `ψ(y) = ‖y‖² / 4`:
`KahlerPotential.kahlerForm_flat`.  On the slices of Seidel and Smith the forms of their potentials
give the same cohomology of braids: `KahlerPotential.InvariantData.exists_flat`.

See more: seidel-smith-link-invariant-symplectic p.21
Convention: the inner product is conjugate linear in the first argument, so `ω(v, i v) = ‖v‖²`; the Kähler manifolds here are complex submanifolds of the vector space, with this form restricted to their tangent spaces. -/
def symplecticForm (v w : E) : ℝ :=
  (⟪v, w⟫_ℂ).im

/-- The Liouville one-form `θ_y(v) = ω(y, v) / 2` of a Hermitian vector space.  By
`EmbeddedKahler.liouvilleForm_eq_neg_dc` it is the form `-dᶜψ` of the Kähler potential
`ψ(y) = ‖y‖² / 4`, and its exterior derivative `-ddᶜψ` is the Kähler form `ω`.

See more: seidel-smith-link-invariant-symplectic p.21
Convention: the primitive is the radial one about the origin of the vector space; a submanifold gets its restriction. -/
def liouvilleForm (y v : E) : ℝ :=
  symplecticForm y v / 2

/-- The tangent space at `y` of the subset `Y`: the real span of its tangent cone there. For a
submanifold it consists of the velocities at `y` of the smooth curves in `Y`
(`EmbeddedKahler.mem_tangent_iff_exists_smooth_curve`).

See more: standard textbooks
Convention: it is the tangent space where `Y` is a submanifold; for other subsets it is only this span. -/
def tangent (Y : Set E) (y : E) : Submodule ℝ E :=
  Submodule.span ℝ (tangentConeAt ℝ Y y)

/-- The subset `Y` is a symplectic submanifold of the Hermitian space, which has finite dimension: a
submanifold on whose tangent spaces the symplectic form is nondegenerate. Equivalently, every smooth
function on it has exactly one Hamiltonian vector at each point
(`EmbeddedKahler.isSymplecticSubmanifold_iff_existsUnique`). For the image of an embedded manifold
`M` it means that the form of the space restricts to a symplectic form of `M`
(`EmbeddedKahler.isSymplecticSubmanifold_range_iff`).

See more: standard textbooks -/
structure IsSymplecticSubmanifold (Y : Set E) : Prop where
  finiteDimensional : FiniteDimensional ℂ E
  exists_isSubmanifold : ∃ d : ℕ, HigherBord.IsSubmanifold d Y
  nondegenerate : ∀ y ∈ Y, ∀ v ∈ tangent Y y,
    (∀ w ∈ tangent Y y, symplecticForm v w = 0) → v = 0

/-- The subset `L` is a compact exact Lagrangian submanifold of the symplectic submanifold `Y` of
the Hermitian space: it is a compact submanifold inside `Y` of half the dimension of `Y`, the
symplectic form vanishes on its tangent spaces, and the Liouville form restricts to it as the
differential of a function.  A function on `L` alone is enough, as it extends:
`EmbeddedKahler.isCompactExactLagrangian_iff_contDiffOn`.  For closed connected Lagrangian
submanifolds with finite first homology, as in the source, the function exists
(`EmbeddedKahler.isCompactExactLagrangian_iff_of_finite_homology`).

See more: seidel-smith-link-invariant-symplectic p.31 ; khovanov-seidel-quivers-floer-cohomology p.46
Convention: the submanifolds have no boundary and need not be connected, and the empty subset is one; the primitive of the symplectic form is the radial Liouville form; the function is taken smooth on the whole space, as any smooth function on a compact submanifold extends. -/
structure IsCompactExactLagrangian (Y L : Set E) : Prop where
  isSymplecticSubmanifold : IsSymplecticSubmanifold Y
  subset : L ⊆ Y
  isCompact : IsCompact L
  exists_isSubmanifold : ∃ d : ℕ, HigherBord.IsSubmanifold d L ∧
    ∀ y ∈ L, Module.finrank ℝ (tangent Y y) = 2 * d
  symplecticForm_eq_zero : ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0
  exists_primitive : ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
    ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ f y v = liouvilleForm y v

/-- The family `Φ` is an exact Hamiltonian isotopy of the symplectic submanifold `Y`, the flow of
the smooth time dependent function `H` on `Y` for times in `[0, 1]`: it starts at the identity,
every `Φ s` maps `Y` onto itself bijectively, and the velocity `V` at each point is tangent to `Y`
with `ω(V, w) = dH_s(w)` for every tangent vector `w`. These are the smooth families of
diffeomorphisms of `Y` that integrate the Hamiltonian vector field of `H`
(`EmbeddedKahler.exists_field_isExactHamiltonianIsotopy_iff`). On a symplectic manifold embedded in
the space they are its exact Hamiltonian isotopies
(`EmbeddedKahler.isExactHamiltonianIsotopy_range_iff`).

See more: ozsvath-szabo-holomorphic-disks p.52
Convention: the function is given at all times, as any smooth one on `[0, 1]` extends; smoothness on `Y` is smoothness within the subset, the derivative being used on tangent vectors only; the values of `H` and `Φ` away from `Y` are not used, and the support of `H` need not be compact. -/
structure IsExactHamiltonianIsotopy (Y : Set E) (H : ℝ → E → ℝ) (Φ : ℝ → E → E) : Prop where
  isSymplecticSubmanifold : IsSymplecticSubmanifold Y
  contDiffOn : ContDiffOn ℝ ∞ (Function.uncurry H) (univ ×ˢ Y)
  map_zero : ∀ y ∈ Y, Φ 0 y = y
  bijOn : ∀ s ∈ Icc (0 : ℝ) 1, BijOn (Φ s) Y Y
  exists_velocity : ∀ y ∈ Y, ∀ s ∈ Icc (0 : ℝ) 1, ∃ V ∈ tangent Y (Φ s y),
    HasDerivWithinAt (fun r => Φ r y) V (Icc 0 1) s ∧
      ∀ w ∈ tangent Y (Φ s y), symplecticForm V w = fderivWithin ℝ (H s) Y (Φ s y) w

/-- The time dependent function `H` has compact support in `Y`: for the times `s` in `[0, 1]` it
vanishes on `Y` outside one compact subset of `Y`. In other words its support on `[0, 1] × Y` is
compact (`EmbeddedKahler.hasCompactlySupportedPath_iff`).

See more: seidel-smith-link-invariant-symplectic p.31 -/
def HasCompactlySupportedPath (Y : Set E) (H : ℝ → E → ℝ) : Prop :=
  ∃ K ⊆ Y, IsCompact K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, y ∉ K → H s y = 0

/-- The family `Φ` is a Hamiltonian isotopy of the symplectic submanifold `Y`: the flow, for times
in `[0, 1]`, of the time dependent function `H` of compact support.  Both are defined on the whole
space `E`, but only what they do on `Y` counts, and nothing constrains them off `Y`.  These are the
smooth paths of diffeomorphisms of `Y` that start at the identity and are the flow of the
Hamiltonian vector field of `H`: `EmbeddedKahler.exists_field_isHamiltonianFlow_iff`.  Every smooth
`H` of compact support has such a flow, unique on `Y`
(`EmbeddedKahler.exists_isHamiltonianFlow_iff`).  In a regular fibre its maps are exact
symplectomorphisms (`SeidelSmith.IsRegularFibre.isExactSymplectomorphism_flow`).

See more: seidel-smith-link-invariant-symplectic p.31
Convention: the Hamiltonian vector field `V` has `ω(V, ·) = dH`; the values of `H` and `Φ` away from `Y` are not used. -/
structure IsHamiltonianFlow (Y : Set E) (H : ℝ → E → ℝ) (Φ : ℝ → E → E) : Prop extends
    IsExactHamiltonianIsotopy Y H Φ where
  hasCompactlySupportedPath : HasCompactlySupportedPath Y H

/-- The subsets `L` and `L'` of the symplectic submanifold `Y` are Hamiltonian isotopic: the time
one map of a Hamiltonian isotopy of `Y` carries `L` onto `L'`. In a regular fibre of a holomorphic
map a compact exact Lagrangian submanifold is Hamiltonian isotopic to a subset exactly when it can
be moved there through such submanifolds:
`EmbeddedKahler.IsCompactExactLagrangian.areHamiltonianIsotopic_iff`.

See more: seidel-smith-link-invariant-symplectic p.31 -/
def AreHamiltonianIsotopic (Y L L' : Set E) : Prop :=
  L ⊆ Y ∧ ∃ (H : ℝ → E → ℝ) (Φ : ℝ → E → E), IsHamiltonianFlow Y H Φ ∧ Φ 1 '' L = L'

/-- The map `f` restricts to an exact symplectomorphism of the symplectic submanifold `Y`: it is
a diffeomorphism of `Y`, it preserves the symplectic form on tangent vectors, and the pullback
of the Liouville form differs from the Liouville form by the differential of a function on `Y`. On a
regular fibre of a holomorphic map a diffeomorphism that changes the Liouville form by the
differential of a function preserves the symplectic form:
`EmbeddedKahler.isExactSymplectomorphism_iff`. On the image of an embedded symplectic manifold with
a one-form `θ`, both forms being restrictions, they are the symplectomorphisms `φ` for which
`φ^* θ - θ` is the differential of a function (`EmbeddedKahler.isExactSymplectomorphism_range_iff`),
and every exact symplectic manifold has such an embedding
(`EmbeddedKahler.exists_isSmoothEmbedding_symplecticForm`).

See more: seidel-smith-link-invariant-symplectic p.31 ; khovanov-seidel-quivers-floer-cohomology p.46
Convention: the submanifold has no boundary, so nothing is asked there, nor at infinity; smoothness on `Y` is smoothness within the subset, the derivative being used on tangent vectors only. -/
structure IsExactSymplectomorphism (Y : Set E) (f : E → E) : Prop where
  isSymplecticSubmanifold : IsSymplecticSubmanifold Y
  contDiffOn : ContDiffOn ℝ ∞ f Y
  exists_inverse : ∃ g : E → E, InvOn g f Y Y ∧ ContDiffOn ℝ ∞ g Y
  symplecticForm_map : ∀ y ∈ Y, ∀ v ∈ tangent Y y, ∀ w ∈ tangent Y y,
    symplecticForm (fderivWithin ℝ f Y y v) (fderivWithin ℝ f Y y w) = symplecticForm v w
  exists_primitive : ∃ k : E → ℝ, ContDiffOn ℝ ∞ k Y ∧ ∀ y ∈ Y, ∀ v ∈ tangent Y y,
    liouvilleForm (f y) (fderivWithin ℝ f Y y v) - liouvilleForm y v = fderivWithin ℝ k Y y v
  bijOn : BijOn f Y Y

/-- The exact symplectomorphisms `f` and `f'` of the symplectic submanifold `Y` are Hamiltonian
isotopic: on every compact subset `K` of `Y` the map `f'` is `f` followed by the time one map of a
Hamiltonian isotopy of `Y`, the flow of a time dependent function of compact support.

Seidel and Smith compare parallel transport in this way, on arbitrarily large compact subsets, as it
is not determined near infinity.  On their fibres it is the same as one isotopy of the whole fibre,
the flow of a function with any support:
`SeidelSmith.Transport.IsTameFamily.areHamiltonianIsotopicMaps_iff`.

See more: seidel-smith-link-invariant-symplectic p.31 ; seidel-smith-link-invariant-symplectic p.22
Convention: the maps are exact symplectomorphisms of the whole submanifold; the isotopy may depend on the compact subset. -/
def AreHamiltonianIsotopicMaps (Y : Set E) (f f' : E → E) : Prop :=
  IsExactSymplectomorphism Y f ∧ IsExactSymplectomorphism Y f' ∧ ∀ K ⊆ Y, IsCompact K →
    ∃ (H : ℝ → E → ℝ) (Φ : ℝ → E → E), IsHamiltonianFlow Y H Φ ∧ ∀ y ∈ K, Φ 1 (f y) = f' y

end EmbeddedKahler
