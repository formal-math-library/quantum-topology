/-
Tame almost complex structures, Lagrangian submanifolds and symplectic area.
-/
import Canon.Geometry.Manifold.AlmostComplex
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Tame structures, Lagrangians and areas on a symplectic manifold

## Main definitions

* `SymplecticForm.IsTamed σ J`: the form is positive on all complex lines of the almost complex
  structure `J`.
* `SymplecticForm.IsLagrangianEmbedding σ i`: an embedding onto a Lagrangian submanifold.
* `SymplecticForm.area σ u A`: the integral of the pull-back of the form over a part of the plane,
  the energy of a pseudoholomorphic map.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Tame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The symplectic form `ω` **tames** the almost complex structure `J`: `ω(v, J v) > 0` for every
tangent vector `v ≠ 0`.  Such a `J` is called `ω`-tame.

See more: ozsvath-szabo-holomorphic-disks p.19
Original citation: McDuff, Salamon, J-holomorphic Curves and Symplectic Topology.
See more: Wendl, Lectures on Holomorphic Curves in Symplectic and Contact Geometry, arXiv:1011.1690,
§2.2 -/
structure IsTamed (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop
    extends IsAlmostComplexStructure J where
  /-- The form is positive on the complex lines. -/
  pos : ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < σ.toFun x ![v, J x v]

/-- A proof of tameness is applied to tangent vectors. -/
instance (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    CoeFun (σ.IsTamed J) fun _ =>
      ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < σ.toFun x ![v, J x v] :=
  ⟨IsTamed.pos⟩

end Tame

/-- The map `i` is a **Lagrangian embedding**: it is the inclusion of a submanifold of half the
dimension of `M` on whose tangent spaces the symplectic form vanishes.  Its image is a Lagrangian
submanifold.

Original citation: McDuff, Salamon, J-holomorphic Curves and Symplectic Topology.
See more: Cannas da Silva, Symplectic Geometry, arXiv:math/0505366, Definition 2.1 ; standard
Convention: the submanifold is the image of the embedding and may have boundary when the model of `Y` has; only finite-dimensional manifolds are considered. -/
def IsLagrangianEmbedding [FiniteDimensional ℝ E] (σ : SymplecticForm I M) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
    [TopologicalSpace G] (K : ModelWithCorners ℝ F G) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace G Y] [IsManifold K ∞ Y] (i : Y → M) : Prop :=
  Manifold.IsEmbeddedSubmanifold K I i ∧ Module.finrank ℝ E = 2 * Module.finrank ℝ F ∧
    ∀ (y : Y) (v w : TangentSpace K y), σ.toFun (i y) ![mfderiv K I i y v, mfderiv K I i y w] = 0

/-- The **symplectic area** `∫_A u^*ω` of the map `u` over the part `A` of the plane, oriented by
`dx ∧ dy`.  For a map that is pseudoholomorphic for a tame almost complex structure it is the
energy `E(u; A)`.

Original citation: McDuff, Salamon, J-holomorphic Curves and Symplectic Topology.
See more: Wendl, Lectures on Holomorphic Curves in Symplectic and Contact Geometry, arXiv:1011.1690,
§2.2, (2.6) and Definition 2.18; Cannas da Silva, Symplectic Geometry, arXiv:math/0505366
Convention: the integral is Lebesgue's with the full derivative in the plane (`0` where there is none), so on the closed disc only the interior counts; it is `0` when the integrand is not integrable, which does not happen for smooth maps on a compact disc or sphere. -/
def area (σ : SymplecticForm I M) (u : ℂ → M) (A : Set ℂ) : ℝ :=
  ∫ z in A, σ.toFun (u z)
    ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I u z Complex.I]

end SymplecticForm
