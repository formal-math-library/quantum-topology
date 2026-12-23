/-
Complex Lagrangians with spin structures.
-/
import Canon.Manifold.HolomorphicSymplecticForm
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.VectorBundle.Basic

/-!
# Complex Lagrangians with spin structures

Complex Lagrangians with spin structures in a complex symplectic manifold are the input of Bussi's
perverse sheaf.  A spin structure on a complex manifold is the same as a square root of its
canonical bundle, and the perverse sheaf uses it in this form.

## Main definitions

* `FurtherTheory.LagrangianFloer.CanonicalRoot n L`: the square roots of the canonical bundle of a
  complex manifold `L`.
* `FurtherTheory.LagrangianFloer.SpinLagrangian hσ`: the complex Lagrangians with spin structures in
  a complex symplectic manifold.
-/

open Bundle Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- The standard complex vector space of dimension `n`. -/
abbrev Coord (n : ℕ) : Type := Fin n → ℂ

variable {n : ℕ}

/-- A square root of the canonical bundle of a complex manifold `L` of dimension `n`, in other words
a spin structure on `L`: a complex line bundle with a squaring map `s ↦ s ⊗ s` to the forms of
degree `n` on the tangent spaces, which identifies the square of each line with the line of these
forms.

See more: abouzaid-manolescu-sheaf-theoretic-model p.23
Convention: the line bundle is topological and its squaring map continuous; it has exactly one holomorphic structure for which the squaring map is holomorphic, and this one is meant. -/
structure CanonicalRoot (n : ℕ) (L : Type) [TopologicalSpace L] [ChartedSpace (Coord n) L]
    [IsManifold 𝓘(ℂ, Coord n) ω L] where
  /-- The lines of the square root. -/
  fibre : L → Type
  [addCommGroup : ∀ x, AddCommGroup (fibre x)]
  [module : ∀ x, Module ℂ (fibre x)]
  [fibreTopology : ∀ x, TopologicalSpace (fibre x)]
  [totalTopology : TopologicalSpace (TotalSpace ℂ fibre)]
  [fiberBundle : FiberBundle ℂ fibre]
  [vectorBundle : VectorBundle ℂ ℂ fibre]
  /-- The square of an element of a line, a form of top degree. -/
  square : ∀ x, fibre x → TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ
  /-- The squaring map is quadratic. -/
  square_smul : ∀ x (c : ℂ) (s : fibre x), square x (c • s) = c ^ 2 • square x s
  /-- The squaring map identifies the square of a line with the line of forms. -/
  square_ne_zero : ∀ x (s : fibre x), s ≠ 0 → square x s ≠ 0
  /-- The value of the square of an element on tangent vectors depends continuously on them. -/
  continuous_square : Continuous fun p : {p : TotalSpace ℂ fibre ×
      (Fin n → TangentBundle 𝓘(ℂ, Coord n) L) // ∀ i, (p.2 i).proj = p.1.proj} =>
    square p.1.1.proj p.1.1.snd fun i => (p.1.2 i).snd

namespace CanonicalRoot

variable {L : Type} [TopologicalSpace L] [ChartedSpace (Coord n) L]
  [IsManifold 𝓘(ℂ, Coord n) ω L] (S : CanonicalRoot n L)

instance (x : L) : AddCommGroup (S.fibre x) := S.addCommGroup x
instance (x : L) : Module ℂ (S.fibre x) := S.module x
instance (x : L) : TopologicalSpace (S.fibre x) := S.fibreTopology x
instance : TopologicalSpace (TotalSpace ℂ S.fibre) := S.totalTopology
instance : FiberBundle ℂ S.fibre := S.fiberBundle
instance : VectorBundle ℂ ℂ S.fibre := S.vectorBundle

/-- The lines are topological groups. -/
instance (x : L) : IsTopologicalAddGroup (S.fibre x) :=
  let e := (trivializationAt ℂ S.fibre x).continuousLinearEquivAt ℂ x
    (mem_baseSet_trivializationAt ℂ S.fibre x)
  e.toHomeomorph.isInducing.topologicalAddGroup e.toLinearEquiv.toAddEquiv

/-- The lines are topological vector spaces. -/
instance (x : L) : ContinuousSMul ℂ (S.fibre x) :=
  let e := (trivializationAt ℂ S.fibre x).continuousLinearEquivAt ℂ x
    (mem_baseSet_trivializationAt ℂ S.fibre x)
  e.toHomeomorph.isInducing.continuousSMul continuous_id (fun {c s} => map_smul e c s)

variable {B : Type} [TopologicalSpace B] (f : C(B, L))

/-- The lines of the square root over the values of a map, a line bundle on the source. -/
def pullback (z : B) : Type := S.fibre (f z)

instance (z : B) : AddCommGroup (S.pullback f z) := S.addCommGroup (f z)
instance (z : B) : Module ℂ (S.pullback f z) := S.module (f z)
instance (z : B) : TopologicalSpace (S.pullback f z) := S.fibreTopology (f z)
instance (z : B) : IsTopologicalAddGroup (S.pullback f z) :=
  inferInstanceAs (IsTopologicalAddGroup (S.fibre (f z)))
instance (z : B) : ContinuousSMul ℂ (S.pullback f z) :=
  inferInstanceAs (ContinuousSMul ℂ (S.fibre (f z)))
instance : TopologicalSpace (TotalSpace ℂ (S.pullback f)) :=
  Pullback.TotalSpace.topologicalSpace ℂ S.fibre f
instance : FiberBundle ℂ (S.pullback f) := FiberBundle.pullback f
instance : VectorBundle ℂ ℂ (S.pullback f) :=
  inferInstanceAs (VectorBundle ℂ ℂ ((f : B → L) *ᵖ S.fibre))

end CanonicalRoot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Coord n × Coord n) M]
  [IsManifold 𝓘(ℂ, Coord n × Coord n) ω M]
  {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord n × Coord n) x [⋀^Fin 2]→L[ℂ] ℂ}

/-- A complex Lagrangian with a spin structure in a complex symplectic manifold `(M, σ)` of
dimension `2n`: a complex submanifold of dimension `n` on which `σ` vanishes, with a square root of
its canonical bundle.

See more: abouzaid-manolescu-sheaf-theoretic-model p.21
See more: abouzaid-manolescu-sheaf-theoretic-model p.25 -/
structure SpinLagrangian (_hσ : Manifold.IsHolomorphicSymplecticForm σ) where
  /-- The Lagrangian. -/
  carrier : Set M
  /-- Its complex structure. -/
  [chartedSpace : ChartedSpace (Coord n) carrier]
  [isManifold : IsManifold 𝓘(ℂ, Coord n) ω carrier]
  /-- It is a complex submanifold. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) ω
    (Subtype.val : carrier → M)
  /-- The symplectic form vanishes on it. -/
  isotropic : ∀ (x : carrier) (v w : TangentSpace 𝓘(ℂ, Coord n) x),
    σ x ![mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val x v,
      mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val x w] = 0
  /-- The spin structure. -/
  spin : CanonicalRoot n carrier

namespace SpinLagrangian

variable {hσ : Manifold.IsHolomorphicSymplecticForm σ} (L : SpinLagrangian hσ)

instance : ChartedSpace (Coord n) L.carrier := L.chartedSpace
instance : IsManifold 𝓘(ℂ, Coord n) ω L.carrier := L.isManifold

end SpinLagrangian

end FurtherTheory.LagrangianFloer

end
