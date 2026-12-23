/-
The count of rigid holomorphic triangles that avoid the basepoints, as a map on Floer complexes,
and filtered homotopies of maps between complexes with levels.
-/
import Canon.FloerAnalysis.Triangle
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The map defined by holomorphic triangles

For three families of curves the hat complexes of the pairs are spanned by the common points of
two tori, and the holomorphic triangles of index zero that avoid the basepoints define a map from
the tensor product of the first two complexes to the third.

## Main definitions

* `FloerAnalysis.rigidTriangles`, `FloerAnalysis.triangleMap`: the triangles and the map.
* `FloerAnalysis.tensorDifferential`: the differential of a tensor product over `F₂`.
* `FloerAnalysis.IsFilteredChainMap`, `FloerAnalysis.AreFilteredHomotopic`,
  `FloerAnalysis.tensorLevel`: chain maps that keep a filtration by levels, their filtered chain
  homotopies, and the levels of tensors.
-/

open scoped Manifold ContDiff TensorProduct
open HeegaardFloer

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} (a b c : Fin d → Set S) (w : Fin k → S)
  (J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The *rigid holomorphic triangles* connecting `x`, `y`, `v` that avoid the basepoints: the
`J`-holomorphic triangles in the `w`-free classes of Maslov index zero.

See more: ozsvath-szabo-holomorphic-disks p.68
Convention: the union over all these classes, so over all Spin^c structures; a class whose index is not unique is left out, which does not occur for transverse curves. -/
def rigidTriangles (x y v : SymmetricProductSpace S d) :
    Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
  {u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v, IsWFreeTriangle w ψ ∧
    (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ}

/-- The *triangle map* `f_{αβγ}` on hat complexes over the field with two elements: it sends the
tensor product of a point `x` of `T_a ∩ T_b` and a point `y` of `T_b ∩ T_c` to the sum, over the
points `v` of `T_a ∩ T_c`, of the number modulo two of the `J`-holomorphic triangles connecting
`x`, `y`, `v` in the `w`-free classes of Maslov index zero, times `v`.
It is meant for admissible diagrams and generic families, where the numbers are finite.

See more: ozsvath-szabo-holomorphic-disks p.68 ; manolescu-ozsvath-khovanov-knot-floer p.12
Convention: F₂ coefficients as on the second page: triangles mod 2, not with the first page's signs over ℤ, so no orientations; all classes, Spin^c structures at once; meant for admissible diagrams, generic families: else an infinite count or sum is 0, a class of non-unique index or multiplicity uncounted. -/
noncomputable def triangleMap :
    (↥(torus a ∩ torus b) →₀ ZMod 2) ⊗[ZMod 2] (↥(torus b ∩ torus c) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus a ∩ torus c) →₀ ZMod 2) :=
  (Finsupp.linearCombination (ZMod 2) fun p : ↥(torus a ∩ torus b) × ↥(torus b ∩ torus c) =>
      ∑ᶠ v : ↥(torus a ∩ torus c),
        Finsupp.single v ((rigidTriangles a b c w J p.1 p.2 v).ncard : ZMod 2)).comp
    (finsuppTensorFinsupp' (ZMod 2) _ _).toLinearMap

/-- The differential `δ ⊗ 1 + 1 ⊗ δ'` of the tensor product of two complexes over the field with
two elements.

See more: ozsvath-szabo-holomorphic-disks p.69
Convention: no sign is needed over `F₂`; stated for any two endomorphisms of vector spaces. -/
noncomputable def tensorDifferential {M N : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    [AddCommMonoid N] [Module (ZMod 2) N] (δ : M →ₗ[ZMod 2] M) (δ' : N →ₗ[ZMod 2] N) :
    M ⊗[ZMod 2] N →ₗ[ZMod 2] M ⊗[ZMod 2] N :=
  δ.rTensor N + δ'.lTensor M

section Homotopy

variable {ι G Γ M : Type*} [Preorder Γ] [AddCommMonoid M] [Module (ZMod 2) M]

/-- The map `f` does not raise the level, for a basis `e` of its source whose vector `e i` has
level `A i` and generators of its target of levels `A'`: a generator in the image of `e i` has
level at most `A i`. -/
def DoesNotRaiseLevel (e : Module.Basis ι (ZMod 2) M) (A : ι → Γ) (A' : G → Γ)
    (f : M →ₗ[ZMod 2] (G →₀ ZMod 2)) : Prop :=
  ∀ i, ∀ y ∈ (f (e i)).support, A' y ≤ A i

/-- The map `f` from the complex `(M, δ)` to the complex spanned by `G` with differential `δ'` is
a *filtered chain map*, for a basis `e` of `M` with levels `A` and levels `A'` on `G`: it commutes
with the differentials and does not raise the level.  It is the morphism of complexes filtered by levels
of their generators in an ordered set, which carry no grading.  The condition on levels concerns the
image of each generator; for a sum `a` of generators it says that every generator in `f a` has level
at most that of some generator in `a`.

See more: ozsvath-szabo-knot-invariants p.11 ; ozsvath-szabo-knot-invariants p.15 ; ozsvath-szabo-holomorphic-disks p.69
Convention: levels are compared on generators (rational-surgeries p.20); p.11 compares largest with smallest for all sums, which bars the identity; coefficients F₂; filtration by levels of a basis, for tensor products by their sums; no degree asked; the differentials' laws (square zero, levels not raised) are left to users. -/
def IsFilteredChainMap (e : Module.Basis ι (ZMod 2) M) (A : ι → Γ) (A' : G → Γ)
    (δ : M →ₗ[ZMod 2] M) (δ' : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
    (f : M →ₗ[ZMod 2] (G →₀ ZMod 2)) : Prop :=
  δ' ∘ₗ f = f ∘ₗ δ ∧ DoesNotRaiseLevel e A A' f

/-- The maps `f`, `f'` from the complex `(M, δ)` to the complex spanned by `G` with differential
`δ'` are *filtered chain homotopic*, for a basis `e` of `M` with levels `A` and levels `A'` on
`G`: some linear map `h` that does not raise the level has `f - f' = δ' h + h δ`.  For graded complexes
and maps of degree zero the homotopy can then be chosen of degree one.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.20 ; ozsvath-szabo-knot-invariants p.15 ; ozsvath-szabo-holomorphic-disks p.70
Convention: coefficients F₂; the filtration is by levels of a basis, for a tensor product by sums of levels of tensors of generators; no degree is asked of the homotopy, as p.20 asks none; any two linear maps are allowed, the laws of complexes and chain maps being left to the users. -/
def AreFilteredHomotopic (e : Module.Basis ι (ZMod 2) M) (A : ι → Γ) (A' : G → Γ)
    (δ : M →ₗ[ZMod 2] M) (δ' : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
    (f f' : M →ₗ[ZMod 2] (G →₀ ZMod 2)) : Prop :=
  ∃ h : M →ₗ[ZMod 2] (G →₀ ZMod 2),
    DoesNotRaiseLevel e A A' h ∧ f - f' = δ' ∘ₗ h + h ∘ₗ δ

end Homotopy

/-- The *level of a tensor* of generators: `A x + A' y` for the pair `(x, y)`, so that a map of two
variables keeps the filtrations when it sends `x ⊗ y` to generators of at most this level.

See more: ozsvath-szabo-holomorphic-disks p.68 ; ozsvath-szabo-holomorphic-disks p.69
Convention: the source's `[x, i] ⊗ [y, j] ↦ i + j`; any index types and any type of levels with an addition. -/
def tensorLevel {ι κ Γ : Type*} [Add Γ] (A : ι → Γ) (A' : κ → Γ) : ι × κ → Γ :=
  fun p => A p.1 + A' p.2

end FloerAnalysis
