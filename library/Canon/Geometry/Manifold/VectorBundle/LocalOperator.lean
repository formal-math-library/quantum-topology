import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

open Bundle Set

open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n n' : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [VectorBundle 𝕜 F' W]

/-- A `𝕜`-linear map `L` from the `C^n` sections of a vector bundle `V` to the `C^n'` sections of
a vector bundle `W`, over the same manifold `M`, is a *local operator* if it decreases supports:
for every section `s`, the support of `L s` (the closure of the set where `L s` does not vanish)
is contained in the support of `s`. Equivalently, the value of `L s` at `x` depends only on the
values of `s` on an arbitrarily small neighbourhood of `x`. Milnor–Stasheff's notion is the case
`n = n' = ∞`.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Lemma 10.1.3.
Catalogue: ht-def-local-operator. -/
def IsLocalOperator (L : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] Cₛ^n'⟮I; F', W⟯) : Prop :=
  ∀ s : Cₛ^n⟮I; F, V⟯, closure {x | L s x ≠ 0} ⊆ closure {x | s x ≠ 0}

end ContMDiffSection
