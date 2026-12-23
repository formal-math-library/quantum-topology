/-
The fusion product of two quasi-Hamiltonian spaces and the reduced space at a conjugacy class.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Two constructions on quasi-Hamiltonian spaces

Two spaces with moment maps to the same group are fused on their product.  A space is reduced at
a conjugacy class by dividing the preimage of the class by the whole group.

## Main definitions

* `LieGroup.OrthogonalStructure.pairFusionForm`: the two-form of `M₁ ⊛ M₂`.
* `LieGroup.classReducedSpace`: the quotient `Φ⁻¹(C) / G`.
-/

open scoped Manifold ContDiff

universe u v v₁ v₂ w₁ w₂

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {F₁ K₁ : Type w₁} {M₁ : Type v₁} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [TopologicalSpace K₁] (J₁ : ModelWithCorners ℝ F₁ K₁) [TopologicalSpace M₁]
  [ChartedSpace K₁ M₁] [IsManifold J₁ ∞ M₁]
  {F₂ K₂ : Type w₂} {M₂ : Type v₂} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [TopologicalSpace K₂] (J₂ : ModelWithCorners ℝ F₂ K₂) [TopologicalSpace M₂]
  [ChartedSpace K₂ M₂] [IsManifold J₂ ∞ M₂]

/-- The two-form of the **fusion product** `M₁ ⊛ M₂` on `M₁ × M₂`: the sum of the pullbacks
`pr₁^*σ₁ + pr₂^*σ₂` along the two projections, fused along the moment maps `Ψ₁ ∘ pr₁` and
`Ψ₂ ∘ pr₂`, that is with `(1/2) (pr₁^*Ψ₁^*θ, pr₂^*Ψ₂^*θ̄)` added.

See more: amm-lie-group-valued p.13
Convention: defined for any two-forms and maps to `G`; the product carries the diagonal action and the map `(x, y) ↦ Ψ₁ x Ψ₂ y`. -/
def OrthogonalStructure.pairFusionForm [FiniteDimensional ℝ E] (m : OrthogonalStructure I G)
    (σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ) (Ψ₁ : M₁ → G)
    (σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ) (Ψ₂ : M₂ → G) :
    (p : M₁ × M₂) → TangentSpace (J₁.prod J₂) p [⋀^Fin 2]→L[ℝ] ℝ :=
  m.fusionForm (J₁.prod J₂)
    (Manifold.pullback (J₁.prod J₂) J₁ Prod.fst σ₁ +
      Manifold.pullback (J₁.prod J₂) J₂ Prod.snd σ₂)
    (fun p => Ψ₁ p.1) fun p => Ψ₂ p.2

/-- The **reduced space at the conjugacy class** of `μ`: the topological space `Φ⁻¹(C) / G`, the
preimage of the class `C` of `μ` under `Φ : M → G` as a subspace of `M`, two of its points being
identified when an element of the whole group carries one to the other, with the quotient topology.
This is the orbit space by which reduction at a class is performed in the shifting trick; for a
compact group and an equivariant `Φ` the inclusion of the level set identifies it with the reduced
space `Φ⁻¹(μ) / G_μ` at a member. The moduli space of flat connections with holonomies in given
classes is its value on the framed flat connections. On a quasi-Hamiltonian space the two-form of
the reduction is the one that descends from `σ - Φ^*τ`, for the form `τ` of the class.

See more: amm-lie-group-valued p.11
See more: amm-lie-group-valued p.19
See more: amm-lie-group-valued p.10
Convention: the orbit space itself, defined for every map `Φ` and every `μ`, the class being given by a member; no smooth structure and no two-form is attached; for compact `G` and equivariant `Φ` it is the source's `Φ⁻¹(μ) / G_μ`, and for `M = M(Σ)` its `M(Σ, C)`; a second factor acts through `M`. -/
def classReducedSpace {M : Type v} [TopologicalSpace M] [MulAction G M] (Φ : M → G) (μ : G) :
    TopCat.{v} :=
  .of (Quotient ((MulAction.orbitRel G M).comap
    (Subtype.val : {x : M // Φ x ∈ conjugatesOf μ} → M)))

end LieGroup
