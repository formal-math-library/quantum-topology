import Canon.AlgebraicTopology.Spectrum.Global.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.Matrix

open scoped Manifold ContDiff

universe u

/-- A *compact Lie group*: a compact topological group `K` whose topology admits, for some
dimension `n`, a charted-space structure over `ℝⁿ = EuclideanSpace ℝ (Fin n)` for which `K` is a
smooth (`C^∞`) Lie group. The dimension is not fixed; `n = 0` gives the finite discrete groups.
See more: Schwede, Global homotopy theory, Definition 1.4.1.
See more: Schwede, Global homotopy theory, Preface, p. x, prose.
See more: Gepner–Meier, On equivariant topological modular forms, Lemma 4.2, parenthetical remark.
Catalogue: ht-def-global-family-of-compact-lie-groups. -/
def IsCompactLieGroup (K : Type u) [Group K] [TopologicalSpace K] : Prop :=
  CompactSpace K ∧ ∃ n : ℕ, ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) K,
    LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ K

/-- A *global family*: a non-empty class `F` of compact Lie groups that is closed under
isomorphism of topological groups and under the further operations of the definition, among
them quotients by closed normal subgroups.
See more: Schwede, Global homotopy theory, Definition 1.4.1.
See more: Schwede, Global homotopy theory, Preface, p. x, prose.
See more: Gepner–Meier, On equivariant topological modular forms, Lemma 4.2, parenthetical remark.
Catalogue: ht-def-global-family-of-compact-lie-groups. -/
structure IsGlobalFamily (F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop) : Prop where
  /-- Every member of `F` is a compact Lie group. -/
  isCompactLieGroup : ∀ (K : Type u) [Group K] [TopologicalSpace K], F K → IsCompactLieGroup K
  /-- `F` is non-empty. -/
  nonempty : ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K), F K
  /-- `F` is closed under isomorphism of topological groups. -/
  of_continuousMulEquiv : ∀ (K L : Type u) [Group K] [TopologicalSpace K] [Group L]
    [TopologicalSpace L], (K ≃ₜ* L) → F K → F L
  /-- `F` is closed under passage to closed subgroups. -/
  subgroup : ∀ (K : Type u) [Group K] [TopologicalSpace K], F K →
    ∀ H : Subgroup K, IsClosed (H : Set K) → F H
  /-- `F` is closed under passage to quotients by closed normal subgroups. -/
  quotient : ∀ (K : Type u) [Group K] [TopologicalSpace K], F K →
    ∀ (N : Subgroup K) [N.Normal], IsClosed (N : Set K) → F (K ⧸ N)

namespace GlobalFamily

/-- `F ∩ G`: the closed subgroups of the topological group `G` that belong to the class `F`.
See more: Schwede, Global homotopy theory, p. 64, unnumbered (prose following Definition 1.4.1).
Catalogue: ht-not-notation-f-g-and-f-m-for-a-global-family-restricted-to-a-gro. -/
def restrict (F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop) (G : Type u) [Group G]
    [TopologicalSpace G] : Set (Subgroup G) :=
  {H | IsClosed (H : Set G) ∧ F H}

/-- Membership in `F ∩ G` unfolds to: `H` is closed and belongs to `F`.
See more: Schwede, Global homotopy theory, p. 64, unnumbered (prose following Definition 1.4.1).
Catalogue: ht-not-notation-f-g-and-f-m-for-a-global-family-restricted-to-a-gro. -/
@[simp]
theorem mem_restrict (F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop) (G : Type u)
    [Group G] [TopologicalSpace G] (H : Subgroup G) :
    H ∈ restrict F G ↔ IsClosed (H : Set G) ∧ F H :=
  Iff.rfl

/-- `F(m) = F ∩ O(m)`: the closed subgroups of the orthogonal group
`O(m) = Matrix.orthogonalGroup (Fin m) ℝ` that belong to the class `F` (of groups in `Type`, the
universe of `O(m)`).
See more: Schwede, Global homotopy theory, p. 64, unnumbered (prose following Definition 1.4.1).
Catalogue: ht-not-notation-f-g-and-f-m-for-a-global-family-restricted-to-a-gro. -/
def orthogonal (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop) (m : ℕ) :
    Set (Subgroup (Matrix.orthogonalGroup (Fin m) ℝ)) :=
  restrict F (Matrix.orthogonalGroup (Fin m) ℝ)

/-- The *product* `E × F` of two classes of groups: `H` belongs to it iff `H` is isomorphic to a
quotient of a closed subgroup of `G × K` by a closed normal subgroup, for some `G ∈ E` and
`K ∈ F`, i.e. iff `H ∈ ⟨G × K⟩`. For global families `E`, `F` this is the smallest global family
containing every `G × K` with `G ∈ E`, `K ∈ F`.
See more: Schwede, Global homotopy theory, p. 71-72, unnumbered (before Proposition 1.4.12).
Catalogue: ht-con-product-global-family-e-f. -/
def prod (E F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop) :
    ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop :=
  fun H _ _ => ∃ (G K : Type u) (_ : Group G) (_ : TopologicalSpace G) (_ : Group K)
    (_ : TopologicalSpace K), E G ∧ F K ∧ generatedBy (G × K) H

end GlobalFamily

namespace Subgroup

/-- The *conjugate subgroup* `H^g = {g⁻¹ h g | h ∈ H}`, the image of `H` under conjugation
`c_g(x) = g⁻¹ x g` (Mathlib's `MulAut.conj g⁻¹`; Mathlib's own conjugation action is the left
one, `x ↦ g x g⁻¹`). The conjugation isomorphism `c_g : H ≃* H^g` is
`MulEquiv.subgroupMap (MulAut.conj g⁻¹) H`.
See more: Schwede, Global homotopy theory, p. 82, prose.
Catalogue: ht-def-conjugate-subgroup. -/
def conjugate {G : Type u} [Group G] (H : Subgroup G) (g : G) : Subgroup G :=
  Subgroup.map (MulAut.conj g⁻¹ : G →* G) H

end Subgroup
