import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Convex.Cone.Dual
import Mathlib.LinearAlgebra.Dual.Defs

noncomputable section

open Set

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

namespace Submodule

/-- The coordinate subspace `V_J = {v ∈ V | fᵢ(v) = 0 for all i ∈ J}` cut out by the linear forms
`fᵢ` with index in `J`. This is the intersection of their kernels.
See more: Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, §4.4, unnumbered (paragraph before Lemma 4.4.2).
Catalogue: nt-def-coordinate-subspaces-v-j-and-sublattices-l-j-cut-out-by-a-ba. -/
def coordSubspace (f : ι → Module.Dual ℝ V) (J : Set ι) : Submodule ℝ V :=
  ⨅ i ∈ J, LinearMap.ker (f i)

/-- The coordinate sublattice `L_J = L ∩ V_J` of a lattice `L ⊆ V`.
See more: Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, §4.4, unnumbered (paragraph before Lemma 4.4.2).
Catalogue: nt-def-coordinate-subspaces-v-j-and-sublattices-l-j-cut-out-by-a-ba. -/
def coordSublattice (L : Submodule ℤ V) (f : ι → Module.Dual ℝ V) (J : Set ι) : Submodule ℤ V :=
  L ⊓ (coordSubspace f J).restrictScalars ℤ

/-- The sublattice `M ⊆ L` spanned by the codimension-one coordinate sublattices `L_J` (those with
`card J = n - 1`), that is, by the rank-one lattices `L_{I ∖ {i}}` on the coordinate axes.
See more: Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, §4.4, unnumbered (paragraph before Lemma 4.4.2).
Catalogue: nt-def-the-finite-index-sublattice-m-spanned-by-codimension-one-pie. -/
def axisSublattice (L : Submodule ℤ V) (f : ι → Module.Dual ℝ V) : Submodule ℤ V :=
  ⨆ i, L.coordSublattice f {i}ᶜ

end Submodule

namespace PointedCone

/-- The positivity cone `V⁺ = {v ∈ V | fᵢ(v) ≥ 0 for all i}`. This is the dual cone of the set of
forms `{fᵢ}` under the evaluation pairing.
See more: Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, §4.4, unnumbered (paragraph before Lemma 4.4.2).
Catalogue: nt-def-the-positivity-cone-v-and-its-faces-v-j. -/
def coordCone (f : ι → Module.Dual ℝ V) : PointedCone ℝ V :=
  PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (range f)

/-- The face `V_J⁺ = V_J ∩ V⁺` of the positivity cone: the points of `V⁺` on which every `fᵢ`
with `i ∈ J` vanishes.
See more: Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, §4.4, unnumbered (paragraph before Lemma 4.4.2).
Catalogue: nt-def-the-positivity-cone-v-and-its-faces-v-j. -/
def coordFace (f : ι → Module.Dual ℝ V) (J : Set ι) : PointedCone ℝ V :=
  (Submodule.coordSubspace f J : PointedCone ℝ V) ⊓ coordCone f

end PointedCone

namespace Submodule

/-- The lattice points `Λ ∩ V_J⁺` of the face `V_J⁺`, an additive submonoid of `V`. For `Λ = L`
this is `L_J⁺`. For `Λ = M = axisSublattice L f` it is `M_J⁺`, which is `≅ ℕ^{n - card J}` under
the source's hypotheses.
See more: Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, §4.4, unnumbered (paragraph before Lemma 4.4.2).
Catalogue: nt-def-the-finite-index-sublattice-m-spanned-by-codimension-one-pie. -/
def latticeFace (Λ : Submodule ℤ V) (f : ι → Module.Dual ℝ V) (J : Set ι) : AddSubmonoid V :=
  Λ.toAddSubmonoid ⊓ (PointedCone.coordFace f J).toAddSubmonoid

end Submodule

namespace Set

/-- The slab `_J V(c) = {v ∈ V | 0 ≤ fᵢ(v) < cᵢ for all i ∈ J}`. It is stable under translation by
`V_J`, and so by `L_J`.
See more: Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, §4.4, unnumbered (paragraph before Lemma 4.4.2).
Catalogue: nt-def-the-regions-j-v-c-and-j-v-c. -/
def coordSlab (f : ι → Module.Dual ℝ V) (J : Set ι) (c : ι → ℝ) : Set V :=
  {v | ∀ i ∈ J, 0 ≤ f i v ∧ f i v < c i}

/-- The region `_J V⁺(c) = {v ∈ V | 0 ≤ fᵢ(v) < cᵢ for i ∈ J, and fᵢ(v) ≥ cᵢ for i ∉ J}`. For
`c ≥ 0`, `V⁺` is the disjoint union of these regions over all `J`.
See more: Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, §4.4, unnumbered (paragraph before Lemma 4.4.2).
Catalogue: nt-def-the-regions-j-v-c-and-j-v-c. -/
def coordRegion (f : ι → Module.Dual ℝ V) (J : Set ι) (c : ι → ℝ) : Set V :=
  coordSlab f J c ∩ {v | ∀ i ∉ J, c i ≤ f i v}

end Set
