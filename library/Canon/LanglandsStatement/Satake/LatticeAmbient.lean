/-
The smooth projective ambient varieties of the affine Grassmannian given by lattices.
-/
import Canon.ClassicalLanglands.GrassmannianScheme
import Canon.LanglandsStatement.Satake.Realisation
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Lattice ambient varieties

A loop `g` of `GL_n` with `tᴺ Λ₀ ⊆ g Λ₀ ⊆ t⁻ᴺ Λ₀` gives the subspace `g Λ₀ / tᴺ Λ₀` of
`t⁻ᴺ Λ₀ / tᴺ Λ₀ = k^{n × 2N}`, a point of the disjoint union of the Grassmannians of all
dimensions of this space.  A faithful matrix realisation `ρ j : G → GL_{n j}` embeds `G` in a
product of general linear groups, and the ambient variety of level `N` is the product of these
unions over `j`.  The slot `(a, s)` stands for the vector `t^{s - N} e_a`.

## Main definitions

* `LanglandsStatement.MatrixRealisation.latticeAmbient ρ N K`, over any ring `K`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace LanglandsStatement

/-- The disjoint union of the Grassmannians of all dimensions of a coordinate space. -/
def latticeFactor (K : Type u) [CommRing K] (ι : Type u) [Fintype ι] :
    Over (Spec (CommRingCat.of K)) :=
  Over.mk (Sigma.desc fun d : Fin (Fintype.card ι + 1) => (grassmannianScheme K ι d).hom)

namespace MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The coordinates of `t⁻ᴺ Λ₀ / tᴺ Λ₀` in a representation: `(a, s)` is `t^{s - N} e_a`. -/
abbrev Slots (j : Fin ρ.count) (N : ℕ) : Type u :=
  ULift.{u} (Fin (ρ.size j) × Fin (2 * N))

/-- The **lattice ambient** of level `N`, a smooth projective variety over a field.  For one
representation `G → GL_n` it is the disjoint union of the Grassmannians of subspaces of
`t⁻ᴺ Λ₀ / tᴺ Λ₀` of all dimensions.  Several representations embed `G` in `∏ GL_{n j}`, whose affine
Grassmannian is the product of those of the factors, and the ambient is the product of the unions.

See more: zhu-intro-affine-grassmannians p.8
Convention: a product over the representations of a faithful family, where the source has one representation: for one it is the source's variety, for more it is closed in the source's variety for their direct sum. Over any base ring `K`, which changes only the scalars. -/
def latticeAmbient (N : ℕ) (K : Type u) [CommRing K] : Over (Spec (CommRingCat.of K)) :=
  ∏ᶜ fun j : Fin ρ.count => latticeFactor K (ρ.Slots j N)

end MatrixRealisation

end LanglandsStatement

end
