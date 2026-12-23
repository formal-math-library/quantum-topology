/-
The Bruhat–Tits tree of `SL₂` over a discretely valued field.
-/
import Canon.Lemmas.BruhatTits.Plane
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The Bruhat–Tits tree of `SL₂` over a discretely valued field

Let `R` be a discrete valuation ring with fraction field `K`. A lattice of the plane `K²` is a
finitely generated `R`-submodule spanning `K²`; two lattices are homothetic when one is a
`Kˣ`-multiple of the other. The homothety classes are the vertices of a graph, the
Bruhat–Tits tree of `SL₂` over `K` (Serre's tree, also called the Bass–Serre tree of `SL₂(K)`
and the valuation), on which `GL₂(K)`, and so `SL₂(K)`, acts.

## Main definitions

* `BruhatTitsB.Lattice R K`: the `R`-lattices of `K² = Fin 2 → K`, with the actions of `Kˣ`
  (homotheties) and of `GL₂(K)`.
* `BruhatTitsB.Vertex R K`: the homothety classes of lattices.
* `BruhatTitsB.tree R K`: the graph on `Vertex R K`; two distinct classes are joined when they
  have representatives `L`, `L'` with `𝔪 L' < L < L'`, `𝔪` the maximal ideal of `R`.
* `BruhatTitsB.Vertex.instMulActionGL`, `BruhatTitsB.Vertex.instMulActionSL`: the actions of
  `GL₂(K)` and `SL₂(K)` on the vertices.

For a place of a field `F` given by a valuation subring `O` that is a discrete valuation ring,
the tree is `BruhatTitsB.tree O F`.
-/

open scoped Pointwise

namespace BruhatTitsB

/-- The lattices of the plane `K² = Fin 2 → K` over a discrete valuation ring `R` with fraction
field `K`: the finitely generated `R`-submodules of `K²` that span it over `K`
(Mathlib's `Submodule.IsLattice`). -/
def Lattice (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] : Type _ :=
  {L : Submodule R (Fin 2 → K) // L.IsLattice K}

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

namespace Lattice

variable {R K}

/-- The multiple of a lattice by a unit of `K` is a lattice. -/
theorem isLattice_smul (x : Kˣ) (L : Lattice R K) : (x • L.1).IsLattice K :=
  haveI := L.2
  Submodule.IsLattice.smul K L.1 x

/-- The image of a lattice under an invertible matrix is a lattice. -/
theorem isLattice_mapMat (g : GL (Fin 2) K) (L : Lattice R K) :
    (mapMat (g : Matrix (Fin 2) (Fin 2) K) L.1).IsLattice K :=
  BruhatTitsB.isLattice_mapMat g L.2

/-- Homotheties: a unit `x` of `K` sends the lattice `L` to the lattice `x L`. -/
instance instMulAction : MulAction Kˣ (Lattice R K) where
  smul x L := ⟨x • L.1, isLattice_smul x L⟩
  one_smul L := Subtype.ext (one_smul Kˣ L.1)
  mul_smul x y L := Subtype.ext (mul_smul x y L.1)

/-- An invertible matrix `g` sends the lattice `L` to its image `g L` under the linear
automorphism `v ↦ g v` of `K²`. -/
instance instMulActionGL : MulAction (GL (Fin 2) K) (Lattice R K) where
  smul g L := ⟨mapMat (g : Matrix (Fin 2) (Fin 2) K) L.1, isLattice_mapMat g L⟩
  one_smul L := Subtype.ext (mapMat_one L.1)
  mul_smul g h L :=
    Subtype.ext (mapMat_mul (g : Matrix (Fin 2) (Fin 2) K) (h : Matrix (Fin 2) (Fin 2) K) L.1)

end Lattice

/-- The vertices of the Bruhat–Tits tree of `SL₂` over a field `K` with discrete valuation ring
`R`: the homothety classes of `R`-lattices in `K²`, that is, the orbits of the lattices under
multiplication by the units of `K`.

See more: hara-kitayama-character-varieties-splittings p.18
Convention: the case n = 2 of the cited construction, in the plane K² with its standard basis; lattices are finitely generated, which the cited page leaves out, but the freeness of rank n that it states needs it, and it is part of Serre's definition (Trees, II.1.1). -/
def Vertex : Type _ :=
  MulAction.orbitRel.Quotient Kˣ (Lattice R K)

namespace Vertex

variable {R K}

/-- The homothety class of a lattice. -/
def mk (L : Lattice R K) : Vertex R K :=
  Quotient.mk'' L

/-- The action of `GL₂(K)` on the vertices of the Bruhat–Tits tree: `g` sends the class of a
lattice `L` to the class of its image `g L`. -/
instance instMulActionGL : MulAction (GL (Fin 2) K) (Vertex R K) where
  smul g := Quotient.map' (fun L => g • L) (by
    rintro L L' ⟨x, rfl⟩
    exact ⟨x, Subtype.ext (mapMat_smul _ _ L'.1).symm⟩)
  one_smul v := by
    induction v using Quotient.inductionOn' with
    | h L => exact congrArg Quotient.mk'' (one_smul (GL (Fin 2) K) L)
  mul_smul g h v := by
    induction v using Quotient.inductionOn' with
    | h L => exact congrArg Quotient.mk'' (mul_smul g h L)

/-- The canonical action of `SL₂(K)` on the vertices of the Bruhat–Tits tree: a matrix `g` of
determinant one sends the class of a lattice `L` to the class of its image `g L`.

See more: hara-kitayama-character-varieties-splittings p.19
Convention: the case n = 2; the lattice g L is the image of L under g, which for a lattice L with basis f₁, f₂ is the submodule spanned by g f₁ and g f₂. -/
instance instMulActionSL : MulAction (Matrix.SpecialLinearGroup (Fin 2) K) (Vertex R K) :=
  MulAction.compHom (Vertex R K) Matrix.SpecialLinearGroup.toGL

end Vertex

/-- The Bruhat–Tits tree of `SL₂` over a field `K` with discrete valuation ring `R` (the
Bass–Serre tree of `SL₂(K)` and the valuation): the graph on the homothety classes of lattices
in which two distinct classes are adjacent when they have representatives `L` and `L'` with
`𝔪 L' < L < L'`, where `𝔪` is the maximal ideal of `R`, so that `𝔪 L' = ϖ L'` for a
uniformiser `ϖ`.

See more: hara-kitayama-character-varieties-splittings p.18
Convention: the case n = 2, in which the building has dimension one and is given as a graph (Example 3.5 of the cited paper): its simplices are the vertices and the pairs of adjacent vertices. -/
def tree : SimpleGraph (Vertex R K) :=
  SimpleGraph.fromRel fun x y =>
    ∃ L L' : Lattice R K, Vertex.mk L = x ∧ Vertex.mk L' = y ∧
      IsLocalRing.maximalIdeal R • L'.1 < L.1 ∧
      L.1 < L'.1

end BruhatTitsB
