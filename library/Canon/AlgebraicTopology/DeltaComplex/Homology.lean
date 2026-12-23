import Canon.AlgebraicTopology.DeltaComplex.Basic
import Canon.AlgebraicTopology.SimplicialSpace.SemiSegal
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs

universe u v

open CategoryTheory Opposite Simplicial

namespace CategoryTheory.SemiSimplicialObject

/-- The geometric realization of a semi-simplicial set: the quotient of the disjoint union of
simplices `Δⁿ_α`, one for each `n`-simplex `α ∈ Xₙ` of the combinatorial data `X` of a
Δ-complex. It is obtained by identifying the face of `Δⁿ⁺¹_α` opposite vertex `i` with `Δⁿ_β` for
`β = X.δ i α`, via the canonical order-preserving linear homeomorphism
`δᵢ = stdSimplex.map (Fin.succAbove i) : Δⁿ → Δⁿ⁺¹`. Points are classes of pairs `(α, t)` with
`t ∈ Δⁿ`, and the topology is the quotient topology. A Δ-complex structure on `X` makes `X`
homeomorphic to the realization of `K.toSemiSSet`.

See more: Ranicki and Weiss, On the algebraic L-theory of Δ-sets, arXiv:math/0701833, Definition 2.2
(i); Bauer, Characteristic classes in topology, geometry, and algebra.
Catalogue: ht-con-complex-as-a-quotient-of-disjoint-simplices-combinatorial-de. -/
def realization (X : SemiSimplicialObject (Type u)) : Type u :=
  Quot fun a b : (Σ p : Σ n : ℕ, X.obj (op ⦋n⦌ₛ), stdSimplex ℝ (Fin (p.1 + 1))) ↦
    ∃ (n : ℕ) (α : X.obj (op ⦋n + 1⦌ₛ)) (i : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1))),
      a = ⟨⟨n, X.δ i α⟩, t⟩ ∧ b = ⟨⟨n + 1, α⟩, stdSimplex.map (Fin.succAbove i) t⟩

/-- The quotient topology on the realization, from the disjoint union topology on `⊔ₙ Xₙ × Δⁿ`.

See more: Ranicki and Weiss, On the algebraic L-theory of Δ-sets, arXiv:math/0701833, Definition 2.2
(i); Bauer, Characteristic classes in topology, geometry, and algebra.
Catalogue: ht-con-complex-as-a-quotient-of-disjoint-simplices-combinatorial-de. -/
instance (X : SemiSimplicialObject (Type u)) : TopologicalSpace (realization X) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The combinatorial dunce hat: a single `2`-simplex `τ`, a single edge `e` and a single vertex
`v`, every face of `τ` being `e` and every face of `e` being `v` (all three edges of `τ`
identified to one edge, preserving the orientations given by the vertex order); no simplices
above dimension `2`. The `n`-simplices form `PLift (n ≤ 2)`.

Original citation: Hatcher, Algebraic Topology, p. 104.
See more: Sattler, Constructive homotopy theory of marked semisimplicial sets, arXiv:1809.11168,
Remark 3.27; Sossinsky, Topology-2.
Catalogue: ht-con-dunce-hat. -/
def dunceHat : SemiSimplicialObject Type where
  obj n := PLift (n.unop.len ≤ 2)
  map {n m} f := TypeCat.ofHom fun h ↦ ⟨le_trans (by
    have hf := Fintype.card_le_of_injective _ (SemiSimplexCategory.homEquiv f.unop).injective
    simp only [Fintype.card_fin] at hf
    omega) h.down⟩

/-- The chain complex of the combinatorial data `X` of a Δ-complex with coefficients in a ring
`R`: in degree `n` the free `R`-module `Xₙ →₀ R` on the `n`-simplices, and the boundary
`∂ₙ₊₁ : Δₙ₊₁(X) → Δₙ(X)`, `∂(α) = ∑ᵢ (-1)ⁱ α|[v₀, …, v̂ᵢ, …, vₙ₊₁]`, the restriction to the face
opposite `vᵢ` being the `n`-simplex `X.δ i α`. It is `ℕ`-graded: `Δ₀(X) → 0`.

Original citation: Hatcher, Algebraic Topology, p. 105.
See more: Ranicki and Weiss, On the algebraic L-theory of Δ-sets, arXiv:math/0701833, Definition 2.5
(i); Adams-Florou, Homeomorphisms, homotopy equivalences and chain complexes, arXiv:1205.3024.
Catalogue: ht-def-boundary-map-simplicial-chains. -/
noncomputable def chainComplex (R : Type v) [Ring R] (X : SemiSimplicialObject (Type u)) :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  alternatingFaceMapComplex (X ⋙
    { obj S := ModuleCat.of R (S →₀ R)
      map f := ModuleCat.ofHom (Finsupp.lmapDomain R R (f : _ → _)) })

/-- The simplicial chain group `Δₙ(X)` (with coefficients in `R`; Hatcher's is `R = ℤ`): the free
`R`-module `Xₙ →₀ R` with basis the `n`-simplices of `X`, its elements the finite formal sums
`∑_α n_α α` of `n`-simplices.

Original citation: Hatcher, Algebraic Topology, p. 104-105.
See more: Ranicki and Weiss, On the algebraic L-theory of Δ-sets, arXiv:math/0701833, Definition 2.5
(i); Gallier, The Classification Theorem for Compact Surfaces, arXiv:0805.0562, Proposition 4.2.2.
Catalogue: ht-def-simplicial-chain-group. -/
noncomputable abbrev chainGroup (R : Type v) [Ring R] (X : SemiSimplicialObject (Type u))
    (n : ℕ) : ModuleCat.{max u v} R :=
  (chainComplex R X).X n

/-- The simplicial boundary homomorphism `∂ₙ₊₁ : Δₙ₊₁(X) → Δₙ(X)`,
`∂(α) = ∑ᵢ (-1)ⁱ X.δ i α`, the alternating sum of the faces of `α`.

Original citation: Hatcher, Algebraic Topology, p. 105.
See more: Ranicki and Weiss, On the algebraic L-theory of Δ-sets, arXiv:math/0701833, Definition 2.5
(i); Adams-Florou, Homeomorphisms, homotopy equivalences and chain complexes, arXiv:1205.3024.
Catalogue: ht-def-boundary-map-simplicial-chains. -/
noncomputable abbrev boundaryMap (R : Type v) [Ring R] (X : SemiSimplicialObject (Type u))
    (n : ℕ) : (chainComplex R X).X (n + 1) ⟶ (chainComplex R X).X n :=
  (chainComplex R X).d (n + 1) n

end CategoryTheory.SemiSimplicialObject

/-- The dunce hat: the space obtained from a single `2`-simplex by identifying its three edges
as prescribed by `SemiSimplicialObject.dunceHat`. It is the realization of the combinatorial
dunce hat.

Original citation: Hatcher, Algebraic Topology, p. 104.
See more: Sattler, Constructive homotopy theory of marked semisimplicial sets, arXiv:1809.11168,
Remark 3.27; Sossinsky, Topology-2.
Catalogue: ht-con-dunce-hat. -/
def DunceHat : Type :=
  SemiSimplicialObject.realization SemiSimplicialObject.dunceHat

/-- The quotient topology of the dunce hat.

Original citation: Hatcher, Algebraic Topology, p. 104.
See more: Sattler, Constructive homotopy theory of marked semisimplicial sets, arXiv:1809.11168,
Remark 3.27; Sossinsky, Topology-2.
Catalogue: ht-con-dunce-hat. -/
instance : TopologicalSpace DunceHat :=
  inferInstanceAs (TopologicalSpace (SemiSimplicialObject.realization _))

namespace Topology.DeltaComplexStructure

/-- The simplicial chain complex `(Δₙ(X), ∂ₙ)` of a Δ-complex structure `K` on a space `X`, with
coefficients in `R`. Here `Δₙ(X)` is the free module on the `n`-simplices `σ_α` of `K`, and
`∂(σ_α) = ∑ᵢ (-1)ⁱ σ_α|[v₀, …, v̂ᵢ, …, vₙ]`, where each face `σ_α ∘ δᵢ` is read as the
corresponding `(n-1)`-simplex of `K`. The chain groups are `(K.chainComplex R).X n` and the
boundary maps are `(K.chainComplex R).d (n + 1) n`; the homology is `H^Δ_n(X)`.

Original citation: Hatcher, Algebraic Topology, p. 104-105.
See more: Ranicki and Weiss, On the algebraic L-theory of Δ-sets, arXiv:math/0701833, Definition 2.5
(i); Adams-Florou, Homeomorphisms, homotopy equivalences and chain complexes, arXiv:1205.3024.
Original citation: Hatcher, Algebraic Topology, p. 105.
See more: Ranicki and Weiss, On the algebraic L-theory of Δ-sets, arXiv:math/0701833, Definition 2.5
(i); Adams-Florou, Homeomorphisms, homotopy equivalences and chain complexes, arXiv:1205.3024.
Catalogue: ht-def-boundary-map-simplicial-chains. -/
noncomputable abbrev chainComplex {X : Type u} [TopologicalSpace X] (K : DeltaComplexStructure X)
    (R : Type v) [Ring R] : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  SemiSimplicialObject.chainComplex R K.toSemiSSet

end Topology.DeltaComplexStructure
